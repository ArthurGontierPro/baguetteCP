(* cumulative with ENERGY reasoning: the propagator the solver runs for `cumulative`. It
   is lib/core/prop/cumulative.ml's time-table filtering, and behind
   BAGUETTE_CUMULATIVE=tt|overload|ef two rules over a WINDOW of time points, on the rows
   the model already has (M25-gap-T3 stage 2, D-0322):

     overload   the tasks that must lie inside [L, U) need more energy than the window
                supplies: a conflict (Wolf and Schrader's overload checking);
     ef         edge-finding: a task that starts inside the window, or ends inside it,
                and would take more of it than the tasks contained in it leave, is pushed
                out of it (Nuijten; Vilim, CP 2009, for the rule; the detection here is
                the plain quadratic one, not a Theta-tree). `ef` includes `overload`.

   Consistency level: CHECKING, as cumulative.ml declares and for its reason: the new
   rules prune more and promise nothing more. Governed by docs/SPEC.md 3.2 and 3.3.
   Read cumulative.ml's header first: the rows, the indicator, the snapshots, the ladder
   lift and why every push is written ahead are the same here and are not restated.

   ---------------------------------------------------------------------------
   The derivation: the sum of the window's capacity rows, and what is left of each task
   ---------------------------------------------------------------------------

   The row of time t says  sum_i r_i I_i(t) <= avail(t)  with
   I_i(t) = s_i_ge_(t - d_i + 1) - s_i_ge_(t + 1), the ends clipped to the declared
   range. Summed over the time points of [L, U) that have a row, the literals of one
   task TELESCOPE: s_i_ge_(t + 1) leaves at t and enters at t + d_i. What is left of a
   task whose run fits in the window is

     - r_i x (the d_i literals s_i_ge_w for w in [L - d_i + 1, L])        "negatives"
     + r_i x (the d_i literals s_i_ge_w for w in [U - d_i + 1, U])        "positives"

   in `>=` form. If the task starts at L or later every negative is TRUE, and if it ends
   by U every positive is FALSE: the task then takes r_i d_i of the window, whatever its
   start. That is the window-energy argument, and over the order encoding it needs no
   activity variable: the indicator is already a difference of two order literals.

   [resolve] turns what is left of ONE task into a constant and at most two GUARD
   literals, by steps that are each a ladder chain or a literal axiom:

     - a negative at or below the low threshold (the task's lower bound) is walked up
       the ladder onto ONE guard literal `s_i >= g`, which the bound makes true;
     - a positive above the high threshold is walked down onto ONE guard `s_i <= g`;
     - a negative and a positive above it that no threshold decides are PAIRED by the
       chain between them (an indicator is never negative), at no cost;
     - a positive nothing decides or pairs is removed by its literal axiom, and costs
       its coefficient: the task may be running there.

   A task the inference does not lean on is resolved with no threshold (pairs and
   axioms only), and reads no bound. The guards of a bound a decision moved stay in the
   row and are the facts of the reason, LIFTED to the weakest literal that does the job
   (Schutt et al.'s generalisation, as cumulative.ml lifts a compulsory part); a root
   bound is walked to itself and cancelled by [Defining]. What remains is

     sum of guards (all false under the reason's facts)  >=  X

   and the inference is made IFF X >= 1 IN THIS VERY ARITHMETIC: the propagator finds a
   candidate window by energy and slack, then computes the derivation's own X and acts
   on that number only. So a time point without a row, a clipped end, a start that two
   tasks share or a hole cannot make it claim what the derivation does not give (the
   advice of the Glasgow Constraint Solver's dev_docs/cumulative-proof-logging.md:
   ask the bound the derivation will be given, not the state's).

   An EDGE-FINDING PUSH is the same sum under the negated conclusion. For `s_j >= b` the
   high threshold of j is b - 1: its positives at b or above walk onto `s_j_ge_b`, the
   conclusion, and the ones below cost. The strongest b whose X is still 1 or more is
   taken, which also makes X at most the conclusion's coefficient, so that ONE division
   leaves `s_j_ge_b + guards >= 1`. The upper push is the mirror. A push past the task's
   own other bound is reported as the overload it is, with that bound as a guard.

   One worked case (test/unit/test_prop.ml checks it by hand-written proof): x and y of
   duration 2 with starts in 0..3, z of duration 3 with its start in 0..6, capacity 1.
   No task has a compulsory part and the time-table sees nothing. Over [0, 5) the five
   rows sum to  x_ge_4 + x_ge_5 + y_ge_4 + y_ge_5 + z_ge_3 + z_ge_4 + z_ge_5 >= 2.
   x and y end by 5, so their positives walk onto x_ge_4 and y_ge_4 and are false.
   Suppose z <= 3: z_ge_5 walks onto z_ge_4, z_ge_3 is undecided and costs 1, which
   leaves  2 x_ge_4 + 2 y_ge_4 + 2 z_ge_4 >= 1,  hence z >= 4. At b = 5 the same sum
   gives X = 0: nothing more is claimed.

   NO NEW [Explanation] CONSTRUCTOR: [Combine]/[Weaken]/[Model_row]/[Defining], and the
   rows and the tasks that read no bound sit one level down, as cumulative.ml's
   [cleared_row] does and for the reason given there.

   ---------------------------------------------------------------------------
   What it costs, and what it does not do
   ---------------------------------------------------------------------------

   One inference cites every row of its window and, per task of those rows, the rungs
   between its leftover literals: a line of O(tasks x width) terms (measured in
   D-0322). The detection is O(n^2) windows per pass, each O(1) by prefix sums of the
   supply; the derivation's arithmetic, O(tasks x width), runs only for a window the
   detection selected. The rules run after the time-table's fixpoint and the time-table
   runs again after a push of theirs, so the two interleave to a common fixpoint, each
   pruning sound on its own snapshot (I-P6).

   Not done: the compulsory parts of the tasks that only overlap the window are not
   counted by the DETECTION (time-table edge-finding; the derivation would carry them,
   a guard on each), no not-first/not-last, no Theta-tree. An energy inference hands no
   row to PB conflict analysis yet ([Cumulative.pb_row] answers for a time-table push
   only): the row above, guards and all, is the natural one to hand over. *)

module Lit = Baguette_proof.Lit
module Encoding = Baguette_proof.Encoding
open Cumulative

type level = Timetable | Overload | Edge_finding

let level =
  ref
    (match Sys.getenv_opt "BAGUETTE_CUMULATIVE" with
    | None | Some "tt" -> Timetable
    | Some "overload" -> Overload
    | Some "ef" -> Edge_finding
    | Some v ->
        Printf.eprintf "baguette: BAGUETTE_CUMULATIVE=%S is not a setting.\n%!" v;
        exit 2)

type t = Cumulative.t

let name = Cumulative.name
let consistency = Cumulative.consistency
let vars = Cumulative.vars

(* ------------------------------------------------------------------- the supply *)

(* What time t can supply to the movable tasks: the row's right-hand side where the model
   has a row, and elsewhere the resource of the tasks that may run there by their
   declared ranges (no more than the capacity left, or there would be a row). Prefix
   sums over [t0, t0 + rows), built once. *)
let supply t =
  if Array.length t.supply = 0 then (
    let n = Array.length t.rows in
    let pre = Array.make (n + 1) 0 in
    for k = 0 to n - 1 do
      let time = t.t0 + k in
      let s =
        match t.rows.(k) with
        | Some row -> Int.max 0 row.avail
        | None ->
            Array.fold_left
              (fun acc tk ->
                if Int.max (time - tk.dur + 1) tk.dlo <= Int.min time tk.dhi then
                  acc + tk.res
                else acc)
              0 t.tasks
      in
      pre.(k + 1) <- pre.(k) + s
    done;
    t.supply <- pre);
  t.supply

(* ----------------------------------------------- what a window leaves of each task *)

(* The sum of the rows of [wl, wu): their ids, the degree of the sum in `>=` form, and
   per task what is left of it once the sum has cancelled what it cancels, as (w, c)
   pairs ascending in w, c the coefficient of s_ge_w (negative or positive, never 0). *)
type window = {
  wl : int;
  wu : int;
  cids : int list;
  d0 : int;
  left : (int * int) list array;
}

let window_of t snaps ~wl ~wu =
  let cids = ref [] and d0 = ref 0 in
  for time = wu - 1 downto wl do
    match row_at t time with
    | Some row ->
        cids := row.cid :: !cids;
        d0 := !d0 - row.avail
    | None -> ()
  done;
  let left =
    Array.map
      (fun s ->
        let tk = s.s_task in
        let coef = Array.make (tk.dhi - tk.dlo + 2) 0 in
        for time = Int.max wl tk.dlo to Int.min (wu - 1) (tk.dhi + tk.dur - 1) do
          match row_at t time with
          | None -> ()
          | Some _ ->
              (* [Cumulative.indicator_terms], in place. *)
              let a' = Int.max (time - tk.dur + 1) tk.dlo and b' = Int.min time tk.dhi in
              if a' <= b' then (
                if a' > tk.dlo then coef.(a' - tk.dlo) <- coef.(a' - tk.dlo) - tk.res
                else d0 := !d0 + tk.res;
                if b' < tk.dhi then
                  coef.(b' + 1 - tk.dlo) <- coef.(b' + 1 - tk.dlo) + tk.res)
        done;
        let acc = ref [] in
        for k = Array.length coef - 1 downto 0 do
          if coef.(k) <> 0 then acc := (k + tk.dlo, coef.(k)) :: !acc
        done;
        !acc)
      snaps
  in
  { wl; wu; cids = !cids; d0 = !d0; left }

(* One side of a task in an inference. [thr] decides: on the low side a negative at
   w <= thr is true, on the high side a positive at w > thr is false. [onto] is the
   guard literal's value when it is imposed (a root bound, or the negated conclusion)
   and [None] when it is LIFTED: the weakest literal that decides the same leftovers.
   [fact] says the guard is a bound the reason names; it is false for the negated
   conclusion, whose literal is the conclusion. *)
type side = { thr : int; onto : int option; root : bool; fact : bool }

(* What [resolve] did with one task: the rungs it cites as (u, m), m times
   `s_ge_u - s_ge_(u+1) >= 0`; its literal axioms; the two guards as (coefficient,
   value), the low one on `~s_ge_value` and the high one on `s_ge_value`; and the
   degree its unpaired positives cost. *)
type plan = {
  p_s : snap;
  rungs : (int * int) list;
  axioms : (int * Lit.t) list;
  g_lo : int * int;
  g_hi : int * int;
  lo_side : side option;
  hi_side : side option;
  cost : int;
}

(* The task's net contribution to X. *)
let value p = fst p.g_lo - p.cost

let resolve s left ~lo ~hi =
  let name = s.s_name in
  let target_lo =
    match lo with
    | None -> None
    | Some { onto = Some g; _ } -> Some g
    | Some { thr; onto = None; _ } ->
        List.fold_left
          (fun acc (w, c) -> if c < 0 && w <= thr then Some w else acc)
          None left
  and target_hi =
    match hi with
    | None -> None
    | Some { onto = Some g; _ } -> Some g
    | Some { thr; onto = None; _ } ->
        List.fold_left
          (fun acc (w, c) -> if acc = None && c > 0 && w > thr then Some w else acc)
          None left
  in
  let rungs = Hashtbl.create 16 in
  let chain a b m =
    for u = a to b - 1 do
      Hashtbl.replace rungs u (m + Option.value ~default:0 (Hashtbl.find_opt rungs u))
    done
  in
  let g_lo = ref 0 and g_hi = ref 0 and cost = ref 0 in
  let axioms = ref [] and open_neg = ref [] in
  List.iter
    (fun (w, c) ->
      if c < 0 then
        match (lo, target_lo) with
        | Some { thr; _ }, Some g when w <= thr ->
            g_lo := !g_lo - c;
            chain w g (-c)
        | _ -> open_neg := (w, ref (-c)) :: !open_neg
      else
        match (hi, target_hi) with
        | Some { thr; _ }, Some g when w > thr ->
            g_hi := !g_hi + c;
            chain g w c
        | _ ->
            let m = ref c in
            while
              !m > 0
              &&
              match !open_neg with
              | [] -> false
              | (u, mu) :: rest ->
                  let amt = Int.min !m !mu in
                  chain u w amt;
                  m := !m - amt;
                  mu := !mu - amt;
                  if !mu = 0 then open_neg := rest;
                  true
            do
              ()
            done;
            if !m > 0 then (
              cost := !cost + !m;
              axioms := (!m, Lit.le name (w - 1)) :: !axioms))
    left;
  List.iter (fun (u, mu) -> axioms := (!mu, Lit.ge name u) :: !axioms) !open_neg;
  {
    p_s = s;
    rungs = List.sort compare (Hashtbl.fold (fun u m acc -> (u, m) :: acc) rungs []);
    axioms = List.rev !axioms;
    g_lo = (!g_lo, Option.value ~default:0 target_lo);
    g_hi = (!g_hi, Option.value ~default:0 target_hi);
    lo_side = (if !g_lo > 0 then lo else None);
    hi_side = (if !g_hi > 0 then hi else None);
    cost = !cost;
  }

(* A task's own bounds as the two sides: a root bound walked to itself, any other
   lifted. *)
let real_lo s =
  {
    thr = s.s_lo;
    onto = (if s.s_lo_root then Some s.s_lo else None);
    root = s.s_lo_root;
    fact = true;
  }

let real_hi s =
  {
    thr = s.s_hi;
    onto = (if s.s_hi_root then Some (s.s_hi + 1) else None);
    root = s.s_hi_root;
    fact = true;
  }

(* ------------------------------------------------------------------ explanations *)

let rung_id t x u =
  match Encoding.consistency_id t.enc x u with
  | Some id -> id
  | None ->
      invalid_arg
        "Cumulative_energy: a ladder rung has no constraint id; the propagator and the \
         .opb have drifted apart."

let cite c id = Explanation.term c (Explanation.model_row id)

let summands t p =
  let x = p.p_s.s_name in
  List.map (fun (u, m) -> cite m (rung_id t x u)) p.rungs
  @ (match p.axioms with [] -> [] | ax -> [ Explanation.weaken ax ])
  @ (match p.lo_side with
    | Some { root = true; _ } ->
        [ Explanation.defining (fst p.g_lo) (Lit.ge x (snd p.g_lo)) ]
    | _ -> [])
  @
  match p.hi_side with
  | Some { root = true; _ } ->
      [ Explanation.defining (fst p.g_hi) (Lit.le x (snd p.g_hi - 1)) ]
  | _ -> []

let facts_of p =
  let s = p.p_s in
  (match p.lo_side with
  | Some { fact = true; _ } ->
      [ Reason.at_least ~name:s.s_name ~decl:s.s_dlo (snd p.g_lo) ]
  | _ -> [])
  @
  match p.hi_side with
  | Some { fact = true; _ } ->
      [ Reason.at_most ~name:s.s_name ~decl:s.s_dhi (snd p.g_hi - 1) ]
  | _ -> []

(* The derivation of one inference over [w]: [kept] are the plans of the tasks it leans
   on (the target's last, when there is one), every other task of the rows is resolved
   with no threshold, one level down with the rows. [divisor] is the conclusion's
   coefficient for a push and 1 for a conflict. [lift] finishes a push. *)
let derivation t snaps w ~kept ~divisor ~lift =
  Explanation.deferred (fun () ->
      let is_kept s = List.exists (fun p -> p.p_s == s) kept in
      let free = ref [] in
      Array.iteri
        (fun i s ->
          if w.left.(i) <> [] && not (is_kept s) then
            free := summands t (resolve s w.left.(i) ~lo:None ~hi:None) :: !free)
        snaps;
      let model =
        Explanation.combine (List.map (cite 1) w.cids @ List.concat (List.rev !free)) 1
      in
      lift
        (Explanation.combine
           (Explanation.term 1 model :: List.concat_map (summands t) kept)
           divisor))

(* ------------------------------------------------------------------ the pass *)

type candidate = { c_wl : int; c_wu : int; c_j : int }

(* One pass of the energy rules over a fresh snapshot. Returns whether a push landed;
   a conflict leaves as [Cumulative.Found]. *)
let pass t store =
  Propagator.count_pass ();
  let snaps = Array.map (snap_of store) t.tasks in
  let n = Array.length snaps in
  let pre = supply t in
  let horizon = Array.length t.rows in
  let clamp x = Int.max 0 (Int.min horizon (x - t.t0)) in
  let supplied l u = pre.(clamp u) - pre.(clamp l) in
  let est i = snaps.(i).s_lo and lct i = snaps.(i).s_hi + snaps.(i).s_task.dur in
  let energy i = snaps.(i).s_task.dur * snaps.(i).s_task.res in
  let windows = Hashtbl.create 8 in
  let window wl wu =
    match Hashtbl.find_opt windows (wl, wu) with
    | Some w -> w
    | None ->
        Baguette_proof.Deadline.poll (n * (wu - wl));
        let w = window_of t snaps ~wl ~wu in
        Hashtbl.add windows (wl, wu) w;
        w
  in
  (* X of the window with the tasks of [inside] kept at their own bounds and every
     other task free, [skip] left out (the target, added by the caller). *)
  let base w ~inside ~skip =
    let x = ref w.d0 and kept = ref [] in
    for i = n - 1 downto 0 do
      if i <> skip && w.left.(i) <> [] then
        if inside i then
          let s = snaps.(i) in
          let p = resolve s w.left.(i) ~lo:(Some (real_lo s)) ~hi:(Some (real_hi s)) in
          if p.lo_side = None && p.hi_side = None then
            x := !x + value (resolve s w.left.(i) ~lo:None ~hi:None)
          else (
            x := !x + value p;
            kept := p :: !kept)
        else x := !x + value (resolve snaps.(i) w.left.(i) ~lo:None ~hi:None)
    done;
    (!x, !kept)
  in
  let fail w ~kept =
    log_forget_failed t;
    raise
      (Found
         (Store.deriving_ahead store (fun () ->
              Store.conflict store
                (Reason.because ~concludes:None
                   (List.concat_map facts_of kept)
                   (derivation t snaps w ~kept ~divisor:1 ~lift:Fun.id)))))
  in
  let moved = ref false in
  let push w ~kept ~target j ~lower bound =
    let s = snaps.(j) in
    let coefficient = if lower then fst target.g_hi else fst target.g_lo in
    let why =
      Reason.because
        ~concludes:
          (Some
             (if lower then Reason.at_least ~name:s.s_name ~decl:s.s_dlo bound
              else Reason.at_most ~name:s.s_name ~decl:s.s_dhi bound))
        (List.concat_map facts_of (kept @ [ target ]))
        (derivation t snaps w ~kept:(kept @ [ target ]) ~divisor:coefficient
           ~lift:(ladder_lift t ~y:s ~lower ~bound))
    in
    let prune () =
      if lower then Store.set_lo store s.s_task.x bound why
      else Store.set_hi store s.s_task.x bound why
    in
    match Store.deriving_ahead store prune with
    | Store.Conflict c ->
        log_forget_failed t;
        raise (Found c)
    | Store.Changed ->
        Propagator.count_deduction ();
        log_forget t (Store.trail_length store - 1);
        moved := true
    | Store.Unchanged -> ()
  in
  (* The window [wl, wu) is short of energy for the tasks contained in it. *)
  let overload wl wu =
    let w = window wl wu in
    let x, kept = base w ~inside:(fun i -> est i >= wl && lct i <= wu) ~skip:(-1) in
    if x >= 1 then fail w ~kept
  in
  (* j starts inside [wl, wu) and may end after it: the strongest `s_j >= b` the
     window's sum gives under `s_j <= b - 1`. *)
  let edge_lower { c_wl = wl; c_wu = wu; c_j = j } =
    let w = window wl wu and s = snaps.(j) in
    if w.left.(j) <> [] then
      let x0, kept = base w ~inside:(fun i -> est i >= wl && lct i <= wu) ~skip:j in
      let lo = Some (real_lo s) in
      let at b =
        resolve s w.left.(j) ~lo
          ~hi:(Some { thr = b - 1; onto = Some b; root = false; fact = false })
      in
      let positives = List.filter (fun (_, c) -> c > 0) w.left.(j) in
      match
        List.find_opt
          (fun (b, _) -> b > s.s_lo && x0 + value (at b) >= 1)
          (List.rev positives)
      with
      | None -> ()
      | Some (b, _) ->
          if b > s.s_hi then (
            let p = resolve s w.left.(j) ~lo ~hi:(Some (real_hi s)) in
            if x0 + value p >= 1 then fail w ~kept:(kept @ [ p ]))
          else
            let target = at b in
            if fst target.g_hi >= x0 + value target then
              push w ~kept ~target j ~lower:true b
  in
  (* The mirror: j ends inside the window and may start before it. *)
  let edge_upper { c_wl = wl; c_wu = wu; c_j = j } =
    let w = window wl wu and s = snaps.(j) in
    if w.left.(j) <> [] then
      let x0, kept = base w ~inside:(fun i -> est i >= wl && lct i <= wu) ~skip:j in
      let hi = Some (real_hi s) in
      let at g =
        resolve s w.left.(j)
          ~lo:(Some { thr = g; onto = Some g; root = false; fact = false })
          ~hi
      in
      let negatives = List.filter (fun (_, c) -> c < 0) w.left.(j) in
      match
        List.find_opt (fun (g, _) -> g - 1 < s.s_hi && x0 + value (at g) >= 1) negatives
      with
      | None -> ()
      | Some (g, _) ->
          if g - 1 < s.s_lo then (
            let p = resolve s w.left.(j) ~lo:(Some (real_lo s)) ~hi in
            if x0 + value p >= 1 then fail w ~kept:(kept @ [ p ]))
          else
            let target = at g in
            if fst target.g_lo >= x0 + value target then
              push w ~kept ~target j ~lower:false (g - 1)
  in
  let by cmp = List.sort cmp (List.init n Fun.id) in
  let ests = List.sort_uniq compare (List.init n est)
  and lcts = List.sort_uniq compare (List.init n lct) in
  let ef = !level = Edge_finding in
  (* For each end U: the energy contained in [L, U) as L goes down the starts, the
     overload test, and for edge-finding the window of least slack at or below each
     start. *)
  let down = by (fun a b -> compare (est b) (est a)) in
  let lower = Array.make n None and upper = Array.make n None in
  List.iter
    (fun wu ->
      Baguette_proof.Deadline.poll n;
      let slack = Hashtbl.create 8 in
      let e = ref 0 in
      let rec go = function
        | [] -> ()
        | i :: rest ->
            let wl = est i in
            if lct i <= wu then e := !e + energy i;
            (match rest with
            | k :: _ when est k = wl -> ()
            | _ ->
                if !e > 0 && wl < wu then (
                  let sl = supplied wl wu - !e in
                  if sl < 0 then overload wl wu;
                  Hashtbl.replace slack wl sl));
            go rest
      in
      go down;
      if ef then
        (* ascending starts, the least slack so far *)
        let best = ref None in
        List.iter
          (fun j ->
            let wl = est j and s = snaps.(j) in
            (match Hashtbl.find_opt slack wl with
            | Some sl -> (
                match !best with
                | Some (b, _) when b <= sl -> ()
                | _ -> best := Some (sl, wl))
            | None -> ());
            match !best with
            | Some (sl, bl)
              when lct j > wu
                   && wl < wu
                   && s.s_task.res * Int.min s.s_task.dur (wu - wl) > sl -> (
                (* one candidate a task: the latest end *)
                match lower.(j) with
                | Some c when c.c_wu >= wu -> ()
                | _ -> lower.(j) <- Some { c_wl = bl; c_wu = wu; c_j = j })
            | _ -> ())
          (List.rev down))
    lcts;
  if ef then (
    (* For each start L: the energy contained in [L, U) as U goes up the ends, and the
       window of least slack at or above each end. *)
    let up = by (fun a b -> compare (lct a) (lct b)) in
    List.iter
      (fun wl ->
        Baguette_proof.Deadline.poll n;
        let slack = Hashtbl.create 8 in
        let e = ref 0 in
        let rec go = function
          | [] -> ()
          | i :: rest ->
              let wu = lct i in
              if est i >= wl then e := !e + energy i;
              (match rest with
              | k :: _ when lct k = wu -> ()
              | _ ->
                  if !e > 0 && wl < wu then Hashtbl.replace slack wu (supplied wl wu - !e));
              go rest
        in
        go up;
        let best = ref None in
        List.iter
          (fun j ->
            let wu = lct j and s = snaps.(j) in
            (match Hashtbl.find_opt slack wu with
            | Some sl -> (
                match !best with
                | Some (b, _) when b <= sl -> ()
                | _ -> best := Some (sl, wu))
            | None -> ());
            match !best with
            | Some (sl, bu)
              when est j < wl
                   && wl < wu
                   && s.s_task.res * Int.min s.s_task.dur (wu - wl) > sl -> (
                (* one candidate a task: the earliest start *)
                match upper.(j) with
                | Some c when c.c_wl <= wl -> ()
                | _ -> upper.(j) <- Some { c_wl = wl; c_wu = bu; c_j = j })
            | _ -> ())
          (List.rev up))
      ests;
    Array.iter (Option.iter edge_lower) lower;
    Array.iter (Option.iter edge_upper) upper);
  !moved

let propagate t store =
  match !level with
  | Timetable -> Cumulative.propagate t store
  | Overload | Edge_finding -> (
      let rec loop () =
        match Cumulative.propagate t store with
        | Propagator.Conflict _ as c -> c
        | Propagator.Fixpoint -> if pass t store then loop () else Propagator.Fixpoint
      in
      try loop () with Found c -> Propagator.Conflict c)
