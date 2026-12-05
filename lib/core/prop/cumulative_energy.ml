(* cumulative with ENERGY reasoning: the propagator the solver runs for `cumulative`. It
   is lib/core/prop/cumulative.ml's time-table filtering, and behind
   BAGUETTE_CUMULATIVE=tt|overload|ef two rules over a WINDOW of time points, on the rows
   the model already has (M25-gap-T3 stage 2, D-0322):

     overload   the tasks that must lie inside [L, U), with the compulsory parts of the
                others that reach into it, need more energy than the window supplies:
                a conflict (Wolf and Schrader's overload checking, over the time-table);
     ef         time-table edge-finding: a task that starts inside the window, or ends
                inside it, and would take more of it than those energies leave, is
                pushed out of it (Vilim, CPAIOR 2011, for the count; the detection here
                is the plain quadratic one, not a Theta-tree). `ef` includes `overload`.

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

   Not done: no not-first/not-last, no Theta-tree, and the detection counts a task that
   only overlaps the window at its compulsory part (the derivation gives it whatever its
   bounds give, sometimes more).

   An energy inference HANDS ITS ROW to PB conflict analysis ([pb_row] below, through
   [Cumulative.pb_row], D-0321): the window's row, guards and conclusion, before the
   division. It is a pseudo-Boolean row with energies as coefficients and the overload
   as its degree. *)

module Lit = Baguette_proof.Lit
module Encoding = Baguette_proof.Encoding
open Cumulative

(* [ef] by default since D-0322 section 6 (measured on the CDCL loop by D-0328's rule);
   [tt] is the time-table alone, as before. *)
type level = Timetable | Overload | Edge_finding

let level =
  ref
    (match Sys.getenv_opt "BAGUETTE_CUMULATIVE" with
    | Some "tt" -> Timetable
    | Some "overload" -> Overload
    | None | Some "ef" -> Edge_finding
    | Some v ->
        Printf.eprintf "baguette: BAGUETTE_CUMULATIVE=%S is not a setting.\n%!" v;
        exit 2)

type t = Cumulative.t

(* MEASUREMENT ONLY (BAGUETTE_DIAG=1, one `diag: cumulative-energy` line on stderr at
   exit): passes of the energy rules, windows whose derivation was computed, overloads
   reported, pushes landed, and the terms of the rows those inferences cite (rows of the
   window, one count per row). Nothing reads them back. *)
let n_pass = ref 0
and n_window = ref 0
and n_overload = ref 0
and n_push = ref 0
and n_cited = ref 0

let () =
  at_exit (fun () ->
      if Sys.getenv_opt "BAGUETTE_DIAG" = Some "1" && !n_pass > 0 then
        Printf.eprintf
          "diag: cumulative-energy passes=%d windows=%d overloads=%d pushes=%d \
           rows_cited=%d\n\
           %!"
          !n_pass !n_window !n_overload !n_push !n_cited)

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
  wrows : row list;
  d0 : int;
  left : (int * int) list array;
}

let window_of t snaps ~wl ~wu =
  let cids = ref [] and wrows = ref [] and d0 = ref 0 in
  for time = wu - 1 downto wl do
    match row_at t time with
    | Some row ->
        cids := row.cid :: !cids;
        wrows := row :: !wrows;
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
  { wl; wu; cids = !cids; wrows = !wrows; d0 = !d0; left }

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

let resolve s left ~low:lo ~high:hi =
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
            free := summands t (resolve s w.left.(i) ~low:None ~high:None) :: !free)
        snaps;
      let model =
        Explanation.combine (List.map (cite 1) w.cids @ List.concat (List.rev !free)) 1
      in
      lift
        (Explanation.combine
           (Explanation.term 1 model :: List.concat_map (summands t) kept)
           divisor))

(* ------------------------------------------------- the row, for PB conflict analysis

   What an energy inference hands to PB conflict analysis through [Cumulative.pb_row]
   (D-0321's [Propagator.pb_base]): the window's row itself, `guards >= X` with the
   conclusion's literal for a push, before any division. Every guard is LIFTED here, a
   root bound too: the row must follow from the .opb alone (no [Defining], which cites a
   line of the search), and a guard a root bound falsifies is a literal the analysis
   reads as false at level 0. The conclusion's literal is walked onto the pivot as
   cumulative.ml walks a time-table push's. [kept] are (task index, low side, high
   side); [target] is the pushed task's index, direction and bound. *)
let lifted = function
  | Some ({ fact = true; _ } as sd) -> Some { sd with onto = None; root = false }
  | sd -> sd

let pb_row t snaps w ~kept ~target pivot : Propagator.pb_row option =
  (* The plans now, for the terms and the degree; the steps and the premises they stand
     for only if the analysis learns a row from this one. *)
  let terms = ref [] and degree = ref w.d0 and plans = ref [] and walk_rungs = ref [] in
  let note p =
    let x = p.p_s.s_name in
    degree := !degree + value p;
    plans := p :: !plans;
    if fst p.g_lo > 0 then terms := (fst p.g_lo, Lit.le x (snd p.g_lo - 1)) :: !terms;
    if fst p.g_hi > 0 then terms := (fst p.g_hi, Lit.ge x (snd p.g_hi)) :: !terms
  in
  Array.iteri
    (fun i s ->
      if w.left.(i) <> [] then
        match List.find_opt (fun (k, _, _) -> k = i) kept with
        | Some (_, lo, hi) ->
            note (resolve s w.left.(i) ~low:(lifted lo) ~high:(lifted hi))
        | None -> note (resolve s w.left.(i) ~low:None ~high:None))
    snaps;
  (* The conclusion's literal onto the pivot, when the pivot is one the push implies. *)
  (match (target, pivot) with
  | Some (j, lower, bound), Some { Lit.v = Lit.Ge (x, k); positive }
    when String.equal x snaps.(j).s_name ->
      let s = snaps.(j) in
      let walk =
        if lower && positive && k > s.s_dlo && k < bound then
          Some (k, bound, Lit.ge x bound, Lit.ge x k)
        else if (not lower) && (not positive) && k > bound + 1 && k <= s.s_dhi then
          Some (bound + 1, k, Lit.le x bound, Lit.le x (k - 1))
        else None
      in
      Option.iter
        (fun (a, b, old_lit, new_lit) ->
          let c = ref 0 in
          terms :=
            List.map
              (fun (m, l) ->
                if Lit.equal l old_lit then (
                  c := m;
                  (m, new_lit))
                else (m, l))
              !terms;
          if !c > 0 then walk_rungs := List.init (b - a) (fun d -> (!c, x, a + d)))
        walk
  | _ -> ());
  match w.cids with
  | first :: _ when !degree >= 1 ->
      let plans = List.rev !plans and walk_rungs = !walk_rungs and cids = w.cids in
      Some
        {
          Propagator.r_terms = merge_terms (List.rev !terms);
          r_degree = !degree;
          r_cid = first;
          r_base =
            Some
              {
                Propagator.b_expl =
                  Explanation.deferred (fun () ->
                      Explanation.combine
                        (List.map (cite 1) cids
                        @ List.concat_map (summands t) plans
                        @ List.map (fun (c, x, u) -> cite c (rung_id t x u)) walk_rungs)
                        1);
                b_premises =
                  lazy
                    (List.map
                       (fun (row : row) ->
                         opb_row t ~cid:row.cid ~time:row.rt ~avail:row.avail)
                       w.wrows
                    @ List.concat_map
                        (fun p ->
                          List.map (fun (u, _) -> rung_row t p.p_s.s_name u) p.rungs)
                        plans
                    @ List.map (fun (_, x, u) -> rung_row t x u) walk_rungs);
              };
        }
  | _ -> None

(* ------------------------------------------------------------------ the pass *)

type candidate = { c_wl : int; c_wu : int; c_j : int }

(* One pass of the energy rules over a fresh snapshot. Returns whether a push landed;
   a conflict leaves as [Cumulative.Found]. *)
let pass t store =
  Propagator.count_pass ();
  incr n_pass;
  let snaps = Array.map (snap_of store) t.tasks in
  let n = Array.length snaps in
  let pre = supply t in
  let horizon = Array.length t.rows in
  let clamp x = Int.max 0 (Int.min horizon (x - t.t0)) in
  let supplied l u = pre.(clamp u) - pre.(clamp l) in
  (* Read O(n^2) times by the detection: arrays, not closures over [snaps]. *)
  let est_of = Array.map (fun s -> s.s_lo) snaps
  and lct_of = Array.map (fun s -> s.s_hi + s.s_task.dur) snaps in
  let est i = Array.unsafe_get est_of i and lct i = Array.unsafe_get lct_of i in
  let index_of s =
    let rec go i = if snaps.(i) == s then i else go (i + 1) in
    go 0
  in
  let windows = Hashtbl.create 8 in
  let window wl wu =
    match Hashtbl.find_opt windows (wl, wu) with
    | Some w -> w
    | None ->
        Baguette_proof.Deadline.poll (n * (wu - wl));
        let w = window_of t snaps ~wl ~wu in
        incr n_window;
        Hashtbl.add windows (wl, wu) w;
        w
  in
  (* X of the window with every task kept at its own bounds when its bounds give more
     than no bound at all (a task contained in the window, or one whose compulsory part
     reaches into it), free otherwise; [skip] is left out (the target, added by the
     caller). *)
  let base w ~skip =
    let x = ref w.d0 and kept = ref [] in
    for i = n - 1 downto 0 do
      if i <> skip && w.left.(i) <> [] then
        let s = snaps.(i) in
        let free = value (resolve s w.left.(i) ~low:None ~high:None) in
        let p = resolve s w.left.(i) ~low:(Some (real_lo s)) ~high:(Some (real_hi s)) in
        if value p > free then (
          x := !x + value p;
          kept := p :: !kept)
        else x := !x + free
    done;
    (!x, !kept)
  in
  let sides_of = List.map (fun p -> (index_of p.p_s, p.lo_side, p.hi_side)) in
  let fail w ~kept =
    incr n_overload;
    n_cited := !n_cited + List.length w.cids;
    log_fail t store (Derived (None, pb_row t snaps w ~kept:(sides_of kept) ~target:None));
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
        log_fail t store (Derived (None, fun _ -> None));
        raise (Found c)
    | Store.Changed ->
        Propagator.count_deduction ();
        incr n_push;
        n_cited := !n_cited + List.length w.cids;
        log_push t
          (Store.trail_length store - 1)
          (Derived
             ( Some s.s_task.x,
               pb_row t snaps w
                 ~kept:(sides_of (kept @ [ target ]))
                 ~target:(Some (j, lower, bound)) ));
        moved := true
    | Store.Unchanged -> ()
  in
  (* The window [wl, wu) is short of energy for the tasks contained in it. *)
  let overload wl wu =
    let w = window wl wu in
    let x, kept = base w ~skip:(-1) in
    if x >= 1 then fail w ~kept
  in
  (* j starts inside [wl, wu) and may end after it: the strongest `s_j >= b` the
     window's sum gives under `s_j <= b - 1`. *)
  let edge_lower { c_wl = wl; c_wu = wu; c_j = j } =
    let w = window wl wu and s = snaps.(j) in
    if w.left.(j) <> [] then
      let x0, kept = base w ~skip:j in
      let lo = Some (real_lo s) in
      let at b =
        resolve s w.left.(j) ~low:lo
          ~high:(Some { thr = b - 1; onto = Some b; root = false; fact = false })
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
            let p = resolve s w.left.(j) ~low:lo ~high:(Some (real_hi s)) in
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
      let x0, kept = base w ~skip:j in
      let hi = Some (real_hi s) in
      let at g =
        resolve s w.left.(j)
          ~low:(Some { thr = g; onto = Some g; root = false; fact = false })
          ~high:hi
      in
      let negatives = List.filter (fun (_, c) -> c < 0) w.left.(j) in
      match
        List.find_opt (fun (g, _) -> g - 1 < s.s_hi && x0 + value (at g) >= 1) negatives
      with
      | None -> ()
      | Some (g, _) ->
          if g - 1 < s.s_lo then (
            let p = resolve s w.left.(j) ~low:(Some (real_lo s)) ~high:hi in
            if x0 + value p >= 1 then fail w ~kept:(kept @ [ p ]))
          else
            let target = at g in
            if fst target.g_lo >= x0 + value target then
              push w ~kept ~target j ~lower:false (g - 1)
  in
  (* THE DETECTION, by energy and slack (Vilim's time-table edge-finding count): the
     tasks contained in [L, U) at their FREE energy, the part of them the profile does
     not hold, plus the profile's energy inside the window, against what the window
     supplies. O(1) a window by prefix sums; the windows are the pairs of a start and
     an end. *)
  let comp_lo i = snaps.(i).s_hi and comp_hi i = snaps.(i).s_lo + snaps.(i).s_task.dur in
  let free_of =
    Array.mapi
      (fun i s -> s.s_task.res * (s.s_task.dur - Int.max 0 (comp_hi i - comp_lo i)))
      snaps
  in
  let free_energy i = Array.unsafe_get free_of i in
  let profile = Array.make (horizon + 2) 0 in
  for i = 0 to n - 1 do
    if comp_lo i < comp_hi i then (
      let a = clamp (comp_lo i) and b = clamp (comp_hi i) in
      profile.(a) <- profile.(a) + snaps.(i).s_task.res;
      profile.(b) <- profile.(b) - snaps.(i).s_task.res)
  done;
  (* in place: the load at each point, then its prefix sums *)
  let load = ref 0 and sum = ref 0 in
  for k = 0 to horizon do
    load := !load + profile.(k);
    let here = !load in
    profile.(k) <- !sum;
    sum := !sum + here
  done;
  profile.(horizon + 1) <- !sum;
  let profiled l u = profile.(clamp u) - profile.(clamp l) in
  (* the part of j's compulsory part inside [l, u) *)
  let comp_in j l u = Int.max 0 (Int.min (comp_hi j) u - Int.max (comp_lo j) l) in
  let by_est = Array.init n Fun.id and by_lct = Array.init n Fun.id in
  Array.sort (fun a b -> compare (est a) (est b)) by_est;
  Array.sort (fun a b -> compare (lct a) (lct b)) by_lct;
  let ef = !level = Edge_finding in
  let lower = Array.make n None and upper = Array.make n None in
  let slack = Array.make n max_int in
  (* For each end U: the energy contained in [L, U) as L goes down the starts, the
     overload test, and for edge-finding the window of least slack at or below each
     start. [slack.(k)] is the slack of the window that starts at the k-th start, kept
     at the last task of a group of equal starts. *)
  let last_u = ref min_int in
  Array.iter
    (fun iu ->
      let wu = lct iu in
      if wu <> !last_u then (
        last_u := wu;
        Baguette_proof.Deadline.poll n;
        let e = ref 0 in
        for k = n - 1 downto 0 do
          let i = by_est.(k) in
          let wl = est i in
          if lct i <= wu then e := !e + free_energy i;
          slack.(k) <- max_int;
          if (k = 0 || est by_est.(k - 1) <> wl) && wl < wu && !e > 0 then (
            let sl = supplied wl wu - !e - profiled wl wu in
            if sl < 0 then overload wl wu;
            slack.(k) <- sl)
        done;
        if ef then
          let best = ref max_int and best_l = ref 0 in
          let k = ref 0 in
          while !k < n do
            (* the group of equal starts: its window first, then its tasks *)
            let wl = est by_est.(!k) in
            if slack.(!k) < !best then (
              best := slack.(!k);
              best_l := wl);
            let g = ref !k in
            while !g < n && est by_est.(!g) = wl do
              let j = by_est.(!g) in
              let s = snaps.(j) in
              (if !best < max_int && lct j > wu && wl < wu then
                 let more = Int.min s.s_task.dur (wu - wl) - comp_in j !best_l wu in
                 if s.s_task.res * more > !best then
                   (* one candidate a task: the latest end *)
                   match lower.(j) with
                   | Some c when c.c_wu >= wu -> ()
                   | _ -> lower.(j) <- Some { c_wl = !best_l; c_wu = wu; c_j = j });
              incr g
            done;
            k := !g
          done))
    by_lct;
  if ef then (
    (* The mirror. For each start L: the energy contained in [L, U) as U goes up the
       ends, and the window of least slack at or above each end. *)
    let last_l = ref min_int in
    Array.iter
      (fun il ->
        let wl = est il in
        if wl <> !last_l then (
          last_l := wl;
          Baguette_proof.Deadline.poll n;
          let e = ref 0 in
          for k = 0 to n - 1 do
            let i = by_lct.(k) in
            let wu = lct i in
            if est i >= wl then e := !e + free_energy i;
            slack.(k) <- max_int;
            if (k = n - 1 || lct by_lct.(k + 1) <> wu) && wl < wu && !e > 0 then
              slack.(k) <- supplied wl wu - !e - profiled wl wu
          done;
          let best = ref max_int and best_u = ref 0 in
          let k = ref (n - 1) in
          while !k >= 0 do
            let wu = lct by_lct.(!k) in
            if slack.(!k) < !best then (
              best := slack.(!k);
              best_u := wu);
            let g = ref !k in
            while !g >= 0 && lct by_lct.(!g) = wu do
              let j = by_lct.(!g) in
              let s = snaps.(j) in
              (if !best < max_int && est j < wl && wl < wu then
                 let more = Int.min s.s_task.dur (wu - wl) - comp_in j wl !best_u in
                 if s.s_task.res * more > !best then
                   (* one candidate a task: the earliest start *)
                   match upper.(j) with
                   | Some c when c.c_wl <= wl -> ()
                   | _ -> upper.(j) <- Some { c_wl = wl; c_wu = !best_u; c_j = j });
              decr g
            done;
            k := !g
          done))
      by_est;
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
