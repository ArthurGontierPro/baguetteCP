(* guide.ml: the INCUMBENT as a search guide in an optimisation run -- solution-guided
   phase and large neighbourhood search (LNS) interleaved with the free search's
   restarts, on one thread. Built by M19-config-T7 under docs/DECISIONS.md D-0303, behind
   BAGUETTE_OPT=off|phase|lns, OFF by default: with it off no [t] exists and the search
   takes not one extra branch.

   Consistency level: none -- this is not a propagator. Governing records: D-0303 (what
   it does and why it needs no proof rule), D-0137 sections 1 and 3 (the restart and the
   saved phase it builds on), docs/SPEC.md 3.4 (the free search; under `--fixed-search`
   there are no restarts and no phases, and this module is never built).

   ---------------------------------------------------------------------------
   What it changes, and why the proof does not see it
   ---------------------------------------------------------------------------

   Two things, both of which the proof already has a shape for:

   - WHICH DECISION is taken. `phase` makes the value choice the incumbent's value of the
     variable the order chose, when that value is still in its domain (Demirovic, Chu and
     Stuckey, solution-based phase saving, CP 2018); it overrides the saved phase. `lns`
     adds, after a restart, a PREFIX of decisions: a random part of the variables, each
     at its incumbent value, before the order is asked anything. A decision is never a
     fact in this solver's proof (lib/core/search.ml's header): every line written under
     it is a decision-free trace line or a RUP nogood naming it, so a different decision
     writes different lines of the same kinds, each valid on its own.
   - WHEN a restart is taken. A neighbourhood ends with a restart to level 0 taken through
     [Search]'s existing restart path (an [NRestart 0] after a conflict that learned
     something): no nogood is written for the abandoned branch, the learned constraint is
     on the page and globally valid, and nothing claims the neighbourhood was searched.
     An improving solution found inside one is logged by `soli` exactly as anywhere else.
     D-0303 section 2 has the hand-checked `.opb`/`.pbp` pair (an abandoned neighbourhood
     then a later conclusion, VERIFIED; the claim "the neighbourhood is exhausted" written
     anyway, REJECTED as not RUP).

   So completeness and the conclusions are untouched: the Luby runs still grow without
   bound, and the neighbourhoods are inserted between two of them without being counted
   by the Luby schedule.

   ---------------------------------------------------------------------------
   The neighbourhood's life
   ---------------------------------------------------------------------------

   After every Luby restart, once an incumbent exists, a WINDOW of [unit * luby(w)]
   conflicts opens (w counts windows), so the neighbourhoods get about as many conflicts
   as the free runs. In it, neighbourhoods follow one another, each ending at the first
   conflict that learns something after one of:
     - IMPROVED: an improving solution was found in it;
     - EXHAUSTED: the search came back to a level of its prefix, so the free part has
       nothing better under the fixed part (the DFS then simply continues, outside the
       neighbourhood, until that conflict);
     - BUDGET: [unit] conflicts in it.
   The fixed FRACTION adapts as in CP-SAT's difficulty: exhausted means too easy, fix
   less (-0.05); budget means too hard, fix more (+0.05); within [0.1, 0.95], from 0.5.
   The prefix is drawn from every store variable by a generator seeded with a constant,
   so a run is deterministic (scripts/check_determinism.sh).

   EXHAUSTION is read from the levels of the nodes the order is asked at. During a dive
   each node is one level deeper than the last; the prefix takes levels [entry+1, L].
   A node at a level <= the last prefix level, once the prefix is placed, is the second
   child of a prefix decision or below it ([Search.branch_split] reopens the same level for
   the second child), i.e. the free part under the whole prefix is closed. The order is
   asked twice at some nodes (the staged form, then the full one); the search's node
   counter, with the level and the trail length, recognises the same node. The level and
   the trail length alone do NOT: the second child of a split reopens the same level, and
   its trail can have the length the first child's had, so a pick cached at the first
   child was handed back at the second with its variable fixed there (an
   [Invalid_argument] from [Search.branch_split] on 93 runs of D-0303's first campaign).
   A cached pick is also re-validated against the live domain before it is returned. *)

type mode = Off | Phase | Lns | Lns2

let mode_of_string = function
  | "" | "off" -> Some Off
  | "phase" -> Some Phase
  | "lns" -> Some Lns
  | "lns2" -> Some Lns2
  | _ -> None

let mode_to_string = function
  | Off -> "off"
  | Phase -> "phase"
  | Lns -> "lns"
  | Lns2 -> "lns2"

(* BAGUETTE_OPT, read once by [Search.default_config]; anything else FAILS (exit 2), the
   discipline of the other measurement knobs. *)
let mode_of_env () =
  match Sys.getenv_opt "BAGUETTE_OPT" with
  | None -> Off
  | Some v -> (
      match mode_of_string v with
      | Some m -> m
      | None ->
          prerr_endline
            (Printf.sprintf
               "baguette: BAGUETTE_OPT=%S is not a setting. Use off, phase or lns." v);
          exit 2)

(* The conflicts of one neighbourhood's budget and of a window's unit. A reference so that
   test/unit/test_search_strategy.ml can make neighbourhoods happen on models of a few
   variables; nothing in lib/ or bin/ sets it. *)
let unit = ref 100
let seed = 0x0303

(* TUNING KNOBS of lns2 (D-0307), read once; temporary, for the tuning runs. *)
let knob name default =
  match Sys.getenv_opt name with Some v when v <> "" -> v | _ -> default

let k_cands = knob "BAGUETTE_LNS2_CANDS" "search" (* search | all *)
let k_select = knob "BAGUETTE_LNS2_SELECT" "graph" (* graph | random | objgraph *)
let k_cap = int_of_string (knob "BAGUETTE_LNS2_CAP" "50")
let k_budget = int_of_string (knob "BAGUETTE_LNS2_BUDGET" "100")
let k_start = float_of_string (knob "BAGUETTE_LNS2_START" "0.5")

(* BAGUETTE_DIAG=1 (D-0307): why a neighbourhood ends. Counted always (a few increments per
   neighbourhood); the O(store) count of free variables at placement only under the
   switch. Printed by bin/main.ml as one `diag: lns` line. *)
let diag_on =
  match Sys.getenv_opt "BAGUETTE_DIAG" with Some ("1" | "on") -> true | _ -> false

type diag = {
  mutable d_planned : int; (* prefix variables drawn, summed *)
  mutable d_dec : int; (* prefix decisions taken (new nodes where [pick] answered) *)
  mutable d_skip_fixed : int;
      (* prefix variables already fixed at their turn, by propagation (not by their own
         earlier decision: an interior value takes two) *)
  mutable d_dec_vars : int; (* prefix variables decided (one or two decisions each) *)
  mutable d_skip_excl : int; (* prefix variables whose incumbent value was gone *)
  mutable d_placed : int; (* neighbourhoods whose prefix was placed *)
  mutable d_ex_prefix : int; (* exhausted before the prefix was placed *)
  mutable d_ex_free : int; (* exhausted after: the free part refuted *)
  mutable d_free_at_place : int; (* unfixed store variables at placement, summed (diag) *)
  mutable d_obj_fixed_at_place : int;
      (* placements where the objective was fixed (diag) *)
  mutable d_obj_width_at_place : int; (* its width hi - lo there, summed (diag) *)
  d_conf : int array; (* conflicts at the end: 0, 1, 2-5, 6-20, 21-100, > 100 *)
  mutable d_dec_at_ex_prefix : int;
      (* prefix decisions before an exhaustion in the prefix *)
}

let diag_create () =
  {
    d_planned = 0;
    d_dec = 0;
    d_skip_fixed = 0;
    d_dec_vars = 0;
    d_skip_excl = 0;
    d_placed = 0;
    d_ex_prefix = 0;
    d_ex_free = 0;
    d_free_at_place = 0;
    d_obj_fixed_at_place = 0;
    d_obj_width_at_place = 0;
    d_conf = Array.make 6 0;
    d_dec_at_ex_prefix = 0;
  }

type t = {
  mode : mode;
  obj : Var.t option; (* the objective variable, for the diagnosis only *)
  diag : diag;
  mutable nb_dec : int; (* this neighbourhood's prefix decisions *)
  mutable cur_decided : bool; (* the variable at the cursor was decided at least once *)
  (* lns2's structure, set once by [set_structure]: the candidate variables, each
     variable's constraints (those of scope <= the cap) and the constraints' scopes, and
     the stamps of one draw. *)
  mutable cands : int array;
  mutable adj : int array array;
  mutable cscope : int array array;
  mutable vstamp : int array;
  mutable cstamp : int array;
  mutable stamp : int;
  mutable obj_seeds : int array;
      (* objgraph: the variables sharing a constraint with the objective *)
  inc : int array; (* the incumbent's value of each store variable *)
  mutable has_inc : bool;
  rng : Random.State.t;
  perm : int array; (* scratch for drawing a prefix *)
  mutable fixed : int array; (* this neighbourhood's prefix, in the order it is decided *)
  mutable cursor : int;
  mutable active : bool; (* a neighbourhood is running *)
  mutable over : bool;
      (* it ended (improved or exhausted): restart at the next learning conflict *)
  mutable placed : bool; (* its prefix is placed *)
  mutable last_level : int;
  mutable last_node : int * int * int;
  mutable last_pick : (Var.t * int) option;
  mutable nb_conflicts : int;
  mutable window_left : int;
  mutable windows : int;
  mutable fraction : float;
  (* measurements, read by --stats *)
  mutable n_nb : int;
  mutable n_improved : int;
  mutable n_exhausted : int;
  mutable n_budget : int;
  mutable n_fixed : int;
  mutable n_phase_used : int;
  mutable improved_now : bool;
  mutable exhausted_now : bool;
}

let create ?obj mode n =
  {
    mode;
    obj;
    diag = diag_create ();
    nb_dec = 0;
    cur_decided = false;
    cands = Array.init n (fun i -> i);
    adj = [||];
    cscope = [||];
    vstamp = Array.make n 0;
    cstamp = [||];
    stamp = 0;
    obj_seeds = [||];
    inc = Array.make n 0;
    has_inc = false;
    rng = Random.State.make [| seed |];
    perm = Array.init n (fun i -> i);
    fixed = [||];
    cursor = 0;
    active = false;
    over = false;
    placed = false;
    last_level = -1;
    last_node = (-1, -1, -1);
    last_pick = None;
    nb_conflicts = 0;
    window_left = 0;
    windows = 0;
    fraction = (if mode = Lns2 then 1.0 -. k_start else 0.5);
    n_nb = 0;
    n_improved = 0;
    n_exhausted = 0;
    n_budget = 0;
    n_fixed = 0;
    n_phase_used = 0;
    improved_now = false;
    exhausted_now = false;
  }

let mode t = t.mode
let active t = t.active

(* An improving solution: every store variable's value. *)
let on_solution t (asn : (Var.t * int) list) =
  List.iter
    (fun (v, x) ->
      let i = Var.to_int v in
      if i >= 0 && i < Array.length t.inc then t.inc.(i) <- x)
    asn;
  t.has_inc <- true;
  if t.active then (
    t.improved_now <- true;
    t.over <- true)

(* The incumbent's value of [v], when there is one still in [v]'s live domain. *)
let incumbent t store v =
  if not t.has_inc then None
  else
    let i = Var.to_int v in
    if i < 0 || i >= Array.length t.inc then None
    else
      let s = t.inc.(i) in
      if Domain.mem (Store.get store v) s then (
        t.n_phase_used <- t.n_phase_used + 1;
        Some s)
      else None

(* A conflict inside a neighbourhood; [true] when the neighbourhood is to end at it. *)
let on_conflict t =
  t.nb_conflicts <- t.nb_conflicts + 1;
  t.window_left <- t.window_left - 1;
  t.over || t.nb_conflicts >= if t.mode = Lns2 then k_budget else !unit

(* lns2: the candidates (the search's variables, or every store variable) and the model's
   constraint scopes, from which the variable-constraint graph is built once, over the
   constraints whose scope is at most the cap. *)
let set_structure t ~(cands : int array) ~(scopes : int array array) =
  let n = Array.length t.vstamp in
  if k_cands = "search" && Array.length cands > 0 then t.cands <- cands;
  (match t.obj with
  | Some o when k_select = "objgraph" ->
      let o = Var.to_int o in
      let acc = Hashtbl.create 64 in
      Array.iter
        (fun sc ->
          if Array.exists (fun v -> v = o) sc then
            Array.iter (fun v -> if v <> o then Hashtbl.replace acc v ()) sc)
        scopes;
      t.obj_seeds <- Array.of_seq (Hashtbl.to_seq_keys acc);
      Array.sort Int.compare t.obj_seeds
  | _ -> ());
  if k_select = "graph" || k_select = "objgraph" then (
    let deg = Array.make n 0 in
    Array.iter
      (fun sc ->
        if Array.length sc <= k_cap then
          Array.iter (fun v -> if v >= 0 && v < n then deg.(v) <- deg.(v) + 1) sc)
      scopes;
    let adj = Array.map (fun d -> Array.make d 0) deg in
    let fill = Array.make n 0 in
    Array.iteri
      (fun c sc ->
        if Array.length sc <= k_cap then
          Array.iter
            (fun v ->
              if v >= 0 && v < n then (
                adj.(v).(fill.(v)) <- c;
                fill.(v) <- fill.(v) + 1))
            sc)
      scopes;
    t.adj <- adj;
    t.cscope <- scopes;
    t.cstamp <- Array.make (Array.length scopes) 0)

let shuffle rng (a : int array) =
  for i = Array.length a - 1 downto 1 do
    let j = Random.State.int rng (i + 1) in
    let x = a.(i) in
    a.(i) <- a.(j);
    a.(j) <- x
  done

(* lns2's draw: FREE [m] candidates, the rest of the candidates is the prefix (shuffled).
   [graph]: a breadth-first walk of the variable-constraint graph from a random candidate,
   restarted from another random one when it runs dry (OR-tools CP-SAT's
   VariableGraphNeighborhoodGenerator, cp_model_lns.h: "pick a random variable, then all the
   variable connected by some constraint to the first one, and so on"); [random]: [m] random
   candidates. *)
let draw2 t =
  let cands = t.cands in
  let nc = Array.length cands in
  let m = int_of_float ((1.0 -. t.fraction) *. float_of_int nc) in
  let m = Stdlib.max 1 (Stdlib.min nc m) in
  t.stamp <- t.stamp + 1;
  let st = t.stamp in
  let iscand = t.vstamp in
  (* [vstamp]: [st] = freed, [-st] = a candidate not freed (so membership is one load) *)
  Array.iter (fun v -> iscand.(v) <- -st) cands;
  let freed = ref 0 in
  (if (k_select = "graph" || k_select = "objgraph") && Array.length t.adj > 0 then (
     let q = Queue.create () in
     let seen = Hashtbl.create 64 in
     let push v =
       if not (Hashtbl.mem seen v) then (
         Hashtbl.replace seen v ();
         Queue.add v q)
     in
     if k_select = "objgraph" && Array.length t.obj_seeds > 0 then
       push t.obj_seeds.(Random.State.int t.rng (Array.length t.obj_seeds));
     while !freed < m do
       if Queue.is_empty q then (
         (* every candidate seen so far is freed, and [!freed < m <= nc]: an unseen one
            exists; scan for it from a random offset *)
         let o = Random.State.int t.rng nc in
         let i = ref 0 in
         while Hashtbl.mem seen cands.((o + !i) mod nc) do
           incr i
         done;
         push cands.((o + !i) mod nc));
       let v = Queue.pop q in
       if iscand.(v) = -st then (
         iscand.(v) <- st;
         incr freed);
       Array.iter
         (fun c ->
           if t.cstamp.(c) <> st then (
             t.cstamp.(c) <- st;
             Array.iter push t.cscope.(c)))
         t.adj.(v)
     done)
   else
     let p = Array.copy cands in
     for i = 0 to m - 1 do
       let j = i + Random.State.int t.rng (nc - i) in
       let x = p.(i) in
       p.(i) <- p.(j);
       p.(j) <- x;
       iscand.(p.(i)) <- st
     done);
  let fixed =
    Array.of_list (List.filter (fun v -> iscand.(v) <> st) (Array.to_list cands))
  in
  shuffle t.rng fixed;
  fixed

let start t =
  let n = Array.length t.perm in
  (* A partial Fisher-Yates draw of [k] distinct variables. *)
  let k = int_of_float (t.fraction *. float_of_int n) in
  let k = Stdlib.max 0 (Stdlib.min n (if t.mode = Lns2 then 0 else k)) in
  for i = 0 to k - 1 do
    let j = i + Random.State.int t.rng (n - i) in
    let x = t.perm.(i) in
    t.perm.(i) <- t.perm.(j);
    t.perm.(j) <- x
  done;
  (* Not filtered here: the store is still at the conflict's level. [pick] skips a
     variable fixed when its turn comes. *)
  t.fixed <- (if t.mode = Lns2 then draw2 t else Array.sub t.perm 0 k);
  t.cursor <- 0;
  t.active <- true;
  t.over <- false;
  t.placed <- false;
  t.last_level <- -1;
  t.last_node <- (-1, -1, -1);
  t.last_pick <- None;
  t.nb_conflicts <- 0;
  t.improved_now <- false;
  t.exhausted_now <- false;
  t.n_nb <- t.n_nb + 1;
  t.nb_dec <- 0;
  t.cur_decided <- false;
  t.diag.d_planned <- t.diag.d_planned + Array.length t.fixed;
  t.n_fixed <- t.n_fixed + Array.length t.fixed

let conf_bucket c =
  if c = 0 then 0
  else if c = 1 then 1
  else if c <= 5 then 2
  else if c <= 20 then 3
  else if c <= 100 then 4
  else 5

let finish t =
  if t.active then (
    let b = conf_bucket t.nb_conflicts in
    t.diag.d_conf.(b) <- t.diag.d_conf.(b) + 1;
    if t.improved_now then t.n_improved <- t.n_improved + 1
    else if t.exhausted_now then (
      t.n_exhausted <- t.n_exhausted + 1;
      t.fraction <- Float.max 0.1 (t.fraction -. 0.05))
    else (
      t.n_budget <- t.n_budget + 1;
      t.fraction <- Float.min 0.95 (t.fraction +. 0.05));
    t.active <- false;
    t.fixed <- [||])

(* A restart is being taken. [luby]: it is the Luby schedule's (a window opens); else it
   is a neighbourhood's own end. Starts the next neighbourhood when there is one to start. *)
let on_restart t ~luby =
  finish t;
  if (t.mode = Lns || t.mode = Lns2) && t.has_inc then (
    if luby then (
      t.windows <- t.windows + 1;
      t.window_left <- !unit * Restart.luby t.windows);
    if t.window_left > 0 then start t)

(* The next prefix decision ([node] is the search's node counter): a variable of the prefix and its incumbent value, or [None]
   when the prefix is placed, or no neighbourhood is running. Tracks exhaustion (the
   header's rule). *)
let still_valid store = function
  | None -> true
  | Some (v, s) ->
      let d = Store.get store v in
      (not (Domain.is_fixed d)) && Domain.mem d s

let placement_diag t store =
  let free = ref 0 in
  for i = 0 to Store.n_vars store - 1 do
    if not (Domain.is_fixed (Store.get store (Var.of_int i))) then incr free
  done;
  t.diag.d_free_at_place <- t.diag.d_free_at_place + !free;
  match t.obj with
  | None -> ()
  | Some o ->
      let d = Store.get store o in
      if Domain.is_fixed d then
        t.diag.d_obj_fixed_at_place <- t.diag.d_obj_fixed_at_place + 1;
      t.diag.d_obj_width_at_place <-
        t.diag.d_obj_width_at_place + (Domain.hi d - Domain.lo d)

let pick t store ~node =
  if (not t.active) || t.over then None
  else
    let lvl = Store.level store and tl = Store.trail_length store in
    if (node, lvl, tl) = t.last_node && still_valid store t.last_pick then t.last_pick
    else (
      t.last_node <- (node, lvl, tl);
      let r =
        if lvl <= t.last_level then (
          if t.placed then t.diag.d_ex_free <- t.diag.d_ex_free + 1
          else (
            t.diag.d_ex_prefix <- t.diag.d_ex_prefix + 1;
            t.diag.d_dec_at_ex_prefix <- t.diag.d_dec_at_ex_prefix + t.nb_dec);
          t.exhausted_now <- true;
          t.over <- true;
          None)
        else if t.placed then None
        else
          let rec scan () =
            if t.cursor >= Array.length t.fixed then (
              t.placed <- true;
              t.diag.d_placed <- t.diag.d_placed + 1;
              if diag_on then placement_diag t store;
              None)
            else
              let v = Var.of_int t.fixed.(t.cursor) in
              let d = Store.get store v in
              let s = t.inc.(t.fixed.(t.cursor)) in
              if Domain.is_fixed d || not (Domain.mem d s) then (
                if t.cur_decided then t.diag.d_dec_vars <- t.diag.d_dec_vars + 1
                else if Domain.is_fixed d then
                  t.diag.d_skip_fixed <- t.diag.d_skip_fixed + 1
                else t.diag.d_skip_excl <- t.diag.d_skip_excl + 1;
                t.cur_decided <- false;
                t.cursor <- t.cursor + 1;
                scan ())
              else (
                t.nb_dec <- t.nb_dec + 1;
                t.cur_decided <- true;
                t.diag.d_dec <- t.diag.d_dec + 1;
                Some (v, s))
          in
          let r = scan () in
          t.last_level <- lvl;
          r
      in
      t.last_pick <- r;
      r)

let n_nb t = t.n_nb
let n_improved t = t.n_improved
let n_exhausted t = t.n_exhausted
let n_budget t = t.n_budget
let n_fixed t = t.n_fixed
let n_phase_used t = t.n_phase_used
let fraction t = t.fraction

(* The `diag: lns` line's fields, for bin/main.ml. *)
let diag_line t =
  let d = t.diag in
  Printf.sprintf
    "nbhds=%d improved=%d exhausted=%d budget=%d ex_prefix=%d ex_free=%d placed=%d \
     planned=%d dec=%d dec_vars=%d skip_fixed=%d skip_excl=%d dec_at_ex_prefix=%d \
     free_at_place=%d obj_fixed_at_place=%d obj_width_at_place=%d conf0=%d conf1=%d \
     conf2_5=%d conf6_20=%d conf21_100=%d conf100p=%d fraction=%.2f"
    t.n_nb t.n_improved t.n_exhausted t.n_budget d.d_ex_prefix d.d_ex_free d.d_placed
    d.d_planned d.d_dec d.d_dec_vars d.d_skip_fixed d.d_skip_excl d.d_dec_at_ex_prefix
    d.d_free_at_place d.d_obj_fixed_at_place d.d_obj_width_at_place d.d_conf.(0)
    d.d_conf.(1) d.d_conf.(2) d.d_conf.(3) d.d_conf.(4) d.d_conf.(5) t.fraction
