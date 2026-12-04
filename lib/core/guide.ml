(* guide.ml: the INCUMBENT as a search guide in an optimisation run -- solution-guided
   phase and large neighbourhood search (LNS) interleaved with the free search's
   restarts, on one thread. Built by M19-config-T7 under docs/DECISIONS.md D-0303, behind
   BAGUETTE_OPT=off|phase|lns|lns2 (lns2: D-0307). The DEFAULT is lns2 since D-0312 (it was
   off from D-0303 to D-0312): an optimisation under the free search builds a [t] unless
   BAGUETTE_OPT=off is given, and with `off` no [t] exists and the search takes not one extra
   branch, which is the search of a build before D-0312. A satisfaction problem and a run
   under `--fixed-search` never build one, whatever the setting.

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

   LNS2 (`BAGUETTE_OPT=lns2`, D-0307) differs in two things, both measured on the tuning set:
   the prefix is drawn from the variables of the model's SEARCH ANNOTATION (every store
   variable when there is none), and a neighbourhood's budget is 30 conflicts (3/10 of
   [unit]). Why: under `lns`, 96 % of the neighbourhoods were exhausted and 83 % before
   their prefix was even placed, after about 97 prefix decisions; a random fraction of
   EVERY store variable puts introduced variables (sums, reified Booleans, the objective's
   own definitions) at their incumbent values, and that with the cut "better than the
   incumbent" is refuted at once. Over the search variables the auxiliaries follow from
   the prefix by propagation instead: 9 % exhausted in the prefix, 10 % improved instead
   of 2 %. A walk of the variable-constraint graph from a random variable, or from the
   objective's constraints, was measured too and was no better than the random draw
   (D-0307 section 2). Same prefix, same end, same proof story: only which variables and
   how long.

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

(* The mode of a run that does not set BAGUETTE_OPT (D-0312): lns2, which passed D-0307's
   rule on the held-out set in both modes. [Off] here is the whole revert. *)
let default_mode = Lns2

(* BAGUETTE_OPT, read once by [Search.default_config]; anything else FAILS (exit 2), the
   discipline of the other measurement knobs. *)
let mode_of_env () =
  match Sys.getenv_opt "BAGUETTE_OPT" with
  | None -> default_mode
  | Some v -> (
      match mode_of_string v with
      | Some m -> m
      | None ->
          prerr_endline
            (Printf.sprintf
               "baguette: BAGUETTE_OPT=%S is not a setting. Use off, phase, lns or lns2."
               v);
          exit 2)

(* The conflicts of one neighbourhood's budget and of a window's unit. A reference so that
   test/unit/test_search_strategy.ml can make neighbourhoods happen on models of a few
   variables; nothing in lib/ or bin/ sets it. *)
let unit = ref 100
let seed = 0x0303

(* lns2's neighbourhood budget (D-0307): 30 conflicts at the default [unit], chosen on the
   tuning set among 15, 30, 50, 100 and 300. *)
let budget2 () = Stdlib.max 1 (!unit * 3 / 10)

(* BAGUETTE_DIAG=1 (D-0307): why a neighbourhood ends. Counted always (a few increments per
   neighbourhood); the O(store) count of free variables at placement only under the
   switch. Printed by bin/main.ml as one `diag: lns` line. *)
let diag_on =
  match Sys.getenv_opt "BAGUETTE_DIAG" with Some ("1" | "on") -> true | _ -> false

(* TUNING ONLY (D-0320), removed before the merge: the knobs of the candidates, read from
   BAGUETTE_LNS_TUNE as `k=v,k=v`. All zero is lns2 as it is. *)
type tune = {
  stall : int; (* (a) a window opens only after [stall] free runs in a row without an improvement *)
  small : int; (* (b) an improving neighbourhood whose step * [small] < the gap widens the next *)
  decay : int; (* (c) the window weight halves at a window without improvement, down to 2^-decay *)
  bandit : int; (* (d) the weight follows the gains of each kind; floor 2^-bandit *)
  nbphase : int; (* 1: the incumbent's value is taken inside a window only *)
  cpsat : int; (* 1: the fraction moves by CP-SAT's factor instead of 0.05 *)
  once : int; (* 1: the [stall] gate holds only until it first lets a window open *)
}

let tune =
  let d = { stall = 0; small = 0; decay = 0; bandit = 0; nbphase = 0; cpsat = 0; once = 0 } in
  match Sys.getenv_opt "BAGUETTE_LNS_TUNE" with
  | None | Some "" -> d
  | Some s ->
      List.fold_left
        (fun d kv ->
          match String.split_on_char '=' kv with
          | [ "stall"; v ] -> { d with stall = int_of_string v }
          | [ "small"; v ] -> { d with small = int_of_string v }
          | [ "decay"; v ] -> { d with decay = int_of_string v }
          | [ "bandit"; v ] -> { d with bandit = int_of_string v }
          | [ "nbphase"; v ] -> { d with nbphase = int_of_string v }
          | [ "cpsat"; v ] -> { d with cpsat = int_of_string v }
          | [ "once"; v ] -> { d with once = int_of_string v }
          | _ ->
              prerr_endline ("baguette: BAGUETTE_LNS_TUNE: bad item " ^ kv);
              exit 2)
        d
        (String.split_on_char ':' s)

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
  mutable d_conf_nb : int; (* conflicts inside neighbourhoods *)
  mutable d_conf_free : int; (* conflicts of the free runs, once the guide exists *)
  mutable d_sol_nb : int; (* improving solutions found inside a neighbourhood *)
  mutable d_sol_free : int; (* ... and by a free run, the first one excluded *)
  mutable d_gain_nb : int; (* the objective's move, summed, inside neighbourhoods *)
  mutable d_gain_free : int; (* ... and in the free runs *)
  mutable d_win_open : int; (* windows opened *)
  mutable d_win_skip : int; (* Luby restarts at which no window opened, an incumbent existing *)
  mutable d_win_empty : int; (* windows closed without an improvement *)
  mutable d_widen : int; (* neighbourhoods widened after a small step *)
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
    d_conf_nb = 0;
    d_conf_free = 0;
    d_sol_nb = 0;
    d_sol_free = 0;
    d_gain_nb = 0;
    d_gain_free = 0;
    d_win_open = 0;
    d_win_skip = 0;
    d_win_empty = 0;
    d_widen = 0;
  }

type t = {
  mode : mode;
  obj : Var.t option; (* the objective variable, for the diagnosis only *)
  diag : diag;
  mutable nb_dec : int; (* this neighbourhood's prefix decisions *)
  mutable cur_decided : bool; (* the variable at the cursor was decided at least once *)
  mutable cands : int array;
      (* lns2: the variables a prefix is drawn from, set once by [set_structure] (the
         search's variables); every store variable until then *)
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
  (* D-0320 *)
  mutable stall_runs : int; (* free runs in a row without an improvement *)
  mutable started : bool; (* the stall gate let a window open once *)
  mutable run_improved : bool; (* the free run under way improved the incumbent *)
  mutable win_open : bool; (* a window is open *)
  mutable win_improved : bool; (* a neighbourhood of the open window improved *)
  mutable weight : float; (* the share of [unit * luby(w)] a window gets *)
  mutable credit : float; (* conflicts owed to the neighbourhoods, not yet a window *)
  mutable ep_gain_nb : float; (* the objective's move since the last Luby restart, by kind *)
  mutable ep_gain_free : float;
  mutable nb_gain : int; (* the objective's move inside this neighbourhood *)
  mutable nb_gap : int; (* the objective's width when this neighbourhood started *)
  mutable changes : int; (* CP-SAT's count of fraction changes *)
}

let create ?obj mode n =
  {
    mode;
    obj;
    diag = diag_create ();
    nb_dec = 0;
    cur_decided = false;
    cands = Array.init n (fun i -> i);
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
    fraction = 0.5;
    n_nb = 0;
    n_improved = 0;
    n_exhausted = 0;
    n_budget = 0;
    n_fixed = 0;
    n_phase_used = 0;
    improved_now = false;
    exhausted_now = false;
    stall_runs = 0;
    started = false;
    run_improved = false;
    win_open = false;
    win_improved = false;
    weight = 1.0;
    credit = 0.0;
    ep_gain_nb = 0.0;
    ep_gain_free = 0.0;
    nb_gain = 0;
    nb_gap = -1;
    changes = 0;
  }

let mode t = t.mode
let active t = t.active

(* An improving solution: every store variable's value. *)
let on_solution t (asn : (Var.t * int) list) =
  let oi = match t.obj with Some o -> Var.to_int o | None -> -1 in
  let known = t.has_inc && oi >= 0 && oi < Array.length t.inc in
  let before = if known then t.inc.(oi) else 0 in
  List.iter
    (fun (v, x) ->
      let i = Var.to_int v in
      if i >= 0 && i < Array.length t.inc then t.inc.(i) <- x)
    asn;
  let gain = if known then abs (t.inc.(oi) - before) else 0 in
  if t.active then (
    t.diag.d_sol_nb <- t.diag.d_sol_nb + 1;
    t.diag.d_gain_nb <- t.diag.d_gain_nb + gain;
    t.ep_gain_nb <- t.ep_gain_nb +. float_of_int gain;
    t.nb_gain <- t.nb_gain + gain;
    t.win_improved <- true)
  else (
    if t.has_inc then (
      t.diag.d_sol_free <- t.diag.d_sol_free + 1;
      t.diag.d_gain_free <- t.diag.d_gain_free + gain;
      t.ep_gain_free <- t.ep_gain_free +. float_of_int gain);
    t.run_improved <- true);
  t.has_inc <- true;
  if t.active then (
    t.improved_now <- true;
    t.over <- true)

(* The incumbent's value of [v], when there is one still in [v]'s live domain. *)
let incumbent t store v =
  if (not t.has_inc) || (tune.nbphase = 1 && not t.win_open) then None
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
  t.diag.d_conf_nb <- t.diag.d_conf_nb + 1;
  t.nb_conflicts <- t.nb_conflicts + 1;
  t.window_left <- t.window_left - 1;
  t.over || t.nb_conflicts >= if t.mode = Lns2 then budget2 () else !unit

(* A conflict of a free run. *)
let on_free_conflict t = t.diag.d_conf_free <- t.diag.d_conf_free + 1

(* lns2: the candidates, the variables of the model's search annotation when it has one
   (Search reads them off the annotation's phases); an empty array keeps every store
   variable. *)
let set_structure t ~(cands : int array) = if Array.length cands > 0 then t.cands <- cands

(* lns2's draw: a random FRACTION of the candidates, in random order (a partial
   Fisher-Yates over a copy). *)
let draw2 t =
  let p = Array.copy t.cands in
  let nc = Array.length p in
  let k = Stdlib.max 0 (Stdlib.min nc (int_of_float (t.fraction *. float_of_int nc))) in
  for i = 0 to k - 1 do
    let j = i + Random.State.int t.rng (nc - i) in
    let x = p.(i) in
    p.(i) <- p.(j);
    p.(j) <- x
  done;
  Array.sub p 0 k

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
  t.nb_gain <- 0;
  t.nb_gap <- -1;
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
    (* CP-SAT's AdaptiveParameterValue on the FREE part 1 - fraction (its difficulty). *)
    let factor () =
      t.changes <- t.changes + 1;
      1.0 +. (1.0 /. sqrt (float_of_int (t.changes + 1)))
    in
    let widen () =
      if tune.cpsat = 1 then (
        let f = factor () and d = 1.0 -. t.fraction in
        let d = Float.min (1.0 -. ((1.0 -. d) /. f)) (d *. f) in
        t.fraction <- Float.max 0.1 (1.0 -. d))
      else t.fraction <- Float.max 0.1 (t.fraction -. 0.05)
    and narrow () =
      if tune.cpsat = 1 then (
        let f = factor () and d = 1.0 -. t.fraction in
        let d = Float.max (d /. f) (1.0 -. ((1.0 -. d) *. f)) in
        t.fraction <- Float.min 0.95 (1.0 -. d))
      else t.fraction <- Float.min 0.95 (t.fraction +. 0.05)
    in
    if t.improved_now then (
      t.n_improved <- t.n_improved + 1;
      if tune.small > 0 && t.nb_gap >= 0 && t.nb_gain * tune.small < t.nb_gap then (
        t.diag.d_widen <- t.diag.d_widen + 1;
        widen ()))
    else if t.exhausted_now then (
      t.n_exhausted <- t.n_exhausted + 1;
      widen ())
    else (
      t.n_budget <- t.n_budget + 1;
      narrow ());
    t.active <- false;
    t.fixed <- [||])

(* A restart is being taken. [luby]: it is the Luby schedule's (a window opens); else it
   is a neighbourhood's own end. Starts the next neighbourhood when there is one to start. *)
let close_window t =
  if t.win_open then (
    t.win_open <- false;
    if not t.win_improved then t.diag.d_win_empty <- t.diag.d_win_empty + 1;
    if tune.decay > 0 then
      t.weight <-
        (if t.win_improved then Float.min 1.0 (t.weight *. 2.0)
         else Float.max (1.0 /. float_of_int (1 lsl tune.decay)) (t.weight /. 2.0)))

let on_restart t ~luby =
  finish t;
  if (t.mode = Lns || t.mode = Lns2) && t.has_inc then (
    if luby then (
      close_window t;
      if t.run_improved then t.stall_runs <- 0 else t.stall_runs <- t.stall_runs + 1;
      t.run_improved <- false;
      if tune.bandit > 0 then (
        let g = t.ep_gain_nb +. t.ep_gain_free in
        let floor = 1.0 /. float_of_int (1 lsl tune.bandit) in
        t.weight <-
          Float.max floor
            (if g > 0.0 then (t.weight +. (t.ep_gain_nb /. g)) /. 2.0 else t.weight /. 2.0));
      t.ep_gain_nb <- 0.0;
      t.ep_gain_free <- 0.0;
      t.windows <- t.windows + 1;
      let quota = float_of_int (!unit * Restart.luby t.windows) *. t.weight in
      let budget =
        float_of_int (if t.mode = Lns2 then budget2 () else Stdlib.min 1 !unit)
      in
      if t.stall_runs < tune.stall && not (tune.once = 1 && t.started) then
        t.diag.d_win_skip <- t.diag.d_win_skip + 1
      else (
        t.started <- true;
        t.credit <- t.credit +. quota;
        if t.weight >= 1.0 || t.credit >= budget then (
          t.window_left <- int_of_float t.credit;
          t.credit <- 0.0;
          t.win_open <- true;
          t.win_improved <- false;
          t.diag.d_win_open <- t.diag.d_win_open + 1)
        else t.diag.d_win_skip <- t.diag.d_win_skip + 1));
    if t.window_left > 0 then start t else close_window t)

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
          (if t.last_level < 0 then
             match t.obj with
             | Some o ->
                 let d = Store.get store o in
                 t.nb_gap <- Domain.hi d - Domain.lo d
             | None -> ());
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
     conf2_5=%d conf6_20=%d conf21_100=%d conf100p=%d conf_nb=%d conf_free=%d sol_nb=%d \
     sol_free=%d gain_nb=%d gain_free=%d win_open=%d win_skip=%d win_empty=%d widen=%d \
     weight=%.3f fraction=%.2f"
    t.n_nb t.n_improved t.n_exhausted t.n_budget d.d_ex_prefix d.d_ex_free d.d_placed
    d.d_planned d.d_dec d.d_dec_vars d.d_skip_fixed d.d_skip_excl d.d_dec_at_ex_prefix
    d.d_free_at_place d.d_obj_fixed_at_place d.d_obj_width_at_place d.d_conf.(0)
    d.d_conf.(1) d.d_conf.(2) d.d_conf.(3) d.d_conf.(4) d.d_conf.(5) d.d_conf_nb
    d.d_conf_free d.d_sol_nb d.d_sol_free d.d_gain_nb d.d_gain_free d.d_win_open
    d.d_win_skip d.d_win_empty d.d_widen t.weight t.fraction
