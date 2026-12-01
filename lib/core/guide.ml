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

type mode = Off | Phase | Lns

let mode_of_string = function
  | "" | "off" -> Some Off
  | "phase" -> Some Phase
  | "lns" -> Some Lns
  | _ -> None

let mode_to_string = function Off -> "off" | Phase -> "phase" | Lns -> "lns"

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

type t = {
  mode : mode;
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

let create mode n =
  {
    mode;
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
  t.over || t.nb_conflicts >= !unit

let start t =
  let n = Array.length t.perm in
  (* A partial Fisher-Yates draw of [k] distinct variables. *)
  let k = int_of_float (t.fraction *. float_of_int n) in
  let k = Stdlib.max 0 (Stdlib.min n k) in
  for i = 0 to k - 1 do
    let j = i + Random.State.int t.rng (n - i) in
    let x = t.perm.(i) in
    t.perm.(i) <- t.perm.(j);
    t.perm.(j) <- x
  done;
  (* Not filtered here: the store is still at the conflict's level. [pick] skips a
     variable fixed when its turn comes. *)
  t.fixed <- Array.sub t.perm 0 k;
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
  t.n_fixed <- t.n_fixed + Array.length t.fixed

let finish t =
  if t.active then (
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
  if t.mode = Lns && t.has_inc then (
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

let pick t store ~node =
  if (not t.active) || t.over then None
  else
    let lvl = Store.level store and tl = Store.trail_length store in
    if (node, lvl, tl) = t.last_node && still_valid store t.last_pick then t.last_pick
    else (
      t.last_node <- (node, lvl, tl);
      let r =
        if lvl <= t.last_level then (
          t.exhausted_now <- true;
          t.over <- true;
          None)
        else if t.placed then None
        else
          let rec scan () =
            if t.cursor >= Array.length t.fixed then (
              t.placed <- true;
              None)
            else
              let v = Var.of_int t.fixed.(t.cursor) in
              let d = Store.get store v in
              let s = t.inc.(t.fixed.(t.cursor)) in
              if Domain.is_fixed d || not (Domain.mem d s) then (
                t.cursor <- t.cursor + 1;
                scan ())
              else Some (v, s)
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
