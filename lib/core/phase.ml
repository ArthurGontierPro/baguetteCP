(* phase.ml: PHASE SAVING over order literals -- the value a variable was last fixed at
   (Pipatsrisawat and Darwiche, SAT 2007). Built by M10-search-strategy-T2 (restarts and
   phase saving behind flags) under docs/DECISIONS.md D-0137 section 3, which decided
   that a saved phase changes the value choice only and adds no decision shape and no
   proof line.

   Consistency level: none -- this is not a propagator. Governing records: D-0137 section 3
   (what is saved, what it changes), docs/SPEC.md 3.4 (it is opt-in: `--phase-saving`).

   ---------------------------------------------------------------------------
   What is saved, and when
   ---------------------------------------------------------------------------

   One value per variable: the value it was FIXED at, read when the decision level that
   fixed it is UNDONE. lib/core/search.ml calls [save_level] immediately before each
   [Store.backtrack], and this walks the entries of the level about to be popped. An entry
   whose [now] domain is a single value saves that value for its variable; an entry that
   only narrowed saves nothing. Within one level a domain only shrinks (I-D3), so once a
   variable is fixed in a level its value cannot change in that level and the walk's order
   does not matter. That is SAT's "save on unassignment", and for a Boolean it is exactly
   the saved polarity.

   The cost is one look at each popped entry, once, which is what popping it already
   costs. Nothing is saved on a path that never backtracks, and nothing needs to be. To
   FIND the level's first entry it pays O(depth) more per backtrack: [Store.level_marks]
   lists every mark and [List.nth] walks to the level's. The file-by-file review of the
   learning modules (M16-file-review-T3, D-0191) measured that cost. It is linear in the
   depth per node, quadratic only in a run whose every node backtracks from the bottom of
   a deep stack; measured 0.2 % median and 1.0 % at most of the lane's samples under
   `--restarts luby:1 --phase-saving`, so it stays until the store offers one mark by its
   level.

   ---------------------------------------------------------------------------
   What it changes: the value choice, never the variable choice
   ---------------------------------------------------------------------------

   [saved] answers "is there a saved value still in [v]'s domain?". Turning that into a
   decision is Search's, because the decision type is Search's and this module must not
   depend on it. [Search.value_decision] always makes it a one-literal split that keeps
   the saved value in the first branch, never D-0077's assignment decision [x = s]; the
   reason is in D-0137 section 3's addendum and in the comment above
   [Search.value_decision]. No decision shape and no proof line is added (D-0137 section
   3).

   This module never reads the live store except through [save_level]'s walk of the
   level being popped and [saved]'s membership test, and holds no state that a backtrack
   could make stale: a saved value is a HINT, checked against the live domain each time it
   is used, so a value that has since been pruned away simply is not offered. *)

(* ---------------------------------------------------------------------------
   The scope switch (M19-config-T14, D-0309): BAGUETTE_PHASE_VARS
   ---------------------------------------------------------------------------

   [all], the default, is the text above: a saved value replaces the value choice of
   every variable on every run, the annotation's included. Two narrower settings:

   - [unannotated]: the variables the model's search annotation names keep the
     annotation's own value choice (its [indomain_max], say) on every run, and a saved
     value is offered for the others only. [saved] withholds it.
   - [activity-runs]: under the alternating order (`--search alternate`, the free
     search), a saved value is offered on the activity runs only, so an annotation run is
     the annotation entirely, variable and value. Search wraps the activity order alone
     ([activity_runs_only]); under any other order this setting is [all].

   Both are measurement switches for the question "does the free search lose the
   annotation's value order to phase saving", OFF by default, and they change a value
   choice only, so the proof does not see them. Anything else FAILS (exit 2). *)
type vars = All_vars | Unannotated | Activity_runs

let vars_of_string = function
  | "all" -> Some All_vars
  | "unannotated" -> Some Unannotated
  | "activity-runs" -> Some Activity_runs
  | _ -> None

let vars_of_env () =
  match Sys.getenv_opt "BAGUETTE_PHASE_VARS" with
  | None -> All_vars
  | Some v -> (
      match vars_of_string v with
      | Some m -> m
      | None ->
          prerr_endline
            (Printf.sprintf
               "baguette: BAGUETTE_PHASE_VARS=%S is not a setting. Use all, unannotated \
                or activity-runs."
               v);
          exit 2)

(* ---------------------------------------------------------------------------
   Target and best phases, and rephasing (M19-config-T3, D-0339): BAGUETTE_TARGET_PHASE
   ---------------------------------------------------------------------------

   Biere and Fleury, "Chasing target phases" (POS 2020), as Kissat and CaDiCaL run them,
   over this solver's integer variables. A phase is a VALUE, and what a value changes is
   the value choice only, as phase saving above: no decision shape and no proof line.

   - The TARGET phase is the assignment of the longest conflict-free trail since the last
     restart. At a conflict at level [d], the trail below level [d] was a fixpoint
     ([Store.trail_mark_at store (d - 1)] entries long); when it is longer than the one
     the target was taken from, every variable FIXED on it is copied, as its value
     ([on_conflict]). Under [target] and [on], a target value still in the variable's
     domain replaces the saved one in [saved]. A restart forgets the target
     ([on_restart]).
   - The BEST phase is the same copy for the longest conflict-free trail of the whole
     solve, never forgotten.
   - REPHASING, under [rephase] and [on]: at the first restart after every [interval * k]
     conflicts (k the rephases so far plus one, CaDiCaL's arithmetic schedule), the saved
     phases are reset, alternately to the BEST phase (each variable the best trail fixed
     takes that value) and to the ORIGINAL phase (every saved value forgotten, so the
     order's own value choice, the annotation's, comes back until new values are saved).
     Kissat also rephases to the inverted original, to a local-search walk and to a
     flipped assignment; the inverted phase of an integer is the opposite end of its
     domain and has no counterpart in an annotation, and there is no local search here,
     so neither is built.

   The size of a trail is its number of ENTRIES (bound changes), as Kissat's is its number
   of assigned literals: one entry changes one variable's bound, so a longer trail has
   settled more of the order encoding. Measured on the gap workload's losses (D-0339
   section 1), the longest trail of a run is also its most fixed variables, to within a
   few.

   The constants are the literature's, NOT measured here: the rephase interval of 1 000
   conflicts is CaDiCaL's `rephaseint` and the arithmetic growth its schedule; the
   target's reset at every restart is Kissat's. They were measured by SAT solvers on SAT
   competition instances, with no propagators, no proof and a node a hundred times cheaper
   than this one. They are a starting hypothesis (D-0339 section 2).

   The cost: one walk of the conflict-free trail each time a target or a best is taken,
   which happens only when the trail is longer than the last one taken since the restart
   (target) or ever (best); [on_conflict] reads one integer otherwise. Under [off] (the
   default) no array is allocated and every hook returns at its first test. *)
type target = Target_off | Target_only | Rephase_only | Target_rephase

let target_of_string = function
  | "off" -> Some Target_off
  | "target" -> Some Target_only
  | "rephase" -> Some Rephase_only
  | "on" -> Some Target_rephase
  | _ -> None

let target_of_env () =
  match Sys.getenv_opt "BAGUETTE_TARGET_PHASE" with
  | None | Some "" -> Target_off
  | Some v -> (
      match target_of_string v with
      | Some m -> m
      | None ->
          prerr_endline
            (Printf.sprintf
               "baguette: BAGUETTE_TARGET_PHASE=%S is not a setting. Use off, target, \
                rephase or on."
               v);
          exit 2)

(* CaDiCaL's `rephaseint`. A reference so that a unit test can make rephasing happen on a
   model that has a handful of conflicts; nothing else writes it. *)
let rephase_interval = ref 1000

(* ---------------------------------------------------------------------------
   The re-descent replay (D-0339 section 3): BAGUETTE_REDESCENT=replay
   ---------------------------------------------------------------------------

   What D-0339 section 1 measured on the CDCL loop: after a backjump from [d] to [b], the
   decisions of the levels [b + 1 .. d - 1] are undone though the learned constraint
   names none of them, and the re-descent does not take them again. The saved values are
   kept (at the next conflict 0.6 to 1.4 % of the undone decisions are false), but the
   ORDER moves (26 to 45 % of the re-descent's decisions pick another variable while the
   undone decision is still open: first-fail reads domains the assertion changed, the
   activity order was just bumped), and the next conflict comes before half of them are
   back.

   Under [replay] the re-descent takes the undone decisions first, oldest first, each
   still OPEN one as the same one-literal decision (a true one is skipped, the assertion
   or its consequences implied it; a false one is skipped, they refuted it), and asks the
   order only once none is left. The jump itself is untouched: the search still goes back
   to the level the learned constraint asserts at, the constraint propagates there with
   its own level, and everything after it is propagated under it. What is replayed is a
   CHOICE of decisions, so the proof sees ordinary decisions, and no line is new.

   The queue: a jump puts its undone decisions before what an earlier jump left unreplayed
   (those came from deeper in an older trail); a restart (a Luby run or a neighbourhood's
   end) empties it, since a restart is meant to change the order; [dfs] never fills it.
   It is capped at [replay_cap] literals, the oldest dropped. *)
let redescent_of_env () =
  match Sys.getenv_opt "BAGUETTE_REDESCENT" with
  | None | Some ("" | "off") -> false
  | Some "replay" -> true
  | Some v ->
      prerr_endline
        (Printf.sprintf
           "baguette: BAGUETTE_REDESCENT=%S is not a setting. Use off or replay." v);
      exit 2

let replay_cap = 100_000

type t = {
  value : int array;
  has : Bytes.t; (* '\001' where [value] holds a saved value *)
  mutable n_saves : int;
      (* values written, over the run: a measurement, read by --stats *)
  mutable n_used : int; (* decisions whose value a saved phase chose *)
  vars : vars;
  mutable annotated : Bytes.t option;
      (* [Some m] under [Unannotated] once [set_annotated] has run: m.[i] = '\001' iff
         the annotation names variable i, whose saved value [saved] then withholds *)
  target : target;
  t_val : int array; (* the target phase: t_val.(i) holds iff t_gen.(i) = t_cur > 0 *)
  t_gen : int array;
  mutable t_cur : int;
  mutable t_size : int; (* the length of the trail the target was taken from, 0 none *)
  b_val : int array; (* the best phase, the same way *)
  b_gen : int array;
  mutable b_cur : int;
  mutable b_size : int;
  mutable rephases : int;
  mutable next_rephase : int; (* conflicts *)
  mutable n_target_used : int; (* decisions whose value the target phase chose *)
  mutable n_target_taken : int;
  mutable n_best_taken : int;
  mutable n_rephase_best : int;
  mutable n_rephase_original : int;
  redescent : bool;
  mutable queue : Baguette_proof.Lit.t list;
      (* the undone decisions to take again, oldest first *)
  mutable queue_len : int;
  mutable restarted : bool;
      (* a restart since the last jump: that jump is the restart's *)
  mutable n_replayed : int;
  mutable n_replay_true : int;
  mutable n_replay_false : int;
}

let uses_target t =
  match t.target with Target_only | Target_rephase -> true | _ -> false

let uses_rephase t =
  match t.target with Rephase_only | Target_rephase -> true | _ -> false

let create ?(vars = All_vars) ?(target = Target_off) ?(redescent = false) n_vars =
  let arr () = if target = Target_off then [||] else Array.make n_vars 0 in
  {
    value = Array.make n_vars 0;
    has = Bytes.make n_vars '\000';
    n_saves = 0;
    n_used = 0;
    vars;
    annotated = None;
    target;
    t_val = arr ();
    t_gen = arr ();
    t_cur = 0;
    t_size = 0;
    b_val = arr ();
    b_gen = arr ();
    b_cur = 0;
    b_size = 0;
    rephases = 0;
    next_rephase = !rephase_interval;
    n_target_used = 0;
    n_target_taken = 0;
    n_best_taken = 0;
    n_rephase_best = 0;
    n_rephase_original = 0;
    redescent;
    queue = [];
    queue_len = 0;
    restarted = false;
    n_replayed = 0;
    n_replay_true = 0;
    n_replay_false = 0;
  }

(* The annotation's variables, as store indices. Kept only under [Unannotated]. *)
let set_annotated t (vs : int list) =
  match t.vars with
  | All_vars | Activity_runs -> ()
  | Unannotated ->
      let m = Bytes.make (Array.length t.value) '\000' in
      List.iter (fun i -> if i >= 0 && i < Bytes.length m then Bytes.set m i '\001') vs;
      t.annotated <- Some m

(* Before [Store.backtrack store]: record every variable the current level fixed. *)
let save_level t store =
  let lvl = Store.level store in
  if lvl > 0 then
    let marks = Store.level_marks store in
    let from = List.nth marks (lvl - 1) in
    let upto = Store.trail_length store in
    for i = from to upto - 1 do
      let e = Store.trail_entry store i in
      let d = e.Store.now in
      if Domain.is_fixed d then
        let v = Var.to_int e.Store.var in
        if v >= 0 && v < Array.length t.value then (
          t.value.(v) <- Domain.lo d;
          Bytes.set t.has v '\001';
          t.n_saves <- t.n_saves + 1)
    done

(* The saved value of [v], if there is one and it is still in [v]'s live domain. Under
   [target] and [on] the target phase's value comes first, when it has one still in the
   domain. *)
let saved t store v =
  let i = Var.to_int v in
  if i < 0 || i >= Array.length t.value then None
  else if match t.annotated with Some m -> Bytes.get m i = '\001' | None -> false then
    None
  else
    let target =
      if t.t_cur > 0 && uses_target t && t.t_gen.(i) = t.t_cur then
        let s = t.t_val.(i) in
        if Domain.mem (Store.get store v) s then Some s else None
      else None
    in
    match target with
    | Some _ ->
        t.n_target_used <- t.n_target_used + 1;
        target
    | None ->
        if Bytes.get t.has i = '\000' then None
        else
          let s = t.value.(i) in
          if Domain.mem (Store.get store v) s then Some s else None

(* A conflict at level [level], before its backjump: take the target and the best from the
   trail below that level when it is longer than theirs. *)
let on_conflict t store ~level =
  if t.target <> Target_off && level >= 1 then
    let m = Store.trail_mark_at store (level - 1) in
    let need_t = uses_target t && m > t.t_size in
    let need_b = uses_rephase t && m > t.b_size in
    if need_t || need_b then (
      if need_t then (
        t.t_cur <- t.t_cur + 1;
        t.t_size <- m;
        t.n_target_taken <- t.n_target_taken + 1);
      if need_b then (
        t.b_cur <- t.b_cur + 1;
        t.b_size <- m;
        t.n_best_taken <- t.n_best_taken + 1);
      let n = Array.length t.value in
      for k = 0 to m - 1 do
        let e = Store.trail_entry store k in
        let d = e.Store.now in
        if Domain.is_fixed d then
          let v = Var.to_int e.Store.var in
          if v >= 0 && v < n then (
            if need_t then (
              t.t_val.(v) <- Domain.lo d;
              t.t_gen.(v) <- t.t_cur);
            if need_b then (
              t.b_val.(v) <- Domain.lo d;
              t.b_gen.(v) <- t.b_cur))
      done)

(* A restart, [conflicts] conflicts into the solve: forget the target, and rephase when
   it is due. *)
let on_restart t ~conflicts =
  if t.redescent then (
    t.queue <- [];
    t.queue_len <- 0;
    t.restarted <- true);
  if t.target <> Target_off then (
    if uses_target t then (
      t.t_cur <- t.t_cur + 1;
      t.t_size <- 0);
    if uses_rephase t && conflicts >= t.next_rephase then (
      t.rephases <- t.rephases + 1;
      t.next_rephase <- conflicts + (!rephase_interval * (t.rephases + 1));
      if t.rephases land 1 = 1 then (
        t.n_rephase_best <- t.n_rephase_best + 1;
        if t.b_cur > 0 then
          Array.iteri
            (fun i g ->
              if g = t.b_cur then (
                t.value.(i) <- t.b_val.(i);
                Bytes.set t.has i '\001'))
            t.b_gen)
      else (
        t.n_rephase_original <- t.n_rephase_original + 1;
        Bytes.fill t.has 0 (Bytes.length t.has) '\000')))

let activity_runs_only t = t.vars = Activity_runs

(* The truth of an order literal in the store: 1 true, -1 false, 0 open; and its
   variable. Any other literal answers 0 and no variable: decisions are order literals. *)
let lit_in store (l : Baguette_proof.Lit.t) =
  match l.Baguette_proof.Lit.v with
  | Baguette_proof.Lit.Ge (nm, k) -> (
      match Store.var_named store nm with
      | None -> (0, None)
      | Some x ->
          let d = Store.get store x in
          let s = if Domain.lo d >= k then 1 else if Domain.hi d < k then -1 else 0 in
          ((if l.Baguette_proof.Lit.positive then s else -s), Some x))
  | Baguette_proof.Lit.Eq _ | Baguette_proof.Lit.Bit _ -> (0, None)

(* A backjump of the CDCL loop undid the decisions [undone] (oldest first): they go to
   the front of the queue, unless the jump was a restart's. *)
let note_jump t (undone : Baguette_proof.Lit.t list) =
  if t.redescent then (
    if t.restarted then t.restarted <- false
    else
      let n = List.length undone in
      let rest =
        if t.queue_len + n <= replay_cap then t.queue
        else List.filteri (fun i _ -> i < replay_cap - n) t.queue
      in
      t.queue <- undone @ rest;
      t.queue_len <- n + List.length rest)

(* The next undone decision still open, with its variable; the true and false ones met
   on the way are dropped. *)
let next_replay t store =
  let rec go = function
    | [] ->
        t.queue <- [];
        t.queue_len <- 0;
        None
    | l :: rest -> (
        t.queue_len <- t.queue_len - 1;
        match lit_in store l with
        | 0, Some x ->
            t.queue <- rest;
            t.n_replayed <- t.n_replayed + 1;
            Some (x, l)
        | 1, _ ->
            t.n_replay_true <- t.n_replay_true + 1;
            go rest
        | _ ->
            t.n_replay_false <- t.n_replay_false + 1;
            go rest)
  in
  if t.redescent && t.queue <> [] then go t.queue else None

let redescent t = t.redescent
let replay_counters t = (t.n_replayed, t.n_replay_true, t.n_replay_false)
let note_used t = t.n_used <- t.n_used + 1
let n_saves t = t.n_saves
let n_used t = t.n_used
let target_mode t = t.target

(* The counters of --stats: target values used, targets taken, bests taken, rephases to
   the best phase, rephases to the original. *)
let target_counters t =
  ( t.n_target_used,
    t.n_target_taken,
    t.n_best_taken,
    t.n_rephase_best,
    t.n_rephase_original )

(* ---------------------------------------------------------------------------
   The descent diagnosis (BAGUETTE_DESCENT_DIAG=1, D-0339 section 1)
   ---------------------------------------------------------------------------

   What the search's descents look like, on the CDCL loop and on [dfs] alike, printed as
   two stderr lines (`descent:` and `descent-runs:`) at the end of a solve under
   BAGUETTE_DESCENT_DIAG=1 only, not under BAGUETTE_DIAG, which the campaign tools set on
   every run: counting the fixed variables costs a pass over the annotation's variables
   (every variable when there is none) at each decision. Nothing here is read by the
   search: with the switch unset every
   hook returns at its first test, and set it changes no decision, no byte of stdout and
   no proof line.

   - JUMPS: for every conflict of the loop, the levels its backjump skipped ([d - 1 -
     target], 0 for a backtrack of one level), as a histogram, restarts apart.
   - RUNS (the search between two restarts): decisions, conflicts, the deepest level, and
     the most variables of the annotation's (all variables when there is none) FIXED at a
     fixpoint before a decision, i.e. the longest conflict-free assignment of the run.
   - RE-DESCENT: after a jump from [d] to [target], each decision taken at a level [l] in
     [target + 1 .. d - 1] before the next conflict is compared with the decision the
     jump undid at [l]: the same literal, the same variable with another literal, or
     another variable, split by what the old literal is at that moment (true, false,
     open). And the level of the next conflict against [d]. *)
module Descent = struct
  module Lit = Baguette_proof.Lit

  let on =
    match Sys.getenv_opt "BAGUETTE_DESCENT_DIAG" with
    | Some ("1" | "on") -> true
    | _ -> false

  type run = { u_dec : int; u_conf : int; u_depth : int; u_fixed : int }

  type t = {
    cands : int array;
    jump_hist : int array; (* 0, 1, 2-3, 4-7, 8-15, 16-31, 32-63, 64-127, 128+ *)
    mutable jumps : int;
    mutable skip_sum : int;
    mutable restarts : int;
    mutable restart_flag : bool;
    mutable r_dec : int;
    mutable r_conf : int;
    mutable r_depth : int;
    mutable r_fixed : int;
    mutable runs : run list; (* newest first *)
    mutable best_fixed : int;
    mutable best_run : int;
    (* re-descent *)
    mutable old : Lit.t array; (* old.(l) the literal the last jump undid at level l *)
    mutable old_lo : int; (* levels compared: old_lo < l < old_hi *)
    mutable old_hi : int;
    mutable cmp : int;
    mutable same_lit : int;
    mutable same_var : int;
    mutable other_true : int;
    mutable other_false : int;
    mutable other_open : int;
    mutable pending_d : int; (* the conflict level of the last jump, -1 when none *)
    mutable pend : Lit.t list;
        (* the decisions the last jump undid, levels target+1 .. d-1 *)
    mutable at_next_true : int; (* ... read at the next conflict: true, false, open *)
    mutable at_next_false : int;
    mutable at_next_open : int;
    by_parity : int array; (* compared, same_lit, other_open: even runs then odd runs *)
    next_hist : int array;
        (* next conflict's level minus d: <-8, -8..-2, -1, 0, 1, 2..8, >8 *)
  }

  let state : t option ref = ref None

  let start ~(cands : int array) =
    if on then
      state :=
        Some
          {
            cands;
            jump_hist = Array.make 9 0;
            jumps = 0;
            skip_sum = 0;
            restarts = 0;
            restart_flag = false;
            r_dec = 0;
            r_conf = 0;
            r_depth = 0;
            r_fixed = 0;
            runs = [];
            best_fixed = 0;
            best_run = 0;
            old = [||];
            old_lo = 0;
            old_hi = 0;
            cmp = 0;
            same_lit = 0;
            same_var = 0;
            other_true = 0;
            other_false = 0;
            other_open = 0;
            pending_d = -1;
            pend = [];
            at_next_true = 0;
            at_next_false = 0;
            at_next_open = 0;
            by_parity = Array.make 6 0;
            next_hist = Array.make 7 0;
          }

  let bucket k =
    if k <= 0 then 0
    else if k = 1 then 1
    else
      let rec go b lim = if k < lim || b = 8 then b else go (b + 1) (2 * lim) in
      go 2 4

  (* The truth of an order literal in the store: 1 true, -1 false, 0 open. *)
  let status store (l : Lit.t) =
    match l.Lit.v with
    | Lit.Ge (nm, k) -> (
        match Store.var_named store nm with
        | None -> 0
        | Some x ->
            let d = Store.get store x in
            let t = if Domain.lo d >= k then 1 else if Domain.hi d < k then -1 else 0 in
            if l.Lit.positive then t else -t)
    | Lit.Eq _ | Lit.Bit _ -> 0

  let var_of (l : Lit.t) =
    match l.Lit.v with Lit.Ge (nm, _) -> nm | Lit.Eq _ | Lit.Bit _ -> ""

  (* A decision [lit] about to open level [level], the store at the fixpoint below it. *)
  let decision store ~level (lit : Lit.t) =
    match !state with
    | None -> ()
    | Some s ->
        s.r_dec <- s.r_dec + 1;
        if level > s.r_depth then s.r_depth <- level;
        let n =
          if Array.length s.cands = 0 then (
            let c = ref 0 in
            for v = 0 to Store.n_vars store - 1 do
              if Domain.is_fixed (Store.get store v) then incr c
            done;
            !c)
          else
            Array.fold_left
              (fun c v -> if Domain.is_fixed (Store.get store v) then c + 1 else c)
              0 s.cands
        in
        if n > s.r_fixed then s.r_fixed <- n;
        if n > s.best_fixed then (
          s.best_fixed <- n;
          s.best_run <- s.restarts);
        if level > s.old_lo && level < s.old_hi && level < Array.length s.old then (
          let o = s.old.(level) in
          let p = 3 * (s.restarts land 1) in
          s.cmp <- s.cmp + 1;
          s.by_parity.(p) <- s.by_parity.(p) + 1;
          if Lit.equal o lit then (
            s.same_lit <- s.same_lit + 1;
            s.by_parity.(p + 1) <- s.by_parity.(p + 1) + 1)
          else if String.equal (var_of o) (var_of lit) then s.same_var <- s.same_var + 1
          else
            match status store o with
            | 1 -> s.other_true <- s.other_true + 1
            | -1 -> s.other_false <- s.other_false + 1
            | _ ->
                s.other_open <- s.other_open + 1;
                s.by_parity.(p + 2) <- s.by_parity.(p + 2) + 1)

  (* A conflict at level [d], before its backjump. *)
  let conflict store ~d =
    match !state with
    | None -> ()
    | Some s ->
        s.r_conf <- s.r_conf + 1;
        List.iter
          (fun l ->
            match status store l with
            | 1 -> s.at_next_true <- s.at_next_true + 1
            | -1 -> s.at_next_false <- s.at_next_false + 1
            | _ -> s.at_next_open <- s.at_next_open + 1)
          s.pend;
        s.pend <- [];
        if s.pending_d >= 0 then (
          let k = d - s.pending_d in
          let b =
            if k < -8 then 0
            else if k < -1 then 1
            else if k = -1 then 2
            else if k = 0 then 3
            else if k = 1 then 4
            else if k <= 8 then 5
            else 6
          in
          s.next_hist.(b) <- s.next_hist.(b) + 1;
          s.pending_d <- -1)

  let end_run s =
    s.runs <-
      { u_dec = s.r_dec; u_conf = s.r_conf; u_depth = s.r_depth; u_fixed = s.r_fixed }
      :: s.runs;
    s.r_dec <- 0;
    s.r_conf <- 0;
    s.r_depth <- 0;
    s.r_fixed <- 0

  (* A restart is due at this conflict (the search's [restart_after_conflict]). *)
  let restart () =
    match !state with
    | None -> ()
    | Some s ->
        s.restarts <- s.restarts + 1;
        s.restart_flag <- true;
        end_run s

  (* The loop's backjump from [d] to [target], [decisions] the open levels' literals
     newest first, one per level above [entry]. *)
  let jump ~entry ~d ~target (decisions : Lit.t list) =
    match !state with
    | None -> ()
    | Some s ->
        (if s.restart_flag then s.restart_flag <- false
         else
           let k = Stdlib.max 0 (d - 1 - target) in
           s.jumps <- s.jumps + 1;
           s.skip_sum <- s.skip_sum + k;
           let b = bucket k in
           s.jump_hist.(b) <- s.jump_hist.(b) + 1);
        let a = Array.of_list (List.rev decisions) in
        (* a.(i) is level entry + 1 + i *)
        let old = Array.make (d + 1) (Lit.ge "" 0) in
        Array.iteri (fun i l -> if entry + 1 + i <= d then old.(entry + 1 + i) <- l) a;
        s.pend <- [];
        for l = target + 1 to d - 1 do
          if l >= 0 && l <= d then s.pend <- old.(l) :: s.pend
        done;
        s.old <- old;
        s.old_lo <- target;
        s.old_hi <- d;
        s.pending_d <- d

  let median l =
    match List.sort Int.compare l with [] -> 0 | xs -> List.nth xs (List.length xs / 2)

  let report ~loop =
    match !state with
    | None -> ()
    | Some s ->
        end_run s;
        let runs = List.rev s.runs in
        let depths = List.map (fun r -> r.u_depth) runs
        and fixed = List.map (fun r -> r.u_fixed) runs in
        let pct a b = if b = 0 then 0. else 100. *. float a /. float b in
        let ncand = Array.length s.cands in
        Printf.eprintf
          "descent: search=%s jumps=%d mean_skip=%.1f skip_hist=%s restarts=%d runs=%d \
           run_depth_med=%d run_depth_max=%d run_fixed_med=%d run_fixed_max=%d cands=%d \
           best_fixed=%d best_run=%d redescent_cmp=%d same_lit=%.1f%% same_var=%.1f%% \
           other_old_true=%.1f%% other_old_false=%.1f%% other_old_open=%.1f%% \
           next_conflict_minus_d=%s undone_at_next_true=%.1f%% false=%.1f%% open=%.1f%% \
           even_runs_cmp=%d same=%.1f%% other_open=%.1f%% odd_runs_cmp=%d same=%.1f%% \
           other_open=%.1f%%\n\
           %!"
          (if loop then "cdcl" else "dfs")
          s.jumps
          (if s.jumps = 0 then 0. else float s.skip_sum /. float s.jumps)
          (String.concat ","
             (List.mapi
                (fun i c ->
                  Printf.sprintf "%s:%d"
                    [|
                      "0"; "1"; "2-3"; "4-7"; "8-15"; "16-31"; "32-63"; "64-127"; "128+";
                    |].(i)
                    c)
                (Array.to_list s.jump_hist)))
          s.restarts (List.length runs) (median depths)
          (List.fold_left Stdlib.max 0 depths)
          (median fixed)
          (List.fold_left Stdlib.max 0 fixed)
          ncand s.best_fixed s.best_run s.cmp (pct s.same_lit s.cmp)
          (pct s.same_var s.cmp) (pct s.other_true s.cmp) (pct s.other_false s.cmp)
          (pct s.other_open s.cmp)
          (String.concat ","
             (List.mapi
                (fun i c ->
                  Printf.sprintf "%s:%d"
                    [| "<-8"; "-8..-2"; "-1"; "0"; "+1"; "2..8"; ">8" |].(i)
                    c)
                (Array.to_list s.next_hist)))
          (let t = s.at_next_true + s.at_next_false + s.at_next_open in
           pct s.at_next_true t)
          (let t = s.at_next_true + s.at_next_false + s.at_next_open in
           pct s.at_next_false t)
          (let t = s.at_next_true + s.at_next_false + s.at_next_open in
           pct s.at_next_open t)
          s.by_parity.(0)
          (pct s.by_parity.(1) s.by_parity.(0))
          (pct s.by_parity.(2) s.by_parity.(0))
          s.by_parity.(3)
          (pct s.by_parity.(4) s.by_parity.(3))
          (pct s.by_parity.(5) s.by_parity.(3));
        Printf.eprintf "descent-runs: %s\n%!"
          (String.concat " "
             (List.mapi
                (fun i r ->
                  Printf.sprintf "%d:%d/%d/%d/%d" i r.u_dec r.u_conf r.u_depth r.u_fixed)
                runs))
end
