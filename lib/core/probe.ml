(* probe.ml: PROBING at the root -- failed literals, asserted negated at level 0
   (M19-config-T8, docs/DECISIONS.md D-0250; the SAT technique of Freeman's POSIT and of
   Lynce and Marques-Silva, the root "probing" of Chuffed and of CP-SAT).

   Consistency level: none -- this is not a propagator, it is a pass of the search before
   the first decision. Governing records: D-0250 (the rule, the measurement, the default),
   D-0018 (why a failed one-decision node's nogood is RUP), D-0077 (the level-0 clause a
   pruning rests on, and who retires it), docs/SPEC.md 3.4 (the search).

   Opt-in: BAGUETTE_PROBE=off|root|degree|yield, read once ([mode]); [off], the default,
   never calls [root] and leaves the search byte-identical to a build without this module.
   [yield] is [root] with the YIELD STOP (D-0300, below).

   ---------------------------------------------------------------------------
   The rule
   ---------------------------------------------------------------------------

   After the root fixpoint and before the first decision, for each CANDIDATE literal [l]:

     open level 1, push [l] as a decision, propagate;
     fixpoint  -> undo the level, retire its lines: nothing is kept;
     conflict  -> [l] FAILED: write the level's trace and the conflict's line (the lines
                  any failed node writes), then, at level 0, the unit clause [~l]; undo
                  the level and retire its lines; push [~l] at level 0 with that clause as
                  its justification, and propagate at the root again. A conflict there is
                  the root conflict, closed by the search's own [close_root_conflict].

   The candidates are, in store order, every unfixed variable whose domain spans at most
   [width_cap] values, and for each its two BOUND literals: [x <= lo] (x = lo) and
   [x >= hi] (x = hi). For a Boolean those are its two polarities. A bound that fails
   moves, so the next pass probes the new bound (bounds shaving). Passes repeat while the
   last one failed a literal, until the BUDGET runs out: a number of propagator runs
   ([Engine.runs], counted over the whole probing including the root propagations it
   triggers), which is deterministic, or a CPU cap, which is not and is there for the
   propagators whose one run is expensive (see [default_budget]). The search's stop (the
   time limit) is polled between two probes and inside each propagation, as at a node.

   ---------------------------------------------------------------------------
   Why it is sound, and why the proof needs no new rule
   ---------------------------------------------------------------------------

   A probe is EXACTLY a one-decision search node: [Search.branch_split]'s first child at
   the root, with the same push ([Explanation.decision], [Reason.none]) and the same
   propagation. When it fails, D-0018's argument gives its nogood [~l] as `rup`: negate
   it, that asserts [l], and the trace lines just written (each "facts -> claim", decision
   free) unit propagate the level's prunings in order up to the conflict's line, which is
   falsified. The only difference from the node is WHERE the clause is filed: at level 0
   rather than at level 1, because no decision of level 0 is in it, so it is globally
   valid; [Justify.with_level 0] files it there and the wipe of level 1 does not take it.

   The negation [~l] is then a level-0 PRUNING whose explanation is that clause and whose
   reason has no facts -- the shape of D-0077's assignment clause at p = 0
   ([Search.branch_assign], [Reason.none] because no decision is active). [Trace] writes
   its line [~l] (or, past a hole, the settled bound with the holes' facts: I-X9, a line
   justifies the bound as recorded on the trail) as it writes any level-0 line,
   permanently, and the clause stays live until the end of the search: the search records
   its id with the assignment clauses ([stats.assign_clauses_rev]) and
   [retire_assign_clauses] deletes it with them (I-X2: every id is deleted exactly once).

   No [Explanation.t] constructor and no proof rule is added. What is added is ORDER: the
   lines of a failed probe are the lines of the node it is, written before the search
   starts.

   Two traps of CLAUDE.md's proof discipline, and how this stands against them. A `rup`
   over a contradictory database accepts anything (D-0053, D-0066): a probe's unit clause
   is written on a database the root fixpoint left consistent, and test_search_strategy.ml
   flips the derived literal of a probe on SATISFIABLE models and asserts the checker's
   RUP wording, which is the load-bearing check, not the answer.

   ---------------------------------------------------------------------------
   Consistency with docs/SPEC.md 3.4
   ---------------------------------------------------------------------------

   The tree is still the annotation's (or the default's), depth first, explored once. A
   failed literal changes the ROOT DOMAINS the search starts from, by a pruning every
   solution satisfies, exactly as a stronger root propagator would; it takes no decision
   the search reports and changes no variable or value choice rule. So it is a
   propagation, not a strategy substitution, and 3.4's "anything else MUST be refused"
   does not bear on it. It does change which node the first-fail rule meets first (a
   domain is smaller), the same way any propagator does. A sentence is proposed for 3.4
   in D-0250 section 5; it is not written into SPEC.md.

   ---------------------------------------------------------------------------
   What it does not do (D-0250 section 7)
   ---------------------------------------------------------------------------

   ---------------------------------------------------------------------------
   The yield stop (BAGUETTE_PROBE=yield, D-0300)
   ---------------------------------------------------------------------------

   D-0286 measured the pass at about 2 s whatever the instance, 1.7 times the instructions
   of the instances solved in under 20 s, while its failures come early: a pass that has
   gone [K] probes in a row without a failed literal is unlikely to find many more, and
   what it would find costs the probes in between. Under [yield] the pass ENDS when [K]
   probes in a row survived ([yield_k], BAGUETTE_PROBE_YIELD overrides it; the count runs
   across passes and restarts at 0 at every failure; a probe the budget abandoned counts
   for nothing, the pass ends there anyway). The stop is a count, so it is deterministic,
   and it is between two probes, where the budget is asked: the root is the fixpoint it was
   after the last probe, as when the budget ends the pass. Soundness is unchanged (fewer
   probes, each the node it was). [K]'s default is chosen from D-0300's census of where the
   failures of [root] fall in its pass (section 4 of the record). [root] and [degree] never
   read it.

   No necessary assignments (a literal implied by both polarities of a Boolean): its
   proof needs the two implications as clauses, so the SURVIVING level's trace written as
   well, which is not the failed-node shape and costs a trace walk per survivor. No
   learning from a probe's conflict: the 1UIP clause would be stronger than [~l] at times,
   but it would put a learned constraint on the engine for each failure. No equality
   merging, no LP. *)

module Lit = Baguette_proof.Lit
module Writer = Baguette_proof.Writer

type mode = Off | Root

(* WHICH pass [Root] runs (D-0286). [Store_order] is D-0250's: candidates in store order,
   the CPU cap a constant. [Degree] is BAGUETTE_PROBE=degree: the candidates of each pass
   ordered by DEGREE, most first, and the CPU cap 1 % of --time-limit when one is given
   (see [cpu_cap]). The degree of a variable is the number of propagator instances whose
   scope holds it ([Engine.degree], the static wake lists, learned constraints excluded:
   there are none before the first decision). Why that measure: a probe fails when its
   push reaches a conflict through the constraints it wakes, so a variable read by more
   constraints both fails more often and, when it survives, costs a propagation that the
   search would have paid at its first decision on it anyway; it is the failed-literal
   rule of SAT probing (probe the literals with the most implications first) read on a CP
   model, where the implications are the propagators. It is fixed at the root, so the order
   is a stable sort of store order by an integer: deterministic. *)
type variant = Store_order | Degree | Yield

let mode_of_env_full () =
  match Sys.getenv_opt "BAGUETTE_PROBE" with
  | None | Some ("" | "off") -> (Off, Store_order)
  | Some "root" -> (Root, Store_order)
  | Some "degree" -> (Root, Degree)
  | Some "yield" -> (Root, Yield)
  | Some v ->
      (* The discipline of BAGUETTE_CDCL: a misspelt switch FAILS rather than silently
         running the default. *)
      prerr_endline
        (Printf.sprintf
           "baguette: BAGUETTE_PROBE=%S is not a setting. Use off, root, degree or yield."
           v);
      exit 2

let mode_of_env () = fst (mode_of_env_full ())
let current : (mode * variant) option ref = ref None

(* Read once, then remembered; [set_mode] and [set_variant] are the tests' door. *)
let setting () =
  match !current with
  | Some m -> m
  | None ->
      let m = mode_of_env_full () in
      current := Some m;
      m

let mode () = fst (setting ())
let variant () = snd (setting ())
let set_mode m = current := Some (m, variant ())
let set_variant v = current := Some (mode (), v)

(* The --time-limit, in seconds, that [Degree]'s CPU cap is a share of; bin/main.ml sets
   it, [None] (no limit, the tests) keeps the constant. *)
let time_limit : float option ref = ref None

(* The budget, in propagator runs ([Engine.runs]), the CPU cap and the width cap. Defaults
   chosen on the census of D-0250 section 3: run to completion, the pass costs a median of
   3.8 M runs and 0.7 s, but a run is not a unit of time (2011_pentominoes_04 spends 0.19
   s per probe at 23 runs each, black-hole 14 half a second), so the runs budget, which is
   deterministic, is backed by a CPU cap, which is not. The cap fires only where a pass is
   heavy, and there it makes the probe set depend on the machine's speed; under the
   default [off] nothing is read. BAGUETTE_PROBE_BUDGET (runs), BAGUETTE_PROBE_CPU
   (seconds, 0 for none) and BAGUETTE_PROBE_WIDTH override them for measurement; a
   malformed value FAILS. *)
let default_budget = 5_000_000
let default_cpu_cap = 10
let default_width_cap = 64

let int_env name default =
  match Sys.getenv_opt name with
  | None | Some "" -> default
  | Some v -> (
      match int_of_string_opt v with
      | Some n when n >= 0 -> n
      | _ ->
          prerr_endline
            (Printf.sprintf "baguette: %s=%S is not a setting. Use an integer >= 0." name
               v);
          exit 2)

let budget_override : int option ref = ref None
let set_budget b = budget_override := Some b

let budget () =
  match !budget_override with
  | Some b -> b
  | None -> int_env "BAGUETTE_PROBE_BUDGET" default_budget

let width_cap () = int_env "BAGUETTE_PROBE_WIDTH" default_width_cap

(* [yield]'s K (the header's "The yield stop"): the pass ends after this many probes in a
   row without a failed literal. BAGUETTE_PROBE_YIELD overrides it; 0 is no stop. 300 is
   the knee of D-0300's census of [root] on D-0286's 81 instances: the median instance
   keeps 96 % of its failed literals for 47 % of its probes (200: 83 % for 31 %; 500: all
   for 56 %), and an instance with no failure stops after 300 probes. *)
let default_yield = 300
let yield_override : int option ref = ref None
let set_yield k = yield_override := Some k

let yield_k () =
  match variant () with
  | Store_order | Degree -> 0
  | Yield -> (
      match !yield_override with
      | Some k -> k
      | None -> int_env "BAGUETTE_PROBE_YIELD" default_yield)

(* The CPU cap in seconds: BAGUETTE_PROBE_CPU when set; else, under [Degree] with a time
   limit, 1 % of it (3 s at 300 s: D-0283 measured a median pass of 1.9 s, the cap binding
   at 10 s on the heavy ones, and the pass costing most of the run on the instances solved
   in under 20 s); else D-0250's constant. *)
let cpu_cap () =
  match Sys.getenv_opt "BAGUETTE_PROBE_CPU" with
  | Some v when v <> "" -> float_of_int (int_env "BAGUETTE_PROBE_CPU" default_cpu_cap)
  | _ -> (
      match (variant (), !time_limit) with
      | Degree, Some l -> 0.01 *. l
      | _ -> float_of_int default_cpu_cap)

(* What the search lends this pass: the steps a failed node writes, which are Search's and
   must stay one rule for both (D-0250 section 2). *)
type hooks = {
  state_conflict : Store.conflict -> unit;
      (** the conflict's own line, [Search.state_conflict] *)
  bridges : Lit.t list -> unit;
      (** [Search.bridges] over the open decisions (a bound probe never settles, so it
          writes nothing; called so the shape is the node's) *)
  close_root : Store.conflict -> Writer.cid;
      (** [Search.close_root_conflict]: the empty clause *)
  root_clause : Writer.cid -> unit;
      (** a level-0 clause the search retires at its end (D-0077's list) *)
}

type result = Fixpoint | Refuted of Writer.cid

(* The search's stop fired during the pass. [Search] turns it into its own [Limit_hit];
   the proof is ended where it stands, which a probe level open on the page allows as
   any open level does (I-X2's interrupted exemption). *)
exception Stopped

type census = {
  mutable candidates : int;  (** variables in scope at the first pass *)
  mutable probed : int;  (** literals pushed *)
  mutable failed : int;  (** literals that failed, i.e. units asserted at level 0 *)
  mutable passes : int;
  mutable runs : int;  (** propagator runs spent, the budget's currency *)
  mutable cpu : float;  (** seconds of CPU, for the census only, never for a choice *)
  mutable budget_hit : bool;
  mutable refuted : bool;
  mutable stopped : bool;  (** the search's stop fired during the pass *)
  mutable abandoned : int;
      (** probes the budget cut INSIDE their propagation or their trace (D-0286): 0 or 1 *)
  mutable abandoned_in : string;  (** "propagation" or "trace", "" when none *)
  mutable cap : float;  (** the CPU cap in force, seconds *)
  mutable yield_hit : bool;  (** [yield] ended the pass (D-0300) *)
  mutable fails_at : int list;
      (** the [probed] count at each failure, newest first: where the failures fall in
          the pass, D-0300's census *)
  mutable units : Writer.cid list;
      (** the level-0 unit clauses written, newest first: the tests flip them *)
}

let last : census option ref = ref None

let stats_enabled () =
  match Sys.getenv_opt "BAGUETTE_PROBE_STATS" with
  | Some ("1" | "on") -> true
  | _ -> false

let report c =
  if stats_enabled () then
    Printf.eprintf
      "probe: candidates=%d probed=%d failed=%d passes=%d runs=%d cpu=%.3f budget_hit=%b \
       refuted=%b stopped=%b abandoned=%d%s cap=%.2f order=%s yield=%d yield_hit=%b\n\
       probe_fails: %s\n\
       %!"
      c.candidates c.probed c.failed c.passes c.runs c.cpu c.budget_hit c.refuted
      c.stopped c.abandoned
      (if c.abandoned_in = "" then "" else "@" ^ c.abandoned_in)
      c.cap
      (match variant () with Store_order | Yield -> "store" | Degree -> "degree")
      (yield_k ()) c.yield_hit
      (String.concat "," (List.rev_map string_of_int c.fails_at))

let propagate ~stop ~poll_runs engine store =
  match
    if poll_runs > 0 then Engine.propagate ~stop ~poll_runs engine store
    else Engine.propagate engine store
  with
  | r -> r
  | exception Engine.Stopped -> raise Stopped

(* One side of one variable. [`Lo] probes [x <= lo], [`Hi] probes [x >= hi]. Answers
   [`Survived], [`Failed] (the negation is now on the root), [`Refuted cid], or [`Over]:
   the pass's budget ran out INSIDE this probe (D-0286).

   THE BUDGET INSIDE A PROBE (D-0286, the defect D-0283 found: with proof, MZNC connect
   0018 spent 299 of 300 s in one failed probe's trace, its long reasons materialised
   lazily, because both caps were read only between two probes). [pstop] is the search's
   stop OR the pass's budget, and it is asked where the search's stop is asked at a node:
   by the engine every [prun] runs, and by the trace at every entry. When it is the budget
   that says yes ([over]), the probe is ABANDONED as a node is when the search backtracks
   from it: the engine left its queue empty and recorded no fixpoint (as after a
   conflict), the trace restored the writer's level, and [leave] pops level 1 and wipes
   the lines written there, every one of them a complete, decision-free line (D-0018).
   No nogood was written, nothing was asserted, so the root is the fixpoint it was before
   the probe and the search starts from it. A [Deadline.Stop] (the time limit asked
   inside one propagator's loop, D-0278) is the SEARCH's stop and is not caught here. The
   propagation at level 0 after a failure asks the search's stop only: the root must
   reach its fixpoint before the search. *)
let probe_one ~engine ~store ~(ctx : Justify.ctx) ~trace ~stop ~pstop ~over ~prun
    ~poll_runs ~hooks census v side =
  let d = Store.get store v in
  let lo = Domain.lo d and hi = Domain.hi d in
  let name = Store.name store v in
  (* The decision literal, and the atom [Search.branch_split] would mint for the same
     split: [x_ge_(lo+1)] for the low side, [x_ge_hi] for the high one. *)
  let lit, atom =
    match side with
    | `Lo -> (Lit.le name lo, Lit.ge name (lo + 1))
    | `Hi -> (Lit.ge name hi, Lit.ge name hi)
  in
  if not (Writer.is_null ctx.Justify.writer) then Justify.ensure_lit ctx atom;
  let w = ctx.Justify.writer in
  census.probed <- census.probed + 1;
  Store.new_level store;
  Writer.set_level w 1;
  let decided = Reason.because ~concludes:None Reason.none (Explanation.decision lit) in
  (match
     match side with
     | `Lo -> Store.set_hi store v lo decided
     | `Hi -> Store.set_lo store v hi decided
   with
  | Store.Changed -> ()
  | Store.Unchanged | Store.Conflict _ ->
      invalid_arg "Probe: a bound probe on an unfixed domain did not narrow it");
  if Debug.enabled then
    Debug.check "D-0018: a probe's decision is the first trail entry of level 1"
      (fun () ->
        Store.level store = 1 && Store.is_level_start store (Store.trail_length store - 1));
  let leave () =
    Store.backtrack store;
    Writer.set_level w 0;
    Justify.wipe_level ctx 1
  in
  let abandon at =
    leave ();
    census.abandoned <- census.abandoned + 1;
    census.abandoned_in <- at;
    `Over
  in
  match propagate ~stop:pstop ~poll_runs:prun engine store with
  | exception Stopped when !over -> abandon "propagation"
  | Engine.Fixpoint ->
      leave ();
      `Survived
  | Engine.Conflict c -> (
      (* The failed node's lines, in D-0018's order: its trace, its conflict line, its
         bridges; then its nogood, filed at level 0. *)
      match Trace.emit ~stop:pstop ctx trace store with
      | exception Trace.Stopped when !over -> abandon "trace"
      | exception Trace.Stopped -> raise Stopped
      | () -> (
          hooks.state_conflict c;
          hooks.bridges [ lit ];
          let neg = Lit.negate lit in
          let unit = Explanation.clause [ neg ] in
          let cid = Justify.with_level ctx 0 (fun () -> Justify.emit ctx unit) in
          hooks.root_clause cid;
          census.units <- cid :: census.units;
          leave ();
          census.failed <- census.failed + 1;
          census.fails_at <- census.probed :: census.fails_at;
          let because = Reason.because ~concludes:None Reason.none unit in
          (match
             match side with
             | `Lo -> Store.set_lo store v (lo + 1) because
             | `Hi -> Store.set_hi store v (hi - 1) because
           with
          | Store.Changed -> ()
          | Store.Unchanged | Store.Conflict _ ->
              invalid_arg "Probe: the negation of a failed bound probe did not narrow");
          match propagate ~stop ~poll_runs engine store with
          | Engine.Fixpoint -> `Failed
          | Engine.Conflict c -> `Refuted (hooks.close_root c)))

(* The pass. Called by [Search.search_core] at level 0, before the first decision, under
   [mode () = Root] only. *)
let rec root ~engine ~store ~(ctx : Justify.ctx) ~trace ~stop ~poll_runs ~hooks : result =
  let t0 = Sys.time () in
  let runs0 = !Engine.runs in
  let census =
    {
      candidates = 0;
      probed = 0;
      failed = 0;
      passes = 0;
      runs = 0;
      cpu = 0.;
      budget_hit = false;
      refuted = false;
      stopped = false;
      abandoned = 0;
      abandoned_in = "";
      cap = cpu_cap ();
      yield_hit = false;
      fails_at = [];
      units = [];
    }
  in
  last := Some census;
  let finish r =
    census.runs <- !Engine.runs - runs0;
    census.cpu <- Sys.time () -. t0;
    (match r with Refuted _ -> census.refuted <- true | Fixpoint -> ());
    report census;
    r
  in
  if Store.level store <> 0 then invalid_arg "Probe.root: called above level 0";
  (* A stop during the pass still reports what it spent, then leaves as the search's. *)
  try pass ~engine ~store ~ctx ~trace ~stop ~poll_runs ~hooks census runs0 ~finish with
  | Stopped ->
      census.stopped <- true;
      ignore (finish Fixpoint : result);
      raise Stopped
  | Baguette_proof.Deadline.Stop as e ->
      (* The time limit, asked inside one propagator's loop (D-0278): the search's stop,
         which [Search.search_core] lands; the census is reported first, as for [Stopped]. *)
      census.stopped <- true;
      ignore (finish Fixpoint : result);
      raise e

and pass ~engine ~store ~ctx ~trace ~stop ~poll_runs ~hooks census runs0 ~finish =
  let budget = budget () and cap = width_cap () in
  match propagate ~stop ~poll_runs engine store with
  | Engine.Conflict c -> finish (Refuted (hooks.close_root c))
  | Engine.Fixpoint -> (
      let in_scope v =
        let d = Store.get store v in
        (not (Domain.is_fixed d)) && Domain.hi d - Domain.lo d < cap
      in
      let n = Store.n_vars store in
      for i = 0 to n - 1 do
        if in_scope (Var.of_int i) then census.candidates <- census.candidates + 1
      done;
      let exception Done of result in
      let cpu = census.cap and t0 = Sys.time () in
      let spent () =
        !Engine.runs - runs0 >= budget || (cpu > 0. && Sys.time () -. t0 >= cpu)
      in
      (* The budget asked inside a probe (see [probe_one]): the search's stop first, so a
         time limit is still the search's; [poll_runs = 0] (M6-T9's contract, node entry
         only) keeps the search's stop out of a propagation, not the pass's budget. *)
      let over = ref false in
      let budget_stop () =
        spent ()
        &&
        (over := true;
         true)
      in
      let pstop =
        if poll_runs > 0 then fun () -> stop () || budget_stop () else budget_stop
      in
      let prun = if poll_runs > 0 then poll_runs else Engine.default_poll_runs in
      (* Store order, or by degree most first (a stable sort, so ties keep store order). *)
      let order = Array.init n Fun.id in
      (match variant () with
      | Store_order | Yield -> ()
      | Degree ->
          let deg = Array.init n (fun i -> Engine.degree engine (Var.of_int i)) in
          Array.stable_sort (fun a b -> compare deg.(b) deg.(a)) order);
      let yield_k = yield_k () and dry = ref 0 in
      try
        let again = ref true in
        while !again do
          again := false;
          census.passes <- census.passes + 1;
          Array.iter
            (fun i ->
              let v = Var.of_int i in
              List.iter
                (fun side ->
                  if in_scope v then (
                    if spent () then (
                      census.budget_hit <- true;
                      raise (Done Fixpoint));
                    if stop () then raise Stopped;
                    if yield_k > 0 && !dry >= yield_k then (
                      census.yield_hit <- true;
                      raise (Done Fixpoint));
                    match
                      probe_one ~engine ~store ~ctx ~trace ~stop ~pstop ~over ~prun
                        ~poll_runs ~hooks census v side
                    with
                    | `Survived -> incr dry
                    | `Failed ->
                        dry := 0;
                        again := true
                    | `Over ->
                        census.budget_hit <- true;
                        raise (Done Fixpoint)
                    | `Refuted cid -> raise (Done (Refuted cid))))
                [ `Lo; `Hi ])
            order
        done;
        finish Fixpoint
      with Done r -> finish r)
