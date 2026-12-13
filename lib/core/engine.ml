(* engine.ml: the propagation fixpoint. [propagate] runs the propagator instances until
   none of them has anything left to prune (a JOINT FIXPOINT) or one of them fails, and
   then returns [Fixpoint] or the failing [Store.conflict]. docs/ARCHITECTURE.md section 5
   is the overview; this header says what the module owns and names the section comment
   below that explains each mechanism. The engine and its FIFO were Part 1 of M1-T10.

   THE LOOP. One SEED SLOT per instance, walked in id order, then a FIFO of instance ids.
   After each run the engine reads the trail entries that run pushed and queues the
   instances watching the variables they changed. Waking by watched variable, rather than
   running every instance again, is what makes I-P2 cheap to hold (at a [Fixpoint]
   return, running any propagator again changes nothing). [Store] does not track "who
   changed since I last looked", so the engine keeps its own trail position and reads the
   entries above it: O(new entries) per run, not O(variables), because the trail is
   exactly the log of domain changes (docs/ARCHITECTURE.md section 3). Since M6-T18 the
   seed runs only the DIRTY slots, those whose instance may have something new to say;
   "THE INCREMENTAL SEED", above [propagate], says why skipping the others is exact.

   THE PROOF IS NOT WRITTEN HERE (docs/ARCHITECTURE.md, "Deferred explanations"). A
   [Conflict] carries the [Explanation.t] the failing propagator built, unrendered, and
   search.ml decides whether and how a reason is turned into proof rules.

   WHAT DROPS A WAKE. A trail entry on [x] reaches the instances indexed under [x], and
   three filters can drop the wake, in this order ([wants]):
     - the SELF-WAKE VETO (M2-T6): an instance whose idempotence claim is honoured is not
       re-woken by its own prunings. "THE SELF-WAKE VETO", above [has_alias], gives the
       aliased-scope rule ([honours_claim]) that decides whether a claim is honoured;
     - the TRIGGER MASK (M2-T5): an instance that reads only bounds is not woken by an
       interior hole, which cannot change what it computes ("triggers", and the soundness
       argument above [trigger_of_consistency]);
     - the ADVISOR ([Propagator.inst_advise], M6-T20, D-0104): the instance itself may
       decline a change after which a run would change nothing (invariant I-P7). A learned
       clause's advisor answers from its two watched literals in O(1).
   An instance packed with [inst_watched] (a learned clause) is moreover indexed by its
   two watched literals and not by its whole scope, and by the bound move that can falsify
   each; under BAGUETTE_REST_SATISFIED=on (off by default) a satisfied one RESTS on its
   true literal and leaves the index until a backtrack. Those are "the wake index of
   watched literals", "the wake index by direction" and "RESTING", below. An instance
   packed with a watch set and its KEYS (BAGUETTE_PB_WAKE=keyed, off by default) has its
   advisor's answers read off the keys in the walk's loop, "THE KEYED WATCH SET" (D-0342).

   WHY EACH FILTER HAS A DEBUG CHECK. A filter that drops a wake it should have delivered
   crashes nothing and fails no proof: everything that WAS derived was derived correctly,
   so the checker accepts. The solver just prunes less, and at worst reports an
   assignment that violates a constraint nobody woke to check. The only direct evidence
   is a propagator with something left to say where the engine believed it had none, so
   under BAGUETTE_DEBUG every filter is backed by a re-run that looks for exactly that:
   [check_fixpoint] re-runs every instance at each [Fixpoint] return (I-P2, the check to
   switch on first when a starved wake is suspected), [check_claim] re-runs a claimant
   the veto skipped, [check_declined] an instance whose advisor or direction slot
   declined, [check_skip] a seed slot passed as clean, and [check_watched] confirms a
   self-watching instance's advisor declines every variable it does not watch.

   ATTRIBUTION (M2-T7). The engine is the only place that knows WHICH propagator is
   running, so it is the only place that can record it. [Store] holds the trail and
   stamps each entry, but cannot see a [Propagator.instance] (the dependency runs the
   other way), so the engine brackets every run with [Store.run_as] (the closure-free form
   of [Store.with_running]) and then reads the stamp back in [check_attribution], on by
   default. [Store.entry]'s [prop] field says why the id is stamped from here rather than
   passed in by the propagator.

   THE STOP POLL. [propagate] takes the caller's [?stop] predicate (the search passes
   [config.stop], the clock `--time-limit` reads) and asks it after every [?poll_runs]-th
   COMPLETED run of this engine, never during one, so no propagator is left half-way
   through a domain update. When it says yes, the loop leaves without running anything
   else, does the same low-water reset a [Conflict] return does, records NO fixpoint (the
   store is not at one), and raises [Stopped]. Nothing here touches the proof, so the
   writer then holds exactly what it held when the call began: the node's prunings are
   trail entries with unrendered explanations, nothing more. [Search.dfs] turns [Stopped]
   into its own node-entry stop, and the run ends through the clean `--time-limit` stop of
   M6-T9. Without [?stop] the loop is exactly what it was: the countdown is one decrement
   per run. The poll is M6-T21's; D-0136 found the `--time-limit` overshoot and records
   why the stop point is consistent and that it costs nothing measurable.

   THE WAKE WALK'S COST. Two rewrites made the walk cheaper with every answer unchanged.
   The walk and the seed read a trail entry's change as its KIND only ([wakes_on_kind]:
   did it move a bound), which is all a trigger mask asks; [Domain.classify], which also
   lists the holes and walks the domain to find them, is left to the proof side ([Trace])
   that needs the list (M16-file-review-T1, D-0186). And the walk and the attribution
   check use no closure and no list per id, by four rules, each giving the same answer as
   before by the argument beside it (M20-pernode-T4, D-0243):
   (a) [wake_static] is a flat int array per variable, appended to oldest first and walked
   from its last cell down, which is the order of the newest-first list it replaced;
   [purge] filters it in place, keeping that order. The merge with the self-watching ids
   is two loops and [wants] a top-level function, so the walk applies no closure per id.
   (b) [advises] answers the default advisor [Propagator.advise_always] without calling
   it: it is [fun _ _ -> true], so no answer and no counter moves. (c) The trigger mask
   reads one byte per id ([trig_bits], read by [wakes_id]), written wherever [triggers]
   is. (d) [check_attribution] remembers, per variable, an id it has found in that
   variable's scope ([attr_ok]). A hit is a pair the binary search accepted against a
   scope that has not changed since, because a live id's scope never changes and [purge],
   which empties the scopes of removed ids, resets the memo of each of their variables; so
   the check refuses exactly what it refused. The wake order, the woken set and every
   counter are unchanged, and with them the search and the artefacts.

   And a run and an ask read no instance record, and a wake allocates nothing, by three
   more rules (M20-pernode-T4, D-0375), each giving the same answer by the argument at its
   definition: (e) the run closure and the advisor are read from dense per-slot arrays
   kept physically equal to the record's fields ([run_fn], [adv_fn], written only by
   [set_slot]; BAGUETTE_DEBUG checks them, [check_dense]), and the instance's id is its slot
   while [ids_dense] holds; (f) [propagate]'s queues are a ring of ids ([Ring]), popped in
   push order as [Stdlib.Queue] was; (g) the woken ids of one entry are sorted by insertion
   when there are 16 or fewer ([sort_desc_uniq]), into the same order the heap sort gives.

   THE COST-CLASS QUEUE, behind BAGUETTE_PRIORITY=classes and OFF by default ([off], the
   FIFO above, is the default and is untouched byte for byte). D-0246 added it as an
   option and kept the FIFO as the default, because on the tuning set it lost share
   without proof and, with proof, gained share but lost two verified complete answers
   (M19-config-T9). Every instance is filed at [create]/[add] in one of
   [Propagator.n_cost_classes] classes by [Propagator.cost_class], the one rule (its
   header: two variables or fewer is Cheap, else the family's class). Under [classes] the
   queue is one FIFO per class and the loop always runs the head of the cheapest non-empty
   one; the seed's dirty slots enter their class queues in id order before anything runs.
   Why that is sound, and what it does change:
     - every run is the same function of the store it reads, and every pruning carries
       its own justification against the facts on the trail when it is made: every change
       carries its explanation (I-P4), a pass reads one snapshot of the store (I-P6), and
       a deferred explanation reads that snapshot, never live domains (I-X6). No reason,
       derivation or trace line refers to the run that preceded it, so a pruning made in
       another order is justified by the same argument;
     - the loop still stops only when every queue is empty, and a wake is still delivered
       to every instance watching a changed variable (mask, veto and advisor unchanged),
       so I-P2 holds at the return, checked by [check_fixpoint] under BAGUETTE_DEBUG;
     - the fixpoint is the same SET OF DOMAINS whatever the order only when every
       propagator is monotone (a smaller input never yields a larger output): then both
       orders reach the greatest common fixpoint. That is not audited for every family
       here, so a different fixpoint is possible, and each reachable one is sound;
     - the ORDER of the prunings changes, hence the trail, the reasons each later
       pruning cites, the conflict reached first, the learned clauses, the search tree
       and the proof bytes. Nothing reads the FIFO order as such: the seed marks (the
       dirty flags and heap of D-0138) only mark, [check_declined] asks queue
       MEMBERSHIP, the attribution stamp (I-T4: every trail entry names the instance that
       made it) is per run, and alldiff's skip of a matching pass that cannot prune
       (D-0215) is decided inside a run.
   The class is a scheduling hint: no propagator reads it.

   WHAT THE ENGINE KEEPS PER INSTANCE AND PER VARIABLE (M21-memory-T3, D-0273). An
   instance's scope is held ONCE, as the sorted distinct array [scopes]: the stored instance
   drops its [inst_vars] list after [create] / [add] have read it, and [scope] answers every
   later reader ([Analysis] through [~scope_of], the consistency oracle). There is no
   variable -> readers table besides [wake_static] ([watchers_of] recomputes one for the
   tests). The per-variable tables are sized once in [create] and each wake list trimmed to
   its length. The four flags read off the propagation loop are bytes ([Flags]); [dirty] and
   [in_queue], read per wake, stay [bool array]s. Every access is bounds-checked. *)

type outcome = Fixpoint | Conflict of Store.conflict

(* [propagate] was told to stop, between two runs (the stop poll of the header, M6-T21).
   Never escapes [Search], which re-raises it as its node-entry stop. *)
exception Stopped

(* Runs between two asks of [?stop], when the caller does not say. A clock read
   (Unix.gettimeofday through the CLI's closure) every 128 runs is noise next to 128
   propagator calls; on the codes model of D-0136 (47 k runs/s late in a 600 s run) 128
   runs take about 3 ms, which bounds the stop's latency there. *)
let default_poll_runs = 128

(* BAGUETTE_PRIORITY, read once (D-0246). [off] (the default, and an unset variable) is
   the FIFO; [classes] is the cost-class queue of the header, run by [loops_by_class] in
   [propagate]. Anything else is refused at startup rather than read as [off]: a
   misspelt switch in a campaign would otherwise measure the default twice. *)
(* [two] (D-0287) is the same loop with two queues instead of four: every class but
   [Learned_row] and [Global] in the first, in the FIFO's own order (the seed in id order,
   then the wakes as they come, exactly as [off] runs them), learned PB rows and globals in
   the second, run only when the first is empty. D-0283 measured why: a node is 10 to 22 %
   cheaper where a global runs and deferring it is the gain, while ordering [Cheap] before
   [Row] buys nothing and multiplies the cheap runs. [class_queue] is the map from a
   class's rank to its queue. *)
let classes_map = [| 0; 1; 2; 3 |]
let two_map = [| 0; 0; 1; 1 |]

let priority_default, class_queue_default =
  match Sys.getenv_opt "BAGUETTE_PRIORITY" with
  | None | Some ("" | "off") -> (false, classes_map)
  | Some "classes" -> (true, classes_map)
  | Some "two" -> (true, two_map)
  | Some s ->
      failwith
        (Printf.sprintf
           "BAGUETTE_PRIORITY=%s: expected off, classes or two (D-0246, D-0287)" s)

(* ------------------------------------------------------------------ triggers *)

(* Which kinds of [Domain.change] on a watched variable wake this instance. One field per
   non-[NoChange] constructor of [Domain.change], deliberately: when a new kind of change
   is added there, this record stops compiling and whoever adds it has to say what it
   means for waking, rather than having it default to "nobody cares".

   There is no [on_bound = false] instance today and it is hard to imagine a sound one -
   a bound move strictly shrinks the value set, so anything a propagator can read gets
   weaker - but the field is here rather than assumed so that the mask reads as a mask
   and not as a boolean with a long name. *)
type trigger = { on_bound : bool; on_holes : bool }

let wake_on_any = { on_bound = true; on_holes = true }
let wake_on_bounds = { on_bound = true; on_holes = false }

(* Why the trigger mask is sound: the argument in full, because a mistake here is
   invisible (M2-T5).

   Skipping a wake is sound exactly when re-running that propagator after that change
   would have pruned nothing. For an interior hole - [Domain.Holes], which by
   construction leaves [lo] and [hi] where they were - that holds for any propagator
   whose output is a function of the bounds of its variables and nothing else. It reads
   the same [lo] and [hi] as before, so it computes the same thing, so it prunes nothing
   new. Nothing weaker than "reads only the bounds" will do: a propagator that consults
   [Domain.mem], [Domain.size] or [Domain.iter] can see the hole and must be woken.

   [Propagator.consistency] is the only per-instance declaration available, so it is what
   the default derivation below reads - and note that this is a *stretch of its meaning*.
   docs/GLOSSARY.md defines "bounds consistent" as a promise about a propagator's OUTPUT
   ("guarantees lo and hi of each variable can be extended to a solution, saying nothing
   about interior values"), while what is needed here is a statement about its INPUT.
   The two coincide for every [Bounds] family in the tree. When the mask was written,
   [linear.ml] and [bool2int.ml] were the only [Bounds] instances (int_le, int_lt, lin_eq
   and int_eq are all [Linear.t] values), and each touches [Domain.lo] and [Domain.hi]
   and no other domain reader. The [Bounds] families added since (pb.ml and clause.ml's
   order-literal clauses, maxmin.ml, reif_lin_le.ml, arith.ml) call none of [Domain.mem],
   [Domain.size] or [Domain.iter] either (checked by grep on 2026-11-27; pb.ml reads an
   order literal off [lo] and [hi]). [ne.ml] declares [Value] and does read [Domain.mem],
   and the Boolean clause family of clause.ml declares [Domain], so both keep
   [wake_on_any]. The one optional argument that overrides this default, [?trigger] of
   [create] and [add], is passed by no caller in lib/ or bin/.

   That coincidence is not a theorem, and this is the gap to close: either
   [Propagator.instance] grows a [trigger] field that an instance states for itself, or
   docs/GLOSSARY.md's "bounds consistent" is extended to say a Bounds propagator reads
   only bounds. D-0034 settled the principle (a wake trigger is a property of what a
   propagator READS, not of what it promises) and neither change has been made. Until
   then, a NEW [Bounds] propagator that reads holes would be starved, and would be caught
   by [check_fixpoint] under BAGUETTE_DEBUG, which is why that check shipped in the same
   round as this mask. *)
let trigger_of_consistency = function
  | Propagator.Bounds -> wake_on_bounds
  | Propagator.Domain | Propagator.Value | Propagator.Checking -> wake_on_any

let default_trigger (inst : Propagator.instance) =
  trigger_of_consistency inst.Propagator.inst_consistency

let wakes_on trig (c : Domain.change) =
  match c with
  | Domain.NoChange -> false
  | Domain.Bound _ -> trig.on_bound
  | Domain.Holes _ -> trig.on_holes

(* --------------------------------------------------------------- counters *)

(* Wake bookkeeping. A masked wake is invisible in the answer and invisible in the proof
   (docs/ROADMAP.md M2-T5: "a skipped wake is invisible except in the node count"), so
   the one thing that must not also be invisible is whether the mask fires at all. These
   are process-global rather than per-engine because the interesting question is asked of
   a whole solve, across every engine a run builds. Three [incr]s on the fixpoint loop's
   hot path, which is noise next to a propagator call.

   They stay three refs of this module and did not join [Counters] (D-0297): [incr] on a
   ref is one read-modify-write instruction, a record field's update is a load, an add
   and a store, and these are on the wake loop's path. Measured: the three as [Counters]
   fields cost 0.03 to 0.12 % instructions per node on the scaling lane's five lines. *)
let runs = ref 0
let wakes = ref 0
let masked_wakes = ref 0

let reset_stats () =
  runs := 0;
  wakes := 0;
  masked_wakes := 0

let stats () = (!runs, !wakes, !masked_wakes)

(* The engine's run counters, PER ENGINE: the three GCS prints under `-s`, then the wake
   filters' and the seed's own (M2-T6 added the first three, to compare the two solvers).

   [c_runs]       propagator runs taken off the queue by [propagate]          (GCS
                  `propagations`).
   [c_effectful]  runs that returned [Fixpoint] AND grew the trail, i.e. changed at
                  least one domain                                 (GCS
                  `effectfulPropagations`).
   [c_contra]     runs that returned [Conflict]                     (GCS
                  `contradictingPropagations`). A run that pruned and then failed is
                  counted here and NOT in [c_effectful]: the two are disjoint, so
                  [c_runs - c_effectful - c_contra] is exactly the number of runs that
                  did nothing at all, which is the number the wake discipline is for.
   [c_wakes] [c_masked]  the wakes delivered and the wakes the trigger mask dropped, as
                  the process-global pair above, per engine.

   Only the fixpoint loop counts. [check_fixpoint] (the re-checker) and the consistency
   oracle of BAGUETTE_CONSISTENCY (M2-T10, lib/core/oracle.ml) run propagators too,
   but they are audits of the loop and must not inflate the figure they audit -- a
   BAGUETTE_DEBUG run reports the same counts as a plain one.

   Per engine and not process-global (the globals above stay, for BAGUETTE_WAKE_STATS
   and for the tests that predate this) because a solve builds exactly one engine
   ([Compile.compile]) and [bin/main.ml] prints this record beside [Search.stats],
   which is per solve too: a counter that outlived its run could not sit on the same
   `limit:` line as the node count it is divided by. Counted by the engine, never read
   from the proof (the rule of M1-T36, which gave the search a real node counter in place
   of a proxy read off the proof). *)
type counters = {
  mutable c_runs : int;
  mutable c_effectful : int;
  mutable c_contra : int;
  mutable c_wakes : int;
  mutable c_masked : int;
  mutable c_seeded : int;
      (** runs taken from the SEED: every [propagate] call walks one seed slot per
          instance, in id order, and runs the slots that are DIRTY (watching a change
          since the last joint fixpoint, woken before their slot came up, or not yet at a
          recorded fixpoint; "THE INCREMENTAL SEED"). [c_runs - c_seeded] is the runs that
          came from wakes. Before the incremental seed (M6-T18) every slot was run, so
          this grew by [n_instances] per call. *)
  mutable c_skipped : int;
      (** seed slots passed over as CLEAN: each is a run the full seed made there and
          that, by the argument of "THE INCREMENTAL SEED", could prune nothing.
          [c_seeded + c_skipped] is what [c_seeded] counted before M6-T18. *)
  mutable c_vetoed : int;
      (** self-wakes dropped by the self-wake veto, because the instance's idempotence
          claim is honoured ([honours_claim], M2-T6). Counted apart from [c_masked]: a
          mask drops a wake by KIND of change, the veto by WHO made it. *)
  mutable c_advised : int;
      (** wakes (and seed marks) the instance's own advisor [inst_advise] declined,
          after the mask and the veto let them through (M6-T20, D-0104). *)
}

let counters_create () =
  {
    c_runs = 0;
    c_effectful = 0;
    c_contra = 0;
    c_wakes = 0;
    c_masked = 0;
    c_seeded = 0;
    c_skipped = 0;
    c_vetoed = 0;
    c_advised = 0;
  }

(* Off unless asked for: BAGUETTE_WAKE_STATS=1 prints the counters to stderr at exit.
   stderr, not stdout, so that scripts/run_model_tests.sh's diff against
   test/expected/*.out is untouched by it. *)
let () =
  match Sys.getenv_opt "BAGUETTE_WAKE_STATS" with
  | Some ("1" | "true" | "yes" | "on") ->
      at_exit (fun () ->
          Printf.eprintf "baguette: propagator runs=%d wakes=%d masked=%d\n" !runs !wakes
            !masked_wakes)
  | _ -> ()

(* ------------------------------------------------------------------- engine *)

(* THE RUN QUEUE (D-0375): a FIFO of instance ids in a ring buffer, for [propagate]'s
   queues. It replaced [Stdlib.Queue], which allocated a cell per push (a wake, on the
   default loop) for a queue whose members are distinct ids below the instance count (the
   [in_queue] marks), so the ring never holds more than that; it grows by doubling all the
   same. The order of [pop]s is the order of [push]es, as [Stdlib.Queue]'s, so the runs,
   the search and the proof are the same. The capacity is a power of two, so a position is
   [land]ed into range. [pop] of an empty ring raises [Queue.Empty], as [Queue.pop]; every
   caller tests [is_empty] first. The wake walk's LIST stays: a buffer in its place was
   withdrawn by D-0243 and measured neutral again with this ring (D-0375 section 3). *)
module Ring = struct
  type t = { mutable buf : int array; mutable head : int; mutable len : int }

  let create () = { buf = Array.make 16 0; head = 0; len = 0 }
  let is_empty q = q.len = 0

  let clear q =
    q.head <- 0;
    q.len <- 0

  let push x q =
    let cap = Array.length q.buf in
    if q.len = cap then (
      let b = Array.make (2 * cap) 0 in
      for k = 0 to q.len - 1 do
        b.(k) <- q.buf.((q.head + k) land (cap - 1))
      done;
      q.buf <- b;
      q.head <- 0);
    Array.unsafe_set q.buf ((q.head + q.len) land (Array.length q.buf - 1)) x;
    q.len <- q.len + 1

  let pop q =
    if q.len = 0 then raise Queue.Empty;
    let x = Array.unsafe_get q.buf q.head in
    q.head <- (q.head + 1) land (Array.length q.buf - 1);
    q.len <- q.len - 1;
    x

  let iter f q =
    let m = Array.length q.buf - 1 in
    for k = 0 to q.len - 1 do
      f (Array.unsafe_get q.buf ((q.head + k) land m))
    done
end

(* The engine's state. Where each group of fields came from, for the history: [born] to
   [incremental] with the incremental seed (M6-T18, D-0098); [poll_left] with the stop
   poll (M6-T21, D-0136); [scopes], [wake_static], [dyn_ids] to [wp2], [births],
   [heap], [dirty] and [in_queue] with the per-node pass on the XOR code models (M6-T22,
   D-0138); [moved] and the three watch slots per variable with the wake index by
   direction (M11-complexity-T3, D-0142); [resting] to [released] with RESTING
   (M11-complexity-T17, D-0173); [removed] and [pending] with instance removal
   (M21-memory-T3, D-0226); [trig_bits] and [attr_ok] with the closure-free wake walk
   (M20-pernode-T4, D-0243); [priority] and [cls] with the cost-class queue
   (M19-config-T9, D-0246). *)
type t = {
  mutable instances : Propagator.instance array;
      (** By id, [0 .. count - 1]; the slots past [count] are [vacant]. *)
  mutable run_fn : (Store.t -> Propagator.result) array;
  mutable adv_fn : (Store.t -> Var.t -> bool) array;
  ids_dense : bool;
      (** THE DENSE FIELDS (D-0375): [run_fn.(i) == instances.(i).run] and [adv_fn.(i) ==
          instances.(i).inst_advise] for every [i] of [instances] (the vacant tail
          included), written together by [set_slot] and grown together in [add]; nothing
          else writes [instances] or these. And [ids_dense]: every instance's id is its
          slot ([instances.(i).id = i] for [i < count]), true unless [create] was handed
          ids out of their positions (a test may be); [add] checks the new id is
          [count], [remove]'s tombstone keeps the id, so it holds for the engine's life.
          [run_one] and [advises] read these instead of the instance record: the record is
          one more dependent load, a cache miss on a learned database, for one field (the
          walk's and the run's hottest loads by the profile of D-0375 section 1). The
          values are the record's own, physically, so every run, answer and wake is the
          same. BAGUETTE_DEBUG checks the equality at each run and ask ([check_dense]). *)
  fifo : Ring.t;
  mutable fifo_busy : bool;
      (** [propagate]'s FIFO, kept from call to call so that its buffer is allocated once,
          and whether a call holds it (a nested call, which nothing makes today, would
          take a ring of its own) (D-0375, [Ring]). *)
  mutable count : int;
      (** The number of instances. Every id-indexed array of this record is at least
          this long and grows by DOUBLING in [add]. Each grew by one before M6-T22, so a
          learned clause copied six arrays of the whole database; M6-T22 (D-0138) was the
          per-node cost pass on the XOR code models, which also built the watched-literal
          wake index below. *)
  (* There was a [watchers] table here, var -> ids of the instances that read it, as a
     [Hashtbl] of [int list]. Since D-0243 the wake walks read [wake_static] and
     [check_attribution] reads [scopes], so nothing on the solver's path read it any more,
     and it was the largest of the three copies of the (variable, instance) pairs: 40 to
     90 bytes a pair (a list cell, the bucket, the boxed key) where [wake_static] holds 8,
     1.7 GB of code-generator's live heap (M21-memory-T3, D-0273). [watchers_of] answers
     the same list from [scopes], for the tests that use it as an oracle. *)
  (* id -> that instance's trigger mask, indexed by [Propagator.id] (not by position in
     [instances]) because that is what the watcher lists hold. Any id with no instance
     gets [wake_on_any]: an unknown instance is one whose reads are unknown, and the safe
     answer for an unknown reader is always "wake it". *)
  mutable triggers : trigger array;
  mutable trig_bits : Bytes.t;
      (** [triggers] as one byte per id, bit 1 [on_bound] and bit 2 [on_holes], for the
          wake walk's mask ([wakes_id], called by [wants]): a byte read where it called
          [trigger_of] and read a record (D-0243). Written with [triggers], at [create]
          and [add], and grown with it, filled as [wake_on_any] is. *)
  ctr : counters;  (** this engine's run counters, see [counters]. *)
  mutable runs_by_id : int array;
      (** MEASUREMENT ONLY (M6-T20): runs and effectful runs PER INSTANCE, indexed by id
          and grown on demand, so [family_table] can say which propagator FAMILY the
          [c_runs] of a solve belong to. One array write per run; nothing reads them
          but the report. *)
  mutable eff_by_id : int array;
  mutable veto : Bytes.t;
      (** id -> whether this instance's own prunings may skip re-waking it, i.e.
          [honours_claim] (the self-wake veto). Indexed by id like [triggers], grown by
          [add] like it, and an id with no entry is [false]: an unknown instance is
          re-woken. *)
  mutable born : int array;
      (** id -> the [epoch] of the first [Fixpoint] return after which this instance has
          been at its fixpoint, or [unborn] until there has been one. An instance is known
          to be at its fixpoint at a recorded fixpoint state only if it was born at or
          before that state's epoch. Grown by [add] with [unborn]. *)
  mutable epoch : int;  (** the number of [Fixpoint] returns so far. *)
  mutable fixpoints : (int * int) list;
      (** the joint fixpoints this engine has returned whose state is still the
          store's, as [(trail length, epoch)], most recent first and strictly decreasing
          in length. See "THE INCREMENTAL SEED". *)
  mutable seen : (Store.t * int) option;
      (** the store [propagate] last ran on, and its low-water handle. *)
  mutable incremental : bool;
      (** [false] makes every call seed every instance, as before the incremental seed
          (M6-T18). For tests that compare the two; a solve never sets it. *)
  mutable poll_left : int;
      (** completed runs left before [propagate] next asks its [?stop]. PER ENGINE and
          carried ACROSS calls, so a long run of short nodes still polls on schedule; only
          a call given [?stop] counts it down. *)
  mutable scopes : int array array;
      (** id -> the instance's [inst_vars] as SORTED, DEDUPLICATED variable ints, so
          [check_attribution] answers "does [id] watch [v]" by binary search. Indexed by
          id and grown by [add] like [triggers]; an id with no entry has the empty scope.
          See [in_scope] for why this replaced a walk of the watcher list. *)
  mutable wake_static : int array array;
  mutable wake_len : int array;
      (** variable int -> the ids of the instances with NO [inst_watched] that read it, as
          [wake_static.(x).(0 .. wake_len.(x) - 1)], OLDEST first, so newest first when
          walked downwards. Every reader of the variable ([scopes]) minus the self-watching
          instances, indexed by array rather than hashed. Grown on demand; a variable past
          its end has no such reader. Walking the array from its last cell down visits the
          ids in the order of the [int list], newest first, that it replaced in
          M20-pernode-T4 (D-0243), when the walk over that list was most of
          [watchers_of_new_entries]. *)
  mutable attr_ok : int array;
      (** variable int -> an id [check_attribution] has found in [scopes] for that
          variable, or [-1] (D-0243): a memo of a POSITIVE answer of
          [in_scope], so a run that prunes the same variables as the last check of the
          same instance skips the binary search. Exact because a scope never changes
          while its id is live; [purge], the one place that empties a scope, resets the
          memo of every variable of the scopes it empties. Sized with [wake_static]; a
          variable past its end is checked without the memo. *)
  mutable moved : Bytes.t;
      (** variable int -> the bound moves (bit 1 lower, bit 2 upper) of the entries
          [watchers_of_new_entries] has walked so far, i.e. of this walk's NEWER entries
          on the variable, for the wake index by direction. All zero between walks; sized
          with [wake_static]. *)
  mutable dyn_ids : int array array;
  mutable dyn_len : int array;
      (** WATCH SLOT -> the self-watching instances that CURRENTLY watch it, as
          [dyn_ids.(s).(0 .. dyn_len.(s) - 1)], in no particular order. The invariant,
          kept by [sync_watched]: [id] is there exactly once iff [s] is [wv1.(id)] or
          [wv2.(id)]. A slot is a [Propagator.watch], three per variable [x]: [3x] for a
          watch any change of [x] may falsify, [3x + 1] for one only a LOWER-bound move
          falsifies, [3x + 2] for one only an UPPER-bound move does ("the wake index by
          direction" below). *)
  mutable wv1 : int array;
  mutable wv2 : int array;
      (** id -> the two watch slots a self-watching instance reported at the end of its
          last run, or [-1] before its first. *)
  mutable wp1 : int array;
  mutable wp2 : int array;
      (** id -> where its entry sits in [dyn_ids.(wv1.(id))] and [dyn_ids.(wv2.(id))], so
          a watch move removes it in O(1). When both watches are in one slot there is one
          entry and [wp1] holds it. *)
  mutable ks_slots : int array array;
  mutable ks_pos : int array array;
      (** id -> the watch SET of an instance packed with [inst_watch_set] (D-0328): its
          slots, sorted and distinct, as it reported them at the end of its last run
          ([||] before its first run, and for every other instance), and where each of its
          entries sits in [dyn_ids] of that slot. [dyn_ids]'s invariant extends to it:
          such an [id] is in [dyn_ids.(s)] exactly once iff [s] is one of
          [ks_slots.(id)]. Kept by [sync_watch_set], [dyn_remove] and [remove]. *)
  mutable ks_raw : int array array;
      (** id -> the array the instance's [inst_watch_set] returned last time, as it
          returned it: the SAME array again (physically) means the same set, and the
          index is left as it is without sorting anything. *)
  mutable ks_hi : int array array;
  mutable ks_lo : int array array;
      (** id -> for an instance packed with [inst_watch_keys] (D-0342), its own arrays of
          thresholds by cell ([Propagator.watch_cells]'s [wc_hi] and [wc_lo]), read at every
          ask of its entries in [kd_ids]; [||] for every other instance. *)
  mutable kc_pos : int array array;
  mutable kc_var : int array array;
  mutable kc_fail : (Store.t -> int -> Domain.t -> bool) array;
  mutable kc_full : (unit -> unit) array;
      (** id -> for a keyed instance (D-0344, its watch set by delta): [kc_pos.(id).(2 c)]
          and [.(2 c + 1)] where cell [c]'s lower and upper slot entries sit in [kd_ids]
          ([-1]: not watched), and [kc_var.(id).(c)] the cell's variable
          ([Propagator.watch_cells]'s [wc_var]); [||] for every other instance.
          [kc_fail.(id)] and [kc_full.(id)]: its [wc_fail] and [wc_full], called on each keyed
          ask answered yes (its answer is whether the instance still wants the run, D-0346:
          a counting row may decline) and on each run made without an ask; [fail_yes] and
          [ignore] before its first run and for every other instance. *)
  mutable kc_slot : int array;
  mutable kc_remove : (unit -> unit) array;
      (** id -> a counting row's slot in lib/core/prop/pb.ml's table ([-1]: none) and what
          [remove] calls ([Propagator.watch_cells]' [wc_slot], [wc_remove], D-0363) *)
  mutable keyed : Bytes.t;
      (** id -> packed with [inst_watch_keys]: its slots sit in [kd_ids], not [dyn_ids],
          and [ks_pos] gives its positions there. Grown by [add] like [removed]. *)
  mutable kd_ids : int array array;
  mutable kd_cell : int array array;
  mutable kd_coef : int array array;
  mutable kd_slot : int array array;
  mutable kd_keys : int array array array;
      (** at the same position as [kd_cell]: the coefficient of the cell when it is a counting
          row's UNIT CELL on this slot's side, else 0 ("THE UNIT ASK", D-0363) *)
  kcopy : Propagator.key_copy;
      (** [kcopy.kc_v.(s)], at the same position as [kd_cell]: the entry's KEY, its instance's
          [ks_hi.(id).(c)] on an upper slot and [ks_lo.(id).(c)] on a lower one ("THE KEY
          COPY", D-0383), written through by the instance ([Propagator.key_copy]) *)
  mutable kd_len : int array;
      (** WATCH SLOT -> the KEYED instances that currently watch it (D-0342, "THE KEYED
          WATCH SET"): [kd_ids.(s).(0 .. kd_len.(s) - 1)], in no particular order, and at
          the same position, in [kd_cell], the cell of the slot's variable in the
          instance's [ks_hi] and [ks_lo]. The invariant, kept by [sync_keyed], [kd_remove]
          and [remove]: a keyed [id] is in [kd_ids.(s)] exactly once iff [s] is one of
          [ks_slots.(id)], at [ks_pos], with the cell its last [inst_watch_keys] gave. *)
  mutable births : (int * int list) list;
  mutable newborns : int list;
      (** [born], inverted. [newborns] is every id whose [born] is
          [unborn]; [births] holds, most recent first and so in DECREASING epoch, one
          [(e, ids)] per epoch some instance is born at, with exactly the ids whose [born]
          is [e]. So "every id born after epoch [e]" is [newborns] plus the head of
          [births] down to [e], and [propagate] reads and updates [born] through it in
          time proportional to the instances concerned rather than to all of them. *)
  mutable heap : int array;
  mutable heap_len : int;
      (** the DIRTY seed slots of the current [propagate] call, as a binary min-heap of
          ids, so the seed visits them in id order without walking the clean ones. An id
          is in it iff its [dirty] flag is set. Empty between calls. *)
  mutable dirty : bool array;
  mutable in_queue : bool array;
      (** [propagate]'s seed marks and queue membership, by id, kept from one call to the
          next and ALL FALSE between calls ([propagate] clears what it set, on every
          exit). They were allocated per call: two arrays of the whole database per search
          node, in the major heap once past 256 instances. *)
  mutable resting : Bytes.t;
  mutable rest_levels : int list array;
  mutable rest_top : int;
  mutable releasing : Bytes.t;
  mutable released : int list;
      (** the RESTING self-watching instances ([rest_on]; empty unless
          BAGUETTE_REST_SATISFIED=on).
          [resting] is id -> whether the id sits in [rest_levels], which is level -> the
          ids resting on a literal held up by a bound pushed at that level; [rest_top] is
          at least the highest non-empty level, or [-1]. [releasing] is id -> released by
          a backtrack and not run since; [released] holds those ids (and possibly some
          whose flag a run has cleared since). *)
  mutable removed : Bytes.t;
      (** id -> taken out of this engine by [remove] ("REMOVING an instance"). Its slot in
          [instances] holds a [tombstone], it is in no wake list once [purge] has run, and
          it is never marked dirty again. Indexed by id, grown by [add] like [dirty]. *)
  mutable kmoved : int list;
      (** the keyed instances whose ask moved their keys in the current walk or seed
          ([Propagator.keys_moved], D-0353), synced at its end by [sync_moved]; empty
          between walks *)
  mutable pending : int list;
      (** removed ids whose [wake_static] entries are still there, purged
          together by [purge] at the start of the next [propagate], so that a reduction
          evicting k rows walks each variable's list once and not k times. Their [scopes]
          entry is what says which lists to purge. *)
  mutable priority : bool;
      (** run the queue by cost class (the header's cost-class queue). Set from
          BAGUETTE_PRIORITY at [create]; tests set it with [set_priority]. *)
  mutable class_queue : int array;
      (** class rank -> the queue it runs in under [priority]: [classes_map] (four
          queues) or [two_map] (two, D-0287). *)
  mutable cls : Bytes.t;
      (** id -> [Propagator.cost_rank] of its class, written at [create] and [add]
          whatever [priority] says, so switching it on later is exact. *)
  mutable declined : (int * Var.t) list;
      (** under BAGUETTE_DEBUG only, the asks the advisors declined during the current
          wake walk or seed, newest first, waiting for [check_declined] (D-0142 section
          1). Always [[]] when BAGUETTE_DEBUG is off. *)
}

let unborn = max_int

(* The filler of [instances] past [count]. Never run: every reader of [instances] stops
   at [count]. *)
let vacant : Propagator.instance =
  {
    Propagator.id = -1;
    inst_name = "<vacant>";
    inst_consistency = Propagator.Checking;
    inst_vars = [];
    run = (fun _ -> Propagator.Fixpoint);
    inst_row = Propagator.no_row;
    inst_row_at = None;
    inst_advise = Propagator.advise_always;
    inst_watched = None;
    inst_watch_set = None;
    inst_watch_keys = None;
    inst_idempotent = false;
    inst_attach = Propagator.attach_never;
  }

(* [a] with room for index [id], doubling, the new slots [fill]. *)
(* A per-id FLAG read off the propagation loop ([veto], [resting], [releasing], [removed]):
   one byte per id, ['\001'] for true. They were [bool array]s, a word per id per flag
   (M21-memory-T3, D-0273). [get] and [set] are bounds-checked, as the arrays' accesses were;
   [room] grows by doubling like [room] below, filled with false. [dirty] and [in_queue]
   stay [bool array]s: the loop reads them per wake, and as bytes they cost 0.26 % of a node
   on elitserien handball12 checked, a gain only unchecked, which D-0273 declined. *)
module Flags = struct
  let make n = Bytes.make n '\000'
  let get b i = Bytes.get b i <> '\000'
  let set b i v = Bytes.set b i (if v then '\001' else '\000')

  let room b id =
    let n = Bytes.length b in
    if id < n then b
    else
      let c = make (max (id + 1) (2 * n)) in
      Bytes.blit b 0 c 0 n;
      c
end

let room a id fill =
  let n = Array.length a in
  if id < n then a
  else
    let b = Array.make (max (id + 1) (2 * n)) fill in
    Array.blit a 0 b 0 n;
    b

(* Slot [i] of [instances] and its dense fields, together (D-0375, the record's
   [run_fn]). *)
let set_slot t i (inst : Propagator.instance) =
  t.instances.(i) <- inst;
  t.run_fn.(i) <- inst.Propagator.run;
  t.adv_fn.(i) <- inst.Propagator.inst_advise

exception Bad_dense of string

(* Under BAGUETTE_DEBUG: slot [i]'s dense fields are its record's. *)
let check_dense t i =
  let inst = t.instances.(i) in
  if
    t.run_fn.(i) != inst.Propagator.run
    || t.adv_fn.(i) != inst.Propagator.inst_advise
    || (t.ids_dense && i < t.count && inst.Propagator.id <> i)
  then
    raise
      (Bad_dense
         (Printf.sprintf "D-0375: slot %d (%s): a dense field is not its record's" i
            inst.Propagator.inst_name))

(* A trigger as the byte [trig_bits] holds, and that table grown to [n] ids,
   filled with [wake_on_any]'s byte as [room] fills [triggers]. *)
let trig_byte trig = (if trig.on_bound then 1 else 0) lor if trig.on_holes then 2 else 0

let bits_room b n =
  let m = Bytes.length b in
  if n <= m then b
  else
    let c = Bytes.make n (Char.chr (trig_byte wake_on_any)) in
    Bytes.blit b 0 c 0 m;
    c

(* An instance's cost class as the byte [cls] holds, from its
   scope (the sorted set below, so [Array.length] is the number of DISTINCT variables),
   and that table grown to [n] ids. *)
let class_byte inst ~scope =
  Char.chr (Propagator.cost_rank (Propagator.cost_class inst ~arity:(Array.length scope)))

let class_room b n =
  let m = Bytes.length b in
  if n <= m then b
  else
    let c = Bytes.make n (Char.chr 0) in
    Bytes.blit b 0 c 0 m;
    c

(* An instance's scope as the sorted set of its variables' ints. *)
let scope_of (inst : Propagator.instance) =
  Array.of_list
    (List.sort_uniq Int.compare (List.map Var.to_int inst.Propagator.inst_vars))

(* Binary search for [x] in the sorted [s.(lo .. hi - 1)]. Top level since D-0243: as a
   local [go] it closed over [s] and [x], a closure allocated per [in_scope] call, i.e.
   per new trail entry. *)
let rec mem_sorted (s : int array) x lo hi =
  if lo >= hi then false
  else
    let mid = (lo + hi) lsr 1 in
    let y = s.(mid) in
    if y = x then true
    else if y < x then mem_sorted s x (mid + 1) hi
    else mem_sorted s x lo mid

let in_scope t id v =
  id >= 0
  && id < Array.length t.scopes
  &&
  let s = t.scopes.(id) in
  mem_sorted s (Var.to_int v) 0 (Array.length s)

(* How many scope-indexed instances read [v]: the length of its static wake list, so a
   learned clause (indexed by its watches) is not counted. Read by [Probe]'s order
   (D-0286) at the root; O(1). *)
let degree t v =
  let x = Var.to_int v in
  if x < Array.length t.wake_len then t.wake_len.(x) else 0

(* The ids of the live instances that read [v], NEWEST FIRST (the instance added last, or
   last in [create]'s list, at the head): the list the [watchers] table held until
   D-0273, recomputed from [scopes] by a walk over every instance. A removed instance is
   in it until [purge] empties its scope, as it was in the table until [purge] filtered
   it. For the tests that use it as an oracle; nothing on the solver's path calls it. *)
let watchers_of t v =
  let acc = ref [] in
  for i = 0 to t.count - 1 do
    let id = t.instances.(i).Propagator.id in
    if in_scope t id v then acc := id :: !acc
  done;
  !acc

(* [in_scope] for [check_attribution], through the [attr_ok] memo of a positive
   answer (see the field). The same answer as [in_scope]: a memo hit is a pair the binary
   search accepted while the scope it searched is still the id's scope. *)
let watches_memo t id v =
  let x = Var.to_int v in
  if x < Array.length t.attr_ok then
    t.attr_ok.(x) = id
    || in_scope t id v
       &&
       (t.attr_ok.(x) <- id;
        true)
  else in_scope t id v

(* ----------------------------------------- the wake index of watched literals (M6-T22)

   RULE. An instance packed with [inst_watched] (a watched-literal advisor: today a
   learned clause) is indexed by the variables it currently WATCHES, in [dyn_ids], and not
   by its whole scope. Every other instance is indexed by its scope, in [wake_static].

   WHY. A learned clause's advisor answers from its two watched literals in O(1) (M6-T20,
   D-0104), and says no to a change of any variable it does not watch. While the clause's
   WHOLE scope stayed registered, every trail entry on a variable asked every learned
   clause naming that variable, to be told no. On the codes models (D-0138: QR48, 23 367
   nodes, 11 684 learned clauses of width 9 to 16 and more) that was 439 million asks for
   23 k nodes, 18 800 per node, and the asking -- [advises], the clause's [ask], the
   closure call and the cache miss on each clause record -- was 37 % of the cycles.

   HOW THE INDEX FOLLOWS. After every run of a self-watching instance, whoever ran it,
   [sync_watched] reads the two variables back and moves the instance's entries. The [run]
   in [t.instances] is wrapped at [create] / [add] to do that, so no caller -- the
   fixpoint loop, the BAGUETTE_DEBUG re-runs, the consistency oracle -- can run it without
   the index following. A wake on [x] then asks exactly the instances whose advisor could
   say yes, the same question the full scope asked, so the set of instances queued is the
   old set (the others all answered no).

   The ORDER is kept as well: per trail entry the scope-indexed walk queued the woken ids
   in ascending id order (the watcher list is newest-first and is walked by prepending),
   and [watchers_of_new_entries] merges the woken self-watching ids into the static ones
   by id. A self-watching instance never sits in [wake_static], whose lists are
   otherwise the scope-indexed ones. Before its first run such an instance is in no list
   at all, which loses nothing: it was [add]ed since the last fixpoint, so [propagate]
   seeds it (rule (b) of "THE INCREMENTAL SEED", a newborn) and any wake could only have
   marked a slot that is dirty already.

   The declaration of what an instance reads, every instance and its whole scope, is
   unchanged ([scopes], and [watchers_of] read from it, the table it replaced in D-0273),
   because that is what an instance reads, which test_engine.ml's
   wake-order oracle and the attribution argument are stated against. *)

(* ------------------------------ the wake index by direction (M11-complexity-T3, D-0142)

   RULE. A self-watching instance reports each watch as a [Propagator.watch], which also
   says which bound move can falsify it, and the index keeps three slots per variable:
   [3x] (any change may falsify the watch), [3x + 1] (only a lower-bound move), [3x + 2]
   (only an upper-bound move). An entry on [x] asks slot [3x] always, [3x + 1] when IT OR
   A NEWER ENTRY OF THE SAME WALK moved [x]'s lower bound, and [3x + 2] likewise for the
   upper bound ([t.moved]). The seed asks by the entry's own moves.

   WHY. The index above would ask a learned clause on EVERY change of a watched variable,
   and most of those changes cannot make it want a run: a watch `x >= k` is falsified
   only when [hi x] drops below [k], so a move of [lo x] can never falsify it. D-0138
   section 5 measured that half on QR48 (37.3 M wakes, 17.1 M declined) and filed it; it
   was item E1 of the complexity inventory (D-0140), built by M11-complexity-T3 (D-0142).

   WHY IT WAKES THE SAME INSTANCES IN THE SAME ORDER, apart from runs that do nothing.
   Call "the plain walk" the one that asked every self-watching instance of [x] on every
   entry on [x]. The ask is a function of the store, not of the entry: it answers yes iff
   a watch of the instance on [x] is false NOW, so every entry on [x] of one walk gets the
   same answers, and the plain walk placed an instance at its FIRST occurrence, the OLDEST
   entry on [x] whose trigger kind it wants (the woken lists are oldest-entry-first, and a
   later occurrence is a no-op of [enqueue]/[mark_dirty]). Take an instance whose watch on
   [x] is false now, say `x >= k`. Either an entry of this walk moved [hi x] below [k],
   and then every entry on [x] at or before it in age asks the upper slot, the oldest one
   included, so the instance is placed where it was; or [hi x] was below [k] before the
   walk. Then it was false when the instance last ran: had it been falsified since, the
   walk or seed that saw that entry asked the upper slot, and the instance has run since
   or is still queued, where a second wake changes nothing. A run that leaves a false
   watch is a conflict (which ends the call and is backtracked over, both watches being
   falsified at the conflict's level) or a unit propagation, after which the clause is
   SATISFIED by its one non-false literal; so the clause is satisfied, every literal but
   the true one is false, and the run the plain walk gave it changes nothing: the clause's
   run ([Clause.Learned_clause.propagate]) finds no open term, and its rewatch keeps the
   true literal and picks the latest-falsified other literal again, which is the same one
   because no falsification position has moved. That run, and the asks that answer no, are
   what goes: WORK counters (wakes, advised, props), never the trail. The seed only marks,
   so its order never mattered, and the same two cases cover which slots it marks. The
   woken ids are merged by id as before, deduplicated ([sort_desc_uniq]) because one
   instance can now sit in two slots of one variable.

   Under BAGUETTE_DEBUG the instances of the slots an entry does not ask are recorded as
   declined asks ([record_unasked]), so [check_declined] runs each one nothing else woke,
   as it did when they were asked: the satisfied clauses above pass it, and a watch whose
   direction was wrong would not. *)

let ensure_var t x =
  let n = Array.length t.wake_static in
  if x >= n then (
    let m = max (x + 1) (2 * n) in
    let ws = Array.make m [||] in
    Array.blit t.wake_static 0 ws 0 n;
    t.wake_static <- ws;
    let wl = Array.make m 0 in
    Array.blit t.wake_len 0 wl 0 n;
    t.wake_len <- wl;
    let ao = Array.make m (-1) in
    Array.blit t.attr_ok 0 ao 0 n;
    t.attr_ok <- ao;
    let mv = Bytes.make m '\000' in
    Bytes.blit t.moved 0 mv 0 n;
    t.moved <- mv;
    let di = Array.make (3 * m) [||] in
    Array.blit t.dyn_ids 0 di 0 (3 * n);
    t.dyn_ids <- di;
    let dl = Array.make (3 * m) 0 in
    Array.blit t.dyn_len 0 dl 0 (3 * n);
    t.dyn_len <- dl;
    let grow a =
      let b = Array.make (3 * m) [||] in
      Array.blit a 0 b 0 (min (Array.length a) (3 * n));
      b
    in
    t.kd_ids <- grow t.kd_ids;
    t.kd_cell <- grow t.kd_cell;
    t.kd_coef <- grow t.kd_coef;
    t.kd_slot <- grow t.kd_slot;
    t.kd_keys <-
      (let b = Array.make (3 * m) [||] in
       Array.blit t.kd_keys 0 b 0 (min (Array.length t.kd_keys) (3 * n));
       b);
    t.kcopy.Propagator.kc_v <- grow t.kcopy.Propagator.kc_v;
    let kl = Array.make (3 * m) 0 in
    Array.blit t.kd_len 0 kl 0 (min (Array.length t.kd_len) (3 * n));
    t.kd_len <- kl)

let dyn_push t x id =
  ensure_var t (x / 3);
  let len = t.dyn_len.(x) in
  let a = t.dyn_ids.(x) in
  let a =
    if len < Array.length a then a
    else
      let b = Array.make (max 4 (2 * len)) 0 in
      Array.blit a 0 b 0 len;
      t.dyn_ids.(x) <- b;
      b
  in
  a.(len) <- id;
  t.dyn_len.(x) <- len + 1;
  len

(* Swap-remove the entry at [i] of slot [x]'s slice: the order inside one slice carries
   nothing, the wake loop sorts what it wakes. The entry moved into [i] has its position
   updated; it belongs to an instance whose [wv1]/[wv2] are current. With both its
   watches on [x] it has ONE entry and both positions name it, so both are updated
   (D-0142 section 1: updating [wp1] alone left [wp2] stale, which only the
   BAGUETTE_DEBUG position check reads, and which it then reported as a lost entry). *)
let dyn_remove t x i =
  let len = t.dyn_len.(x) in
  let a = t.dyn_ids.(x) in
  let moved = a.(len - 1) in
  a.(i) <- moved;
  t.dyn_len.(x) <- len - 1;
  if i < len - 1 then (
    if t.wv1.(moved) = x then t.wp1.(moved) <- i;
    if t.wv2.(moved) = x then t.wp2.(moved) <- i;
    (* A watch-set instance (D-0328) has one entry in [x]; its slots are sorted. *)
    let ks = t.ks_slots.(moved) in
    if Array.length ks > 0 then (
      let lo = ref 0 and hi = ref (Array.length ks - 1) in
      while !lo < !hi do
        let m = (!lo + !hi) lsr 1 in
        if ks.(m) < x then lo := m + 1 else hi := m
      done;
      if ks.(!lo) = x then t.ks_pos.(moved).(!lo) <- i))

(* ---------------------------------------------------- THE KEYED WATCH SET (D-0342)

   RULE. An instance packed with [inst_watch_keys] (under BAGUETTE_PB_WAKE=keyed, a learned
   PB row's group watch, lib/core/prop/pb.ml) hands the engine, with its watch set, the
   KEYS its advisor tests ([Propagator.watch_cells]): its own arrays of thresholds [hi] and
   [lo] by cell, and the cell of each slot's variable; its advisor's answer to a change of
   [x] is exactly [hi x < hi_arr.(c) || lo x >= lo_arr.(c)], the arrays read at the time of
   the ask. Such an instance sits in [kd_ids], not [dyn_ids], each entry beside its cell
   ([kd_cell]), and an ask of the entry is answered in the walk's loop from the two cells
   over the variable's domain read once per trail entry ([keyed_wants]), where [dyn_ids]
   calls the advisor's closure, which finds the variable in the row's index and reads the
   domain again. On nfc 18_3_5 under BAGUETTE_PB_WAKE=watch 480 M of 520 M asks were
   declined and the asks were 43 % of the run (D-0342 section 2).

   The engine keeps the instance's arrays, not copies of the thresholds: a copy would have to
   be written again at each of the instance's choices, an O(requirements) pass per run, which
   cost triangular n14 10 % more instructions than the asks it saved (D-0342 section 4). The
   arrays are read again only when the watch set changes, and a cell never changes for a
   variable, so after a run with the same slots nothing here moves.

   WHY THE SAME WAKES, IN THE SAME ORDER. Every slot asked is the slot [dyn_ids] would have
   asked (the same direction rule, "the wake index by direction"), every instance on it is
   visited, and each gets the advisor's own answer, read off the cells the advisor reads.
   The veto, the mask and the counters are [wants]'s (an answer [false] is counted as
   [advised]), and the woken ids go through the same [sort_desc_uniq] merge. So the woken
   set of every entry is the one [dyn_ids] gave, hence the same queue, the same trail, the
   same search and proof as BAGUETTE_PB_WAKE=watch, and the same [--stats] counters. What
   goes is the closure call, the index lookup and the domain read per ask. I-P7 is the
   advisor's, unchanged: a declined ask is one the advisor declines.

   THE UNIT ASK (D-0363). A failed key is then the instance's to answer ([wc_fail], which a
   counting row answers with its counter, D-0346). For the entry of a counting row's UNIT
   CELL (one term, [kd_coef] its coefficient, kept beside the entry when it is pushed) the
   engine first offers the ask to [Propagator.unit_decline] with the row's slot ([kc_slot])
   and the key array of the entry's side ([keyed_fail]): it declines from lib/core/prop/pb.ml's
   dense table exactly the asks [wc_fail] would decline without turning the row to a watch,
   writing the same counts, keys and undo record, and leaves every other ask to [wc_fail].
   So every answer is [wc_fail]'s, and what goes is the closure call and the row's record on
   most asks of a row over Booleans (qr72: 10 to 12 % of the cycles under the counting rows,
   D-0363 section 3). [remove] gives the row's slot back ([kc_remove]).

   Under BAGUETTE_DEBUG every keyed answer of the walk and the seed is compared with the
   advisor's ([check_key]), every declined one is recorded for [check_declined] like an
   advisor's, the slots of the directions an entry does not ask are recorded as
   [record_unasked] records [dyn_ids]', and after each run [sync_keyed] checks the
   positions and, for every variable of the scope, that the cells answer as the advisor. *)

let kd_push t x id cell coef slot keys kv =
  ensure_var t (x / 3);
  let len = t.kd_len.(x) in
  let a = t.kd_ids.(x) in
  if len >= Array.length a then (
    let m = max 4 (2 * len) in
    let grow b fill =
      let c = Array.make m fill in
      Array.blit b 0 c 0 len;
      c
    in
    t.kd_ids.(x) <- grow a 0;
    t.kd_cell.(x) <- grow t.kd_cell.(x) 0;
    t.kd_coef.(x) <- grow t.kd_coef.(x) 0;
    t.kd_slot.(x) <- grow t.kd_slot.(x) (-1);
    t.kcopy.Propagator.kc_v.(x) <- grow t.kcopy.Propagator.kc_v.(x) 0;
    t.kd_keys.(x) <-
      (let c = Array.make m [||] in
       Array.blit t.kd_keys.(x) 0 c 0 len;
       c));
  t.kd_ids.(x).(len) <- id;
  t.kd_cell.(x).(len) <- cell;
  t.kd_coef.(x).(len) <- coef;
  t.kd_slot.(x).(len) <- slot;
  t.kd_keys.(x).(len) <- keys;
  t.kcopy.Propagator.kc_v.(x).(len) <- kv;
  t.kd_len.(x) <- len + 1;
  len

(* Swap-remove the entry at [i] of keyed slot [x], its cell with it; the entry moved into [i]
   gets its position back in [kc_pos], at its cell and the slot's direction (D-0344). *)
let kd_remove t x i =
  let len = t.kd_len.(x) in
  let a = t.kd_ids.(x) in
  let moved = a.(len - 1) in
  a.(i) <- moved;
  let c = t.kd_cell.(x).(len - 1) in
  t.kd_cell.(x).(i) <- c;
  t.kd_coef.(x).(i) <- t.kd_coef.(x).(len - 1);
  t.kd_slot.(x).(i) <- t.kd_slot.(x).(len - 1);
  t.kd_keys.(x).(i) <- t.kd_keys.(x).(len - 1);
  t.kd_keys.(x).(len - 1) <- [||];
  (let v = t.kcopy.Propagator.kc_v.(x) in
   v.(i) <- v.(len - 1));
  t.kd_len.(x) <- len - 1;
  if i < len - 1 then t.kc_pos.(moved).((2 * c) + if x mod 3 = 2 then 1 else 0) <- i

(* BAGUETTE_PB_PARTIAL (D-0382, lib/core/prop/pb.ml "PARTIAL COUNTING"): after an ask of the
   entry at [i] of keyed slot [sl] (instance [id], cell [c]), whether its key on the slot's
   side is now the one no slot has ([min_int] for an upper slot, [max_int] for a lower one),
   and if so the entry removed in place, its position forgotten. The instance's arrays then
   say the cell has no slot on that side, which is what [sync_keyed] would make of it. *)
let drop_entry t sl i id c coef keys =
  let upper = sl mod 3 = 2 in
  let k =
    if coef <> 0 then Array.unsafe_get keys c
    else if upper then Array.unsafe_get t.ks_hi.(id) c
    else Array.unsafe_get t.ks_lo.(id) c
  in
  if (upper && k = min_int) || ((not upper) && k = max_int) then (
    kd_remove t sl i;
    t.kc_pos.(id).((2 * c) + if upper then 1 else 0) <- -1;
    true)
  else false

(* RESTING: a satisfied learned clause taken out of the wake index (M11-complexity-T17,
   D-0173). OFF by default: [Clause.Learned_clause] rests only when made with
   [~rest_satisfied:true], which the search passes under BAGUETTE_REST_SATISFIED=on
   ([Search.config.rest_satisfied], default [false]). D-0173 kept it behind that flag
   because it prunes the same but in another order, hence other trees and proofs.

   A self-watching instance whose [inst_watched] answers [(w, Propagator.rests)] says that
   the literal behind slot [w] is TRUE: [Clause.Learned_clause] does so when one of its
   two watched literals holds, i.e. the clause is SATISFIED, and then no change can make
   it prune and its advisor declines everything. That is allowed by I-P7, which lets an
   advisor decline a change only when a run would change nothing and not fail. It is
   indexed under [w] alone, so the falsification of its other literals no longer asks it.
   That ask, hundreds per trail entry on codes-cp's QR48, is what a satisfied clause cost
   once it had stopped running.

   Only a backtrack can make the literal untrue, and it does so only by popping the entry
   that established the bound holding it up: [lo x] for `x >= k` (slot [3x + 2], falsified
   by upper moves, made true by lower ones), [hi x] for `x <= k - 1` (slot [3x + 1]). So
   [rest_on] files the instance under the LEVEL of that bound's current support, which is
   at or above the level at which the literal first held (a later tightening can only move
   the support up), and [release_rests] marks every instance filed at a popped level dirty
   for the next [propagate]. Its run then finds the literal still true (it rests again, no
   change) or not, and goes back to its two watches, which [Clause.Learned_clause] left
   where they were when it began to rest. Releasing at the support's level and not at the
   first crossing's is conservative: an early release costs one run that changes nothing.

   Why the two watches it left are good again. The clause rested on [s] when a run found
   [s] true; the other watch [f] was then non-false, or falsified at the CURRENT level
   (the wake that brought the run), or the run was a seed of a clause [propagate] seeds
   anyway (rule (b), a newborn or young instance, re-seeded after any backtrack below its
   birth). In the first two cases [f]'s falsity, if any, is at a level at or above [s]'s,
   so the backtrack that pops [s]'s support pops it too, and both watches are non-false
   again: the two-watched-literal state of D-0104, the one MiniSat's satisfied clauses
   rely on. The third case is covered by rule (b) exactly as it is without resting. *)
let rest_on t store id (w : Propagator.watch) =
  let x = Propagator.watch_var w in
  let pos =
    match w mod 3 with
    | 2 -> Store.lo_support store x
    | 1 -> Store.hi_support store x
    | _ -> max (Store.lo_support store x) (Store.hi_support store x)
  in
  let lvl = Store.level_of_index store pos in
  let n = Array.length t.rest_levels in
  if lvl >= n then (
    let a = Array.make (max (lvl + 1) (2 * n)) [] in
    Array.blit t.rest_levels 0 a 0 n;
    t.rest_levels <- a);
  t.rest_levels.(lvl) <- id :: t.rest_levels.(lvl);
  Flags.set t.resting id true;
  if lvl > t.rest_top then t.rest_top <- lvl

(* Release every instance filed at level [from] or above: no longer filed, and seeded by
   this call ([mark] is [mark_dirty], or nothing when every slot is seeded anyway). A
   released instance stays RELEASING until it has run, and is seeded again by every call
   until then: a call that ends in a conflict before its slot drops its run, and nothing
   else would bring it back. *)
let release_rests t ~from mark =
  if t.released <> [] then
    t.released <-
      List.filter
        (fun id ->
          Flags.get t.releasing id
          &&
          (mark id;
           true))
        t.released;
  for l = t.rest_top downto max 0 from do
    List.iter
      (fun id ->
        (* Every id filed here is resting, except one [remove] took out since (D-0226),
           which is dropped: it will never run again. *)
        if Flags.get t.resting id then (
          Flags.set t.resting id false;
          Flags.set t.releasing id true;
          t.released <- id :: t.released;
          mark id))
      t.rest_levels.(l);
    t.rest_levels.(l) <- []
  done;
  if t.rest_top >= from then t.rest_top <- from - 1

(* Under BAGUETTE_DEBUG, after every run of a self-watching instance: the advisor must
   answer [false] for every variable of its scope it does not watch, which is the whole
   of what [inst_watched] claims and the whole of why [dyn_ids] may leave it out of
   those variables' wakes. *)
exception Bad_watch of string

let check_watched t (inst : Propagator.instance) store k1 k2 =
  let id = inst.Propagator.id in
  let a1 = k1 / 3 and a2 = k2 / 3 in
  if id >= 0 && id < Array.length t.scopes then
    Array.iter
      (fun x ->
        if x <> a1 && x <> a2 && inst.Propagator.inst_advise store (Var.of_int x) then
          raise
            (Bad_watch
               (Printf.sprintf
                  "M6-T22: propagator #%d %s reports watching variables %d and %d, but \
                   its advisor wants a wake on variable %d. [inst_watched] claims the \
                   advisor answers false off the watched variables, and Engine.dyn_ids \
                   relies on it."
                  id inst.Propagator.inst_name a1 a2 x)))
      t.scopes.(id)

let sync_watched t (inst : Propagator.instance) store
    (w : unit -> Propagator.watch * Propagator.watch) =
  let id = inst.Propagator.id in
  let a1, b2 = w () in
  let rests = b2 = Propagator.rests in
  let a2 = if rests then a1 else b2 in
  if t.released <> [] then Flags.set t.releasing id false;
  if rests && not (Flags.get t.resting id) then rest_on t store id a1;
  let o1 = t.wv1.(id) and o2 = t.wv2.(id) in
  if a1 <> o1 || a2 <> o2 then (
    let p1 = t.wp1.(id) and p2 = t.wp2.(id) in
    let gone x = x >= 0 && x <> a1 && x <> a2 in
    if gone o1 then dyn_remove t o1 p1;
    if o2 <> o1 && gone o2 then dyn_remove t o2 p2;
    (* A kept slot keeps its entry, wherever its old position recorded it. *)
    let fresh x = x <> o1 && x <> o2 in
    let pos_of x = if fresh x then dyn_push t x id else if x = o1 then p1 else p2 in
    let q1 = pos_of a1 in
    let q2 = if a2 = a1 then q1 else pos_of a2 in
    t.wv1.(id) <- a1;
    t.wv2.(id) <- a2;
    t.wp1.(id) <- q1;
    t.wp2.(id) <- q2);
  if Debug.enabled then (
    check_watched t inst store a1 a2;
    let at x p = p >= 0 && p < t.dyn_len.(x) && t.dyn_ids.(x).(p) = id in
    if not (at a1 t.wp1.(id) && at a2 t.wp2.(id)) then
      raise
        (Bad_watch
           (Printf.sprintf "M6-T22: the wake index lost propagator #%d %s's watch entries"
              id inst.Propagator.inst_name)))

(* The WATCH SET of an instance packed with [inst_watch_set] (D-0328), after each of its
   runs: its slots read back, sorted and made distinct, and merged with the ones it had
   (a slot it left loses its entry, a new one gets one, a kept one keeps its entry where
   it is). Under BAGUETTE_DEBUG, the claim (its advisor answers [false] off the watched
   variables) and the positions are checked, as [sync_watched] checks its two. *)
let sync_watch_set t (inst : Propagator.instance) store
    (w : unit -> Propagator.watch array) =
  let id = inst.Propagator.id in
  let raw = w () in
  if raw != t.ks_raw.(id) || Array.length raw = 0 then (
    t.ks_raw.(id) <- raw;
    (* The instance hands its slots SORTED and DISTINCT ([Propagator.inst_watch_set]); a
       sort here was half of a run on tpp (D-0328). Checked under BAGUETTE_DEBUG. *)
    let nw = raw in
    if Debug.enabled then
      Array.iteri
        (fun i x ->
          if i > 0 && x <= nw.(i - 1) then
            raise
              (Bad_watch
                 (Printf.sprintf
                    "D-0328: propagator #%d %s's watch set is not sorted and distinct" id
                    inst.Propagator.inst_name)))
        nw;
    let old = t.ks_slots.(id) and opos = t.ks_pos.(id) in
    let same =
      Array.length old = Array.length nw
      &&
      let r = ref true in
      Array.iteri (fun i s -> if s <> nw.(i) then r := false) old;
      !r
    in
    if not same then (
      let npos = Array.make (Array.length nw) (-1) in
      let i = ref 0 and j = ref 0 in
      let no = Array.length old and nn = Array.length nw in
      while !i < no || !j < nn do
        if !j >= nn || (!i < no && old.(!i) < nw.(!j)) then (
          dyn_remove t old.(!i) opos.(!i);
          incr i)
        else if !i >= no || nw.(!j) < old.(!i) then (
          npos.(!j) <- dyn_push t nw.(!j) id;
          incr j)
        else (
          npos.(!j) <- opos.(!i);
          incr i;
          incr j)
      done;
      t.ks_slots.(id) <- nw;
      t.ks_pos.(id) <- npos));
  let nw = t.ks_slots.(id) in
  if Debug.enabled then (
    if id >= 0 && id < Array.length t.scopes then
      Array.iter
        (fun x ->
          if
            (not (Array.exists (fun s -> s / 3 = x) nw))
            && inst.Propagator.inst_advise store (Var.of_int x)
          then
            raise
              (Bad_watch
                 (Printf.sprintf
                    "D-0328: propagator #%d %s reports a watch set without variable \
                     %d,                      but its advisor wants a wake on it"
                    id inst.Propagator.inst_name x)))
        t.scopes.(id);
    Array.iteri
      (fun k s ->
        let p = t.ks_pos.(id).(k) in
        if not (p >= 0 && p < t.dyn_len.(s) && t.dyn_ids.(s).(p) = id) then
          raise
            (Bad_watch
               (Printf.sprintf "D-0328: the wake index lost propagator #%d %s's watch set"
                  id inst.Propagator.inst_name)))
      nw)

(* [kc_fail]'s placeholder: a run wanted, nothing recorded (D-0346). *)
let fail_yes (_ : Store.t) (_ : int) (_ : Domain.t) = true

(* The keyed answer for instance [id] on a change of [v] over [v]'s domain [d], from the cell
   [c] of its entry: the advisor's question ([Propagator.inst_watch_keys]). *)
let[@inline] key_fails t (d : Domain.t) id c =
  d.Domain.hi < Array.unsafe_get (Array.unsafe_get t.ks_hi id) c
  || d.Domain.lo >= Array.unsafe_get (Array.unsafe_get t.ks_lo id) c

(* [key_fails] for a slot entry that keeps a unit cell's coefficient [coef] (D-0366): a unit
   cell has a term on one side only, and the other side's key is the empty one ([max_int] for
   [lo] when the term is positive, [min_int] for [hi] when it is negative: [count_resync],
   [mark_stale], [to_watch] and the choices write no other there), which no domain fails. So
   only the term's side is read: one key line an ask instead of two for a negative term. The
   answer is [key_fails]'s, which BAGUETTE_DEBUG checks against the advisor ([check_key]). *)
let[@inline] key_fails_k t (d : Domain.t) id c coef keys =
  if coef > 0 then d.Domain.hi < Array.unsafe_get keys c
  else if coef < 0 then d.Domain.lo >= Array.unsafe_get keys c
  else key_fails t d id c

(* [key_fails_k] for the entry of cell [c] whose key copy is [kv] (THE KEY COPY, D-0383): the
   key of the entry's own side ([upper]: its slot is [watch_hi], its key [ks_hi.(id).(c)]) is
   read off the copy, so an entry with a unit coefficient reads no line of its instance; one
   without reads the other side's key from the instance only when its own does not fail. The
   same disjunction as [key_fails], its two sides read in the other order on a lower slot;
   BAGUETTE_DEBUG checks the copy against the instance's key at every ask ([check_copy]). *)
let[@inline] key_fails_c t (d : Domain.t) id c coef upper kv =
  if upper then
    d.Domain.hi < kv
    || (coef = 0 && d.Domain.lo >= Array.unsafe_get (Array.unsafe_get t.ks_lo id) c)
  else
    d.Domain.lo >= kv
    || (coef = 0 && d.Domain.hi < Array.unsafe_get (Array.unsafe_get t.ks_hi id) c)

let check_copy t id c upper kv =
  let k = if upper then t.ks_hi.(id).(c) else t.ks_lo.(id).(c) in
  if k <> kv then
    raise
      (Bad_watch
         (Printf.sprintf
            "D-0383: propagator #%d %s's key copy of cell %d is %d, its key %d" id
            t.instances.(id).Propagator.inst_name c kv k))

(* Under BAGUETTE_DEBUG: the keyed answer is the advisor's (the contract of
   [Propagator.inst_watch_keys]). *)
let check_key t store id v yes =
  let a = t.instances.(id).Propagator.inst_advise store v in
  if a <> yes then
    raise
      (Bad_watch
         (Printf.sprintf
            "D-0342: propagator #%d %s's keys answer %b for a change of %s, its advisor \
             %b"
            id t.instances.(id).Propagator.inst_name yes (Store.name store v) a))

(* THE KEYED WATCH SET after each run of a keyed instance, BY DELTA (D-0344): the cells the
   run touched ([Propagator.watch_cells]'s [wc_take]) are brought to what the instance's
   arrays say, a cell's upper slot watched iff [wc_hi.(c) <> min_int], its lower one iff
   [wc_lo.(c) <> max_int], each entry added or removed in O(1) through [kc_pos]. It replaced
   the merge of the whole slot array each time the set changed (D-0342), which was the same
   set reached through a pass over all of it; the entries of a slot are in no particular
   order and every reader of [kd_ids] treats them as a set (the walk sorts the woken ids, the
   seed marks a heap), so the wakes, hence the search and the proof, are the same.
   BAGUETTE_DEBUG checks, for every cell, the entries against the arrays, and for every
   variable of the scope, the keyed answer against the advisor. *)
(* The coefficient a slot entry of cell [c] keeps ("THE UNIT ASK", D-0363): the unit cell's,
   on the side ([1] the upper slot, [-1] the lower) whose sign it has, else 0. *)
let unit_coef unit c side =
  if Array.length unit = 0 then 0
  else
    let u = unit.(c) in
    if (side > 0 && u > 0) || (side < 0 && u < 0) then u else 0

let sync_keyed t (inst : Propagator.instance) store (_ : unit -> Propagator.watch array)
    (wk : unit -> Propagator.watch_cells) =
  let id = inst.Propagator.id in
  let wc = wk () in
  let var = wc.Propagator.wc_var
  and hi = wc.Propagator.wc_hi
  and lo = wc.Propagator.wc_lo in
  let n = Array.length var in
  if Array.length t.kc_pos.(id) <> 2 * n then (
    (* the instance's cells are fixed from its first run on; nothing is watched before. The
       instance writes its keys through to the copies of its entries from now on (D-0383) *)
    t.kc_pos.(id) <- Array.make (2 * n) (-1);
    t.kc_var.(id) <- var;
    wc.Propagator.wc_bind t.kcopy t.kc_pos.(id));
  (* a unit entry keeps its key array and slot beside it (D-0366): brought to new ones if the
     instance changed either (a counting row never does after its first run) *)
  if
    (t.ks_hi.(id) != hi || t.ks_lo.(id) != lo || t.kc_slot.(id) <> wc.Propagator.wc_slot)
    && Array.length t.kc_pos.(id) = 2 * n
  then
    for c = 0 to n - 1 do
      List.iter
        (fun (p, sl, keys) ->
          if p >= 0 then (
            t.kd_keys.(sl).(p) <- (if t.kd_coef.(sl).(p) <> 0 then keys else [||]);
            t.kcopy.Propagator.kc_v.(sl).(p) <- keys.(c);
            t.kd_slot.(sl).(p) <- wc.Propagator.wc_slot))
        [
          (t.kc_pos.(id).((2 * c) + 1), (3 * var.(c)) + 2, hi);
          (t.kc_pos.(id).(2 * c), (3 * var.(c)) + 1, lo);
        ]
    done;
  t.ks_hi.(id) <- hi;
  t.ks_lo.(id) <- lo;
  t.kc_fail.(id) <- wc.Propagator.wc_fail;
  t.kc_full.(id) <- wc.Propagator.wc_full;
  t.kc_slot.(id) <- wc.Propagator.wc_slot;
  t.kc_remove.(id) <- wc.Propagator.wc_remove;
  let pos = t.kc_pos.(id) in
  let unit = wc.Propagator.wc_unit in
  wc.Propagator.wc_take (fun c ->
      let x = Array.unsafe_get var c in
      let ph = (2 * c) + 1 and pl = 2 * c in
      if Array.unsafe_get hi c <> min_int then (
        if pos.(ph) < 0 then
          let coef = unit_coef unit c 1 in
          pos.(ph) <-
            kd_push t
              ((3 * x) + 2)
              id c coef wc.Propagator.wc_slot
              (if coef <> 0 then hi else [||])
              (Array.unsafe_get hi c))
      else if pos.(ph) >= 0 then (
        kd_remove t ((3 * x) + 2) pos.(ph);
        pos.(ph) <- -1);
      if Array.unsafe_get lo c <> max_int then (
        if pos.(pl) < 0 then
          let coef = unit_coef unit c (-1) in
          pos.(pl) <-
            kd_push t
              ((3 * x) + 1)
              id c coef wc.Propagator.wc_slot
              (if coef <> 0 then lo else [||])
              (Array.unsafe_get lo c))
      else if pos.(pl) >= 0 then (
        kd_remove t ((3 * x) + 1) pos.(pl);
        pos.(pl) <- -1));
  if Debug.enabled then (
    for c = 0 to n - 1 do
      let x = var.(c) in
      List.iter
        (fun (want, p, sl) ->
          if
            want <> (p >= 0)
            || p >= 0
               && not
                    (p < t.kd_len.(sl)
                    && t.kd_ids.(sl).(p) = id
                    && t.kd_cell.(sl).(p) = c
                    && t.kd_coef.(sl).(p)
                       = unit_coef unit c (if sl mod 3 = 2 then 1 else -1)
                    && (t.kcopy.Propagator.kc_v.(sl).(p)
                       = if sl mod 3 = 2 then hi.(c) else lo.(c))
                    && (t.kd_coef.(sl).(p) = 0
                       || t.kd_slot.(sl).(p) = wc.Propagator.wc_slot
                          && t.kd_keys.(sl).(p) == if sl mod 3 = 2 then hi else lo))
          then
            raise
              (Bad_watch
                 (Printf.sprintf
                    "D-0344: the keyed index lost propagator #%d %s's cell %d (slot %d)"
                    id inst.Propagator.inst_name c sl)))
        [
          (hi.(c) <> min_int, pos.((2 * c) + 1), (3 * x) + 2);
          (lo.(c) <> max_int, pos.(2 * c), (3 * x) + 1);
        ]
    done;
    if id >= 0 && id < Array.length t.scopes then
      Array.iter
        (fun x ->
          let yes = ref false in
          for c = 0 to n - 1 do
            if var.(c) = x && (pos.(2 * c) >= 0 || pos.((2 * c) + 1) >= 0) then
              if key_fails t (Store.get store (Var.of_int x)) id c then yes := true
          done;
          check_key t store id (Var.of_int x) !yes)
        t.scopes.(id))

(* KEYS MOVED BY AN ASK (D-0353, BAGUETTE_PB_HYBRID). An instance may change its keys inside
   its [wc_fail] ([Propagator.keys_moved]): a watched learned row replaces a failed watch, or
   turns to counting. The walk (or the seed) is iterating a slot when that happens, so its
   slots are brought to the new keys only at the END of the walk or the seed ([sync_moved],
   [sync_keyed] over its touched cells), before anything runs. In between nothing is missed:
   a key it dropped already reads [min_int] / [max_int] in its own arrays, which the walk
   reads at every ask, so the slot entry left behind never fails; a key it added was chosen
   over the current domains, which do not move during the walk, so no entry of this walk
   fails it; and no entry is pushed before the sync. *)
let key_moved t id =
  Propagator.keys_moved := false;
  t.kmoved <- id :: t.kmoved

let sync_moved t store =
  let ids = t.kmoved in
  t.kmoved <- [];
  List.iter
    (fun id ->
      let inst = t.instances.(id) in
      match (inst.Propagator.inst_watch_set, inst.Propagator.inst_watch_keys) with
      | Some ws, Some wk -> sync_keyed t inst store ws wk
      | _ -> ())
    ids

(* The instance as [t.instances] holds it: a self-watching one with its [run] wrapped so
   the index follows every run of it. *)
let indexed t (inst : Propagator.instance) =
  (* The scope is kept ONCE, in [scopes] (sorted, deduplicated: every reader treats it as
     a set), and the stored instance drops its [inst_vars] list, three words per variable
     beside the array's one (M21-memory-T3, D-0273). [create] and [add] read the list
     before this ([scope_of], [index_static], [honours_claim]); after it, [scope] answers
     for the engine and [Analysis] asks [scope]. *)
  let inst = { inst with Propagator.inst_vars = [] } in
  match (inst.Propagator.inst_watched, inst.Propagator.inst_watch_set) with
  | None, None -> inst
  | None, Some ws when Option.is_some inst.Propagator.inst_watch_keys ->
      let wk = Option.get inst.Propagator.inst_watch_keys in
      let run = inst.Propagator.run in
      {
        inst with
        Propagator.run =
          (fun store ->
            let r = run store in
            sync_keyed t inst store ws wk;
            r);
      }
  | None, Some ws ->
      let run = inst.Propagator.run in
      {
        inst with
        Propagator.run =
          (fun store ->
            let r = run store in
            sync_watch_set t inst store ws;
            r);
      }
  | Some w, _ ->
      let run = inst.Propagator.run in
      {
        inst with
        Propagator.run =
          (fun store ->
            let r = run store in
            sync_watched t inst store w;
            r);
      }

(* Register a NON-self-watching instance in [wake_static], once per distinct variable,
   appending (the list it replaced was prepended to, as [watchers_of]'s is, and is walked from
   its last cell down: the same order). *)
let index_static t (inst : Propagator.instance) =
  if
    Option.is_none inst.Propagator.inst_watched
    && Option.is_none inst.Propagator.inst_watch_set
  then
    List.iter
      (fun x ->
        ensure_var t x;
        let a = t.wake_static.(x) and len = t.wake_len.(x) in
        let a =
          if len < Array.length a then a
          else
            let b = Array.make (max 4 (2 * len)) 0 in
            Array.blit a 0 b 0 len;
            t.wake_static.(x) <- b;
            b
        in
        a.(len) <- inst.Propagator.id;
        t.wake_len.(x) <- len + 1)
      (List.sort_uniq Int.compare (List.map Var.to_int inst.Propagator.inst_vars))

(* THE SELF-WAKE VETO, and the aliased-scope rule that guards it (M2-T6, D-0094).

   RULE. An instance whose idempotence claim is honoured is not re-woken by the trail
   entries its own run pushed. Without the veto every watcher of a variable a run moved
   is woken, the runner included, so every effectful run of an idempotent propagator is
   followed by one that cannot possibly do anything. GCS does not re-wake a propagator
   from its own changes when it has claimed idempotence, and that is the first of its two
   guards this copies.

   A claim ([Propagator.inst_idempotent]) is HONOURED only when the instance's scope
   names no variable twice. That is GCS's second guard -- it downgrades claims from
   aliased scopes at install time -- and it is not decoration: an idempotence argument
   is an argument over distinct variables ([linear.ml]'s is: "tightening hi(x_i) never
   moves lo(x_i)"), and once one variable stands in two places, moving it through one
   occurrence changes what the other occurrence reads. Then the very run the veto would
   skip is the one with something left to say. [inst_vars] is the scope as the instance
   reports it; a duplicate there is the alias. [Compile] merges duplicate linear terms,
   so a compiled model reaches this only through a family that keeps them, but the rule
   is checked here, per instance, and not assumed of the front end.

   A claim that is honoured but WRONG loses pruning silently -- the answer can still be
   right and the proof still verifies, since every line written was derived correctly --
   so it ships with [check_claim] below, in the same commit, under BAGUETTE_DEBUG. The
   claim itself is made at the packing site ([Propagator.pack ~idempotent:true], from
   lib/flatzinc/compile.ml's [pack_linear], [pack_arith_row] and a few others), not
   looked up by name (D-0098). *)
let has_alias (vars : Var.t list) =
  let sorted = List.sort Var.compare vars in
  let rec dup = function
    | a :: (b :: _ as rest) -> Var.compare a b = 0 || dup rest
    | _ -> false
  in
  dup sorted

let honours_claim (inst : Propagator.instance) =
  inst.Propagator.inst_idempotent && not (has_alias inst.Propagator.inst_vars)

let create ?(trigger = default_trigger) (instances : Propagator.instance list) : t =
  let max_id =
    List.fold_left
      (fun m (i : Propagator.instance) -> max m i.Propagator.id)
      (-1) instances
  in
  let triggers = Array.make (max (List.length instances) (max_id + 1)) wake_on_any in
  List.iter
    (fun (inst : Propagator.instance) ->
      if inst.Propagator.id >= 0 then triggers.(inst.Propagator.id) <- trigger inst)
    instances;
  let veto = Flags.make (Array.length triggers) in
  List.iter
    (fun (inst : Propagator.instance) ->
      if inst.Propagator.id >= 0 then
        Flags.set veto inst.Propagator.id (honours_claim inst))
    instances;
  let scopes = Array.make (Array.length triggers) [||] in
  List.iter
    (fun (inst : Propagator.instance) ->
      if inst.Propagator.id >= 0 then scopes.(inst.Propagator.id) <- scope_of inst)
    instances;
  let cls = Bytes.make (Array.length triggers) (Char.chr 0) in
  List.iter
    (fun (inst : Propagator.instance) ->
      let id = inst.Propagator.id in
      if id >= 0 then Bytes.set cls id (class_byte inst ~scope:scopes.(id)))
    instances;
  let t =
    {
      instances = Array.of_list instances;
      run_fn =
        Array.of_list
          (List.map (fun (i : Propagator.instance) -> i.Propagator.run) instances);
      adv_fn =
        Array.of_list
          (List.map (fun (i : Propagator.instance) -> i.Propagator.inst_advise) instances);
      ids_dense =
        List.for_all2
          (fun (i : Propagator.instance) k -> i.Propagator.id = k)
          instances
          (List.init (List.length instances) Fun.id);
      fifo = Ring.create ();
      fifo_busy = false;
      count = List.length instances;
      triggers;
      trig_bits =
        Bytes.init (Array.length triggers) (fun i -> Char.chr (trig_byte triggers.(i)));
      ctr = counters_create ();
      runs_by_id = Array.make (Array.length triggers) 0;
      eff_by_id = Array.make (Array.length triggers) 0;
      veto;
      born = Array.make (Array.length triggers) unborn;
      epoch = 0;
      fixpoints = [];
      seen = None;
      incremental = true;
      poll_left = default_poll_runs;
      scopes;
      wake_static = [||];
      wake_len = [||];
      attr_ok = [||];
      moved = Bytes.empty;
      dyn_ids = [||];
      dyn_len = [||];
      wv1 = Array.make (Array.length triggers) (-1);
      wv2 = Array.make (Array.length triggers) (-1);
      wp1 = Array.make (Array.length triggers) (-1);
      wp2 = Array.make (Array.length triggers) (-1);
      ks_slots = Array.make (Array.length triggers) [||];
      ks_pos = Array.make (Array.length triggers) [||];
      ks_raw = Array.make (Array.length triggers) [||];
      ks_hi = Array.make (Array.length triggers) [||];
      ks_lo = Array.make (Array.length triggers) [||];
      kc_pos = Array.make (Array.length triggers) [||];
      kc_var = Array.make (Array.length triggers) [||];
      kc_fail = Array.make (Array.length triggers) fail_yes;
      kc_full = Array.make (Array.length triggers) ignore;
      kc_slot = Array.make (Array.length triggers) (-1);
      kc_remove = Array.make (Array.length triggers) ignore;
      keyed = Flags.make (Array.length triggers);
      kd_ids = [||];
      kd_cell = [||];
      kd_coef = [||];
      kd_slot = [||];
      kd_keys = [||];
      kcopy = { Propagator.kc_v = [||] };
      kd_len = [||];
      births = [];
      newborns = List.rev_map (fun (i : Propagator.instance) -> i.Propagator.id) instances;
      heap = Array.make (Array.length triggers) 0;
      heap_len = 0;
      dirty = Array.make (Array.length triggers) false;
      in_queue = Array.make (Array.length triggers) false;
      resting = Flags.make (Array.length triggers);
      rest_levels = [||];
      rest_top = -1;
      releasing = Flags.make (Array.length triggers);
      released = [];
      removed = Flags.make (Array.length triggers);
      kmoved = [];
      pending = [];
      priority = priority_default;
      class_queue = class_queue_default;
      cls;
      declined = [];
    }
  in
  (* The per-variable tables sized ONCE, to the largest variable any scope names, and
     each variable's wake list trimmed to its length after the walk below
     (M21-memory-T3, D-0273). Grown on demand by doubling, as [ensure_var] and
     [index_static] do, they ended up to twice the variables (nine words each:
     [wake_static], [wake_len], [attr_ok], three [dyn_ids] and three [dyn_len]) and a
     variable read by one instance held a list of four. Only the capacity changes: every
     reader stops at [wake_len] and at the variable count it was given, and [add] grows a
     trimmed list again by doubling. *)
  let top = Array.fold_left (fun m s -> Array.fold_left max m s) (-1) scopes in
  if top >= 0 then ensure_var t top;
  (* The wake index, in [instances] order. *)
  Array.iteri
    (fun i inst ->
      index_static t inst;
      if inst.Propagator.id >= 0 then
        Flags.set t.keyed inst.Propagator.id
          (Option.is_some inst.Propagator.inst_watch_keys);
      set_slot t i (indexed t inst))
    t.instances;
  Array.iteri
    (fun x a ->
      let len = t.wake_len.(x) in
      if len < Array.length a then t.wake_static.(x) <- Array.sub a 0 len)
    t.wake_static;
  t

let set_incremental t b = t.incremental <- b
let set_priority t b = t.priority <- b

(* The tests' door to [two] (D-0287): [set_two t true] is BAGUETTE_PRIORITY=two. *)
let set_two t b =
  t.priority <- b;
  t.class_queue <- (if b then two_map else classes_map)

let priority t = t.priority
let cost_class_of t id = Char.code (Bytes.get t.cls id)
let n_instances t = t.count

(* The instances, in id order, without the [vacant] tail. *)
let iter_instances t f =
  for i = 0 to t.count - 1 do
    f t.instances.(i)
  done

let counters t = t.ctr

(* For measurement (M6-T20): [name, instances, runs, effectful runs] per propagator
   family, most runs first; ties by name so the table is deterministic. *)
let family_table t =
  let tbl = Hashtbl.create 16 in
  iter_instances t (fun (inst : Propagator.instance) ->
      let id = inst.Propagator.id in
      let r = if id < Array.length t.runs_by_id then t.runs_by_id.(id) else 0 in
      let e = if id < Array.length t.eff_by_id then t.eff_by_id.(id) else 0 in
      let n, r0, e0 =
        try Hashtbl.find tbl inst.Propagator.inst_name with Not_found -> (0, 0, 0)
      in
      Hashtbl.replace tbl inst.Propagator.inst_name (n + 1, r0 + r, e0 + e));
  let rows = Hashtbl.fold (fun name (n, r, e) acc -> (name, n, r, e) :: acc) tbl [] in
  List.sort
    (fun (na, _, ra, _) (nb, _, rb, _) ->
      if ra <> rb then compare rb ra else compare na nb)
    rows

(* For measurement (D-0283, BAGUETTE_DIAG=1): [instances, runs, effectful runs] per cost
   class, indexed by [Propagator.cost_rank], read off the counters [family_table] reads and
   the class byte [create]/[add] file for every instance whatever BAGUETTE_PRIORITY says.
   Computed once, when asked; the run loop is not touched. *)
let class_table t =
  let a = Array.make Propagator.n_cost_classes (0, 0, 0) in
  iter_instances t (fun (inst : Propagator.instance) ->
      let id = inst.Propagator.id in
      if id >= 0 && id < Bytes.length t.cls then
        let c = cost_class_of t id in
        let r = if id < Array.length t.runs_by_id then t.runs_by_id.(id) else 0 in
        let e = if id < Array.length t.eff_by_id then t.eff_by_id.(id) else 0 in
        let n, r0, e0 = a.(c) in
        a.(c) <- (n + 1, r0 + r, e0 + e));
  a

let bump_by_id t id ~eff =
  let n = Array.length t.runs_by_id in
  if id >= n then (
    let m = max (id + 1) (2 * n) in
    let grow a = Array.append a (Array.make (m - n) 0) in
    t.runs_by_id <- grow t.runs_by_id;
    t.eff_by_id <- grow t.eff_by_id);
  t.runs_by_id.(id) <- t.runs_by_id.(id) + 1;
  if eff then t.eff_by_id.(id) <- t.eff_by_id.(id) + 1

(* Whether instance [id]'s idempotence claim is honoured by this engine. *)
let vetoes_self t id = id >= 0 && id < Bytes.length t.veto && Flags.get t.veto id

(* ------------------------------------------------- registering a LEARNED constraint *)

(* The id the next [add] will demand, which is also the id [Propagator.pack] must be
   given. Exposed rather than left to the caller to compute from [n_instances], because
   the two are the same number only because [add] keeps them so, and a caller that
   derived it for itself would silently stop agreeing the day that stops being true. *)
let next_id t = t.count

(* ------------------------------------------ REMOVING an instance (M21-memory-T3, D-0226)

   [remove t id] takes instance [id] out of this engine, so that a learned constraint the
   database evicts frees its memory. Called by the learned database ([Retention], the
   single owner of a learned constraint's lifetime) through the function [add] hands to
   [inst_attach].

   - its slot gets a [tombstone]: the same id and name (so [family_table] counts what it
     counted), no variable, a [run] that is [Fixpoint] and an advisor that is [false]. The
     record [add] stored, and with it every closure over the propagator, is unreachable
     from here;
   - a self-watching instance leaves the watched-literal index at once ([dyn_remove], the
     same two-slot removal [sync_watched] makes) and leaves the resting levels by its
     [resting] flag ([release_rests] drops an id whose flag is down);
   - every instance leaves [wake_static] and [scopes] at the next [propagate]
     ([pending], [purge]): one filter per variable for all the ids removed since, which is
     what a reduction evicting hundreds of rows over the same ladders needs;
   - the newborn rule refuses it ([mark_born]) and no wake list or resting level names it,
     so no seed, wake, release or newborn rule runs it again. A FULL seed (every slot,
     after a backtrack below every recorded fixpoint) still steps on the slot and runs the
     tombstone, which does nothing.

   Why it exists. Before D-0226 an instance, once added, stayed in this engine for good:
   its slot held the record and its closures, and its id sat in the wake lists of every
   variable of its scope. [Retention.gate] could switch a learned constraint off (its run
   became [Fixpoint], its advisor [false]), but the engine kept the switched-off instance
   and, through its closures, the whole propagator, so an eviction freed no byte (D-0221
   section 5, the measurement of the retention default: 109.7 M live words with and
   without 455 evictions on mapping mesh3x3_2).

   Why the search cannot see it. [remove] is called between two [propagate] calls (by the
   database's reduction, at a conflict), on an instance whose [run] is already
   [Fixpoint] and whose advisor already answers [false]: the gate turned both off first.
   Such an instance pushes no trail entry and conflicts never, so every run it would have
   made, and every wake it would have been asked about, changed nothing; what goes is
   exactly those runs and asks, i.e. WORK counters (runs, seeded, wakes, advised), never a
   trail entry or a proof line. The trail entries it made earlier are gone too: the
   database removes only an instance no entry on the trail names ([Retention]'s locked
   rule), and [Analysis] and [Pb_analysis] reach an instance only through such an entry or
   through the last conflict, which is locked as well. *)

let tombstone (inst : Propagator.instance) : Propagator.instance =
  {
    vacant with
    Propagator.id = inst.Propagator.id;
    inst_name = inst.Propagator.inst_name;
    inst_advise = (fun _ _ -> false);
  }

let remove t id =
  if id < 0 || id >= t.count || Flags.get t.removed id then
    invalid_arg
      (Printf.sprintf
         "Engine.remove: #%d is not an instance of this engine (count %d) or was removed \
          already; an instance leaves once (D-0226)"
         id t.count);
  Flags.set t.removed id true;
  set_slot t id (tombstone t.instances.(id));
  let o1 = t.wv1.(id) and o2 = t.wv2.(id) in
  if o1 >= 0 then dyn_remove t o1 t.wp1.(id);
  if o2 >= 0 && o2 <> o1 then dyn_remove t o2 t.wp2.(id);
  t.wv1.(id) <- -1;
  t.wv2.(id) <- -1;
  t.wp1.(id) <- -1;
  t.wp2.(id) <- -1;
  (let ks = t.ks_slots.(id) and kp = t.ks_pos.(id) in
   if Flags.get t.keyed id then (
     let pos = t.kc_pos.(id) and var = t.kc_var.(id) in
     for c = 0 to Array.length var - 1 do
       if pos.(2 * c) >= 0 then kd_remove t ((3 * var.(c)) + 1) pos.(2 * c);
       if pos.((2 * c) + 1) >= 0 then kd_remove t ((3 * var.(c)) + 2) pos.((2 * c) + 1)
     done;
     (* the instance holds this array to write its keys through (D-0383): no entry left *)
     Array.fill pos 0 (Array.length pos) (-1);
     t.kc_pos.(id) <- [||];
     t.kc_var.(id) <- [||];
     t.kc_fail.(id) <- fail_yes;
     t.kc_full.(id) <- ignore;
     t.kc_remove.(id) ();
     t.kc_slot.(id) <- -1;
     t.kc_remove.(id) <- ignore)
   else Array.iteri (fun k s -> dyn_remove t s kp.(k)) ks;
   t.ks_slots.(id) <- [||];
   t.ks_pos.(id) <- [||];
   t.ks_raw.(id) <- [||];
   t.ks_hi.(id) <- [||];
   t.ks_lo.(id) <- [||]);
  Flags.set t.resting id false;
  Flags.set t.releasing id false;
  t.pending <- id :: t.pending

let removed t id = id >= 0 && id < t.count && Flags.get t.removed id

(* The wake lists of every variable a [pending] id named, filtered once. Order inside a
   list is kept ([List.filter]), so the walks wake the remaining ids in the order they
   did. *)
let purge t =
  let vars = Hashtbl.create 64 in
  List.iter
    (fun id ->
      Array.iter (fun x -> Hashtbl.replace vars x ()) t.scopes.(id);
      t.scopes.(id) <- [||])
    t.pending;
  t.pending <- [];
  let keep id = not (Flags.get t.removed id) in
  Hashtbl.iter
    (fun x () ->
      if x < Array.length t.attr_ok then t.attr_ok.(x) <- -1;
      if x < Array.length t.wake_static then (
        (* In place, keeping the order, as [List.filter] did. *)
        let a = t.wake_static.(x)
        and m = ref 0 in
        for k = 0 to t.wake_len.(x) - 1 do
          if keep a.(k) then (
            a.(!m) <- a.(k);
            incr m)
        done;
        t.wake_len.(x) <- !m))
    vars

(* Register one more propagator instance, AFTER [create]: how a learned constraint joins
   the engine. This is the engine's half of M2-L1 ("instantiate a learned constraint as a
   Linear instance registered with the engine"), the task that gave learned constraints
   their PB type and runtime instance (lib/core/learned.ml).

   Three things this has to get right, each of which is an existing invariant of this
   file rather than a new rule:

   1. [propagate] indexes [t.instances] BY ID ([t.instances.(id)]) and bounds its queue
      by [n_instances], so an instance's id must equal its position. [create] gets that
      by construction from a list built in order; here it is checked, loudly, because a
      learned instance's id comes from a caller and a wrong one would silently make
      [propagate] run the wrong propagator -- which is a wrong pruning attributed to the
      right constraint, the exact shape I-T4 exists to catch.
   2. The instance's scope ([scopes], built from [inst_vars] like the watcher table) is
      the ONLY thing that tells [check_attribution] an instance is allowed to prune a
      variable (its second arm). A learned row over variables this engine has never seen
      is therefore registered against those variables here, in [scopes], or its every
      pruning is a mis-attribution.
   3. [triggers] is indexed by id too and is sized at [create]; it grows here. The
      default for an id with no entry is [wake_on_any], so a short array is never
      *unsound* -- it just wakes more than it must -- but it would make a learned
      instance's trigger unreachable, which is a silent loss of the trigger mask.

   The id-indexed arrays grow by doubling and [count] says which instances exist, so an
   [add] is amortised O(1). Until M6-T22 each [add] copied every id-indexed array, O(n)
   per learned constraint, on the argument that learning is bounded by conflicts; D-0138
   measured what that costs when there is a conflict at every other node and n is the
   learned database: six arrays of n words in the major heap per conflict, and the marking
   they feed. *)
let add ?(trigger = default_trigger) (t : t) (inst : Propagator.instance) =
  let expected = next_id t in
  if inst.Propagator.id <> expected then
    invalid_arg
      (Printf.sprintf
         "Engine.add: instance %s was packed with id #%d, but this engine's next id \
          is           #%d. Engine.propagate indexes its instance array BY ID, so the \
          two must           agree; pack with Engine.next_id."
         inst.Propagator.inst_name inst.Propagator.id expected);
  let id = inst.Propagator.id in
  t.instances <- room t.instances id vacant;
  t.run_fn <- room t.run_fn id vacant.Propagator.run;
  t.adv_fn <- room t.adv_fn id vacant.Propagator.inst_advise;
  t.count <- id + 1;
  t.wv1 <- room t.wv1 id (-1);
  t.wv2 <- room t.wv2 id (-1);
  t.wp1 <- room t.wp1 id (-1);
  t.wp2 <- room t.wp2 id (-1);
  t.ks_slots <- room t.ks_slots id [||];
  t.ks_pos <- room t.ks_pos id [||];
  t.ks_raw <- room t.ks_raw id [||];
  t.ks_hi <- room t.ks_hi id [||];
  t.ks_lo <- room t.ks_lo id [||];
  t.kc_pos <- room t.kc_pos id [||];
  t.kc_var <- room t.kc_var id [||];
  t.kc_fail <- room t.kc_fail id fail_yes;
  t.kc_full <- room t.kc_full id ignore;
  t.kc_slot <- room t.kc_slot id (-1);
  t.kc_remove <- room t.kc_remove id ignore;
  t.keyed <- Flags.room t.keyed id;
  Flags.set t.keyed id (Option.is_some inst.Propagator.inst_watch_keys);
  t.dirty <- room t.dirty id false;
  t.in_queue <- room t.in_queue id false;
  t.resting <- Flags.room t.resting id;
  t.releasing <- Flags.room t.releasing id;
  t.removed <- Flags.room t.removed id;
  index_static t inst;
  set_slot t id (indexed t inst);
  let scope = scope_of inst in
  t.triggers <- room t.triggers id wake_on_any;
  t.triggers.(id) <- trigger inst;
  t.trig_bits <- bits_room t.trig_bits (Array.length t.triggers);
  Bytes.set t.trig_bits id (Char.chr (trig_byte t.triggers.(id)));
  t.veto <- Flags.room t.veto id;
  Flags.set t.veto id (honours_claim inst);
  t.scopes <- room t.scopes id [||];
  t.scopes.(id) <- scope;
  t.cls <- class_room t.cls (Array.length t.triggers);
  Bytes.set t.cls id (class_byte inst ~scope);
  (* A new instance has never run, so it is at its fixpoint at no state: it is
     seeded by the next [propagate] whatever else changed, and after any later backjump
     to a fixpoint older than the one it is born at. *)
  t.born <- room t.born id unborn;
  t.born.(id) <- unborn;
  t.newborns <- id :: t.newborns;
  t.heap <- room t.heap id 0;
  (* The instance is told how to leave ([remove], D-0226). Every instance but a gated
     learned one drops the function ([Propagator.attach_never]). *)
  inst.Propagator.inst_attach (fun () -> remove t id)

(* The variables an instance watches, or [None] if this engine has no such instance.

   The shape [Analysis.analyse] wants (the implication graph of conflict analysis, M2-L2),
   and it is here rather than reconstructed by the caller because [t.instances] is indexed
   by id and only [add] keeps it so. A caller that built this from its own list of
   instances would stop agreeing with the engine the moment a learned constraint was
   registered. *)
let scope t id =
  if id < 0 || id >= t.count then None
  else if Flags.get t.removed id then Some [||]
  else Some t.scopes.(id)

(* The PB row instance [id] is, or [None] when it does not expose one (for PB conflict
   analysis, M2-L6). The same shape as [scope] and for the same reason --
   lib/core/pb_analysis.ml is shown the engine through two narrow functions rather than
   being handed the instance array. *)
let row_of t store ?query id =
  if id >= 0 && id < t.count then (
    (* D-0321: a family with several rows ([Cumulative], one per time point) answers a
       QUERY naming the pruning; asked without one it has no single row to give. *)
    let inst = t.instances.(id) in
    let r =
      match (inst.Propagator.inst_row_at, query) with
      | Some f, Some q -> f store q
      | Some _, None -> None
      | None, _ -> inst.Propagator.inst_row store
    in
    (* --time-limit after the row is built (D-0305, the shared rule of
       lib/proof/deadline.ml): an instance builds its row in one call, one term per rung
       of each variable's DECLARED domain, 22.5 M terms and over a second for the
       objective row of 2014 liner-sf tp7_0. PB analysis, the only caller, has written
       nothing when it asks for a row, and already lets a [Deadline.Stop] through from
       its own literal lookups (D-0299), so the stop asked here, weighted by the terms
       just built, leaves as that one does (`at=analysis`) before the row is sorted and
       combined. *)
    (match r with
    | Some row -> Baguette_proof.Deadline.poll (List.length row.Propagator.r_terms)
    | None -> ());
    r)
  else None

(* Whether instance [id] answers its PB row per query ([Propagator.inst_row_at]: a row that
   depends on the pruning, all_different's, gcc's, cumulative's), for the clause check of
   the single PB analysis (D-0350); [false] for an id this engine does not know. *)
let row_per_query t id =
  id >= 0 && id < t.count && Option.is_some t.instances.(id).Propagator.inst_row_at

(* The builtin name instance [id] was packed under, for a diagnostic that has to say
   WHICH propagator family declined to expose a row. "<unknown>" rather than a raise: a
   fallback reason nobody can read is a counter with no diagnosis behind it, but it is
   still only a message. *)
let name_of t id =
  if id >= 0 && id < t.count then t.instances.(id).Propagator.inst_name else "<unknown>"

(* Under BAGUETTE_MEMO_STATS, the explanation statistics name the propagator that built
   each explanation by its instance's name (M11-complexity-T15). *)
let install_names t = if Explanation.stats_on then Explanation.producer_name := name_of t

let trigger_of t id =
  if id >= 0 && id < Array.length t.triggers then t.triggers.(id) else wake_on_any

(* The advisor's answer for instance [id] on a change of [v], or [true] for an id this
   engine does not know (the safe answer, as for the trigger). The advisor was M6-T20's
   answer to the cost of learned clauses (D-0104: two watched literals, answered in O(1)
   before the wake is queued). Under BAGUETTE_DEBUG a [false] is CHECKED: the instance is
   run and must prune nothing and not fail, which is I-P7 read literally -- once the walk
   is over and only if nothing else woke it ([check_declined], D-0142 section 1). *)
exception Not_at_fixpoint of string

let check_advise (inst : Propagator.instance) (store : Store.t) v =
  let before = Store.trail_length store in
  let fail what =
    raise
      (Not_at_fixpoint
         (Printf.sprintf
            "I-P7: propagator #%d %s declined the wake for a change of %s, but a run %s"
            inst.Propagator.id inst.Propagator.inst_name (Store.name store v) what))
  in
  match inst.Propagator.run store with
  | Propagator.Conflict _ -> fail "FAILED"
  | Propagator.Fixpoint ->
      if Store.trail_length store > before then
        fail (Printf.sprintf "pruned %d entr(y/ies)" (Store.trail_length store - before))

let[@inline] advises t store id v =
  if id < 0 || id >= t.count then true
  else
    let ask = Array.unsafe_get t.adv_fn id in
    if Debug.enabled then check_dense t id;
    (* [adv_fn.(id)] is [t.instances.(id)]'s advisor ([id] is below [count], and every
       id-indexed array is at least [count] long), read without the record (D-0375).
       D-0243: the default advisor is answered without the call. It is
       [fun _ _ -> true], so skipping it changes no answer and no counter. *)
    if ask == Propagator.advise_always || ask store v then true
    else (
      t.ctr.c_advised <- t.ctr.c_advised + 1;
      if Debug.enabled then t.declined <- (id, v) :: t.declined;
      false)

(* THE CHECK OF THE DECLINED ASKS: under BAGUETTE_DEBUG, the I-P7 check of every ask an
   advisor declined, made once the walk that asked them is over and its wakes are in, and
   only for an instance that is NOT PENDING (D-0142 section 1, M11-complexity-T3).

   I-P7 lets an advisor decline a change only "if, every change since this instance's last
   run on a variable it names having been answered [false], a run now would change
   nothing". That premise is false for an instance that some OTHER change since its last
   run woke and that has not run yet: it is in the queue (or a dirty seed slot), and a run
   of it now may well prune -- the run it is queued for. A check made on the spot, at the
   declined ask, would run such instances early and call their pending run a lost wake;
   the first version did, and raised false alarms. On an integer variable that is
   ordinary: a learned clause is woken because its second watch was falsified (an entry on
   [y]), and before it runs, a change of its first watch's variable [x] that leaves that
   watch open is declined -- correctly, the clause is already queued -- and the check, run
   there, sees the unit propagation the queue is about to make. A Boolean change cannot do
   that: it fixes the variable, so the watch it touches is decided, true (the clause is
   satisfied and a run does nothing) or false (the ask says yes). That is why the alarm
   was on the integer instances only (D-0142 section 1 has the trace on 2013 rcpsp_12).

   So the check waits for the end of the walk ([watchers_of_new_entries], after the
   caller's wakes) or of the seed ([seed_dirty] and the newborn marks), and skips every
   instance that is dirty or queued. For the rest, the premise holds -- every change of
   that walk was declined for it, and any earlier one was declined or was run since --
   and a run must change nothing, exactly as before. Each instance is checked once per
   walk, at the variable of its first declined ask. Without BAGUETTE_DEBUG [declined]
   stays empty and nothing here runs. *)
let check_declined t store =
  if t.declined <> [] then (
    let ds = List.rev t.declined in
    t.declined <- [];
    let seen = ref [] in
    List.iter
      (fun (id, v) ->
        if not (List.mem id !seen) then (
          seen := id :: !seen;
          if not (t.dirty.(id) || t.in_queue.(id)) then
            check_advise t.instances.(id) store v))
      ds)

(* For the wake index by direction: did this entry move [x]'s lower bound, its upper
   bound? A hole entry moves neither, a fixing entry on a wide domain can move both. *)
let lo_moved (e : Store.entry) = Domain.lo e.now <> Domain.lo e.old
let hi_moved (e : Store.entry) = Domain.hi e.now <> Domain.hi e.old

(* Whether [trig] wants a trail entry, from the entry's KIND alone (D-0186): [bound] is
   "this entry moved a bound" ([lo_moved] or [hi_moved]). It is [wakes_on trig
   (Domain.classify ~old ~now)] without the classification. [classify] answers [Bound]
   exactly when a bound moved, and otherwise walks the domain for the new holes and
   answers [Holes] -- never [NoChange] for a trail entry, because [Store.apply] pushes
   only a [Domain.Changed] value, which is a strict subset of the old domain with the same
   bounds only if a value inside them became a hole. So the answer is the same, without
   the O(width) walk over a hole entry and without the [Bound] record and its two options
   allocated per entry the engine looked at. *)
let wakes_on_kind trig ~bound = if bound then trig.on_bound else trig.on_holes

(* [wakes_on_kind (trigger_of t id) ~bound], off [trig_bits]: one byte read where it was
   a call and a record read (D-0243). Same answer, [3] being [wake_on_any]'s byte
   for an id the table does not cover, as [trigger_of] answers [wake_on_any]. *)
let[@inline] wakes_id t id ~bound =
  ((if id >= 0 && id < Bytes.length t.trig_bits then
      Char.code (Bytes.unsafe_get t.trig_bits id)
    else 3)
  land if bound then 1 else 2)
  <> 0

(* For the wake index by direction, under BAGUETTE_DEBUG only: the instances of the
   directional slots of [e.var] that this entry does NOT ask ([lo]/[hi] false) are
   recorded as declined asks, so that [check_declined] treats them exactly as it treated
   them when every watcher of the variable was asked: an instance that nothing else woke
   is run and must prune nothing. That is the claim the direction index rests on, checked
   the way I-P7 is. [self] is a vetoed self-wake (never asked, not recorded); [skip] an
   instance the seed marks whatever its advisor says. The trigger mask is applied as the
   ask would apply it. *)
let record_unasked ?(skip = fun _ -> false) t (e : Store.entry) ~lo ~hi ~self =
  let x = Var.to_int e.Store.var in
  let bound = lo_moved e || hi_moved e in
  let record sl =
    for j = 0 to t.dyn_len.(sl) - 1 do
      let id = t.dyn_ids.(sl).(j) in
      if id <> self && (not (skip id)) && wakes_id t id ~bound then
        t.declined <- (id, e.Store.var) :: t.declined
    done;
    (* the keyed instances of the slot too (D-0342) *)
    if sl < Array.length t.kd_len then
      for j = 0 to t.kd_len.(sl) - 1 do
        let id = t.kd_ids.(sl).(j) in
        if id <> self && (not (skip id)) && wakes_id t id ~bound then
          t.declined <- (id, e.Store.var) :: t.declined
      done
  in
  if not lo then record ((3 * x) + 1);
  if not hi then record ((3 * x) + 2)

(* The woken self-watching ids of one entry, sorted DESCENDING with duplicates dropped,
   in a scratch array instead of a list (M11-complexity-T14).

   [watchers_of_new_entries] used [List.sort_uniq] here. On codes-cp's QR48 one entry can
   wake hundreds of learned clauses (17 787 of the 230 000 entries of the 3-fixed run woke
   63 or more), and the list sort allocated O(k log k) cells and called its comparison
   closure O(k log k) times, 5 % of the cycles. [sort_desc_uniq] is a heapsort over the
   first [len] cells of [a], with no allocation and no closure: a MIN-heap is built, and
   its minimum swapped to the end of the shrinking heap [len - 1] times, which leaves the
   cells in DESCENDING order. Adjacent duplicates are then squeezed out, and the new
   length is returned. The result is, as a prefix of [a], the list that
   [List.sort_uniq (fun a b -> Int.compare b a)] gave, so the wake order is the same.

   The scratch is module-level and grown on demand, like lib/core/prop/pb.ml's: the walk
   writes every cell it reads ([0 .. len - 1]) before reading it, calls no propagator and
   no walk while it holds the cells, so nothing one walk leaves there is read by any
   other. *)
let wake_scratch = ref (Array.make 64 0)

let rec sift_min (a : int array) i n =
  let l = (2 * i) + 1 in
  if l < n then
    let c = if l + 1 < n && a.(l + 1) < a.(l) then l + 1 else l in
    if a.(c) < a.(i) then (
      let x = a.(i) in
      a.(i) <- a.(c);
      a.(c) <- x;
      sift_min a c n)

(* Below [insertion_max] cells the sort is an insertion sort instead (D-0375): on the
   short slices most entries give (one or two learned clauses watching the variable) the
   heap's build and its [len - 1] sifts cost more than the few moves of an insertion, and
   their branches are not predicted. Both sort the same cells into the same descending
   order, so the result, as the header says, is [List.sort_uniq]'s whichever runs. *)
let insertion_max = 16

let sort_desc_uniq (a : int array) len =
  if len <= 1 then len
  else (
    if len > Array.length a then invalid_arg "Engine.sort_desc_uniq: len past the array";
    if len <= insertion_max then
      for i = 1 to len - 1 do
        let x = Array.unsafe_get a i in
        let j = ref (i - 1) in
        while !j >= 0 && Array.unsafe_get a !j < x do
          Array.unsafe_set a (!j + 1) (Array.unsafe_get a !j);
          decr j
        done;
        Array.unsafe_set a (!j + 1) x
      done
    else (
      for i = (len / 2) - 1 downto 0 do
        sift_min a i len
      done;
      for n = len - 1 downto 1 do
        let x = a.(0) in
        a.(0) <- a.(n);
        a.(n) <- x;
        sift_min a 0 n
      done);
    let m = ref 1 in
    for i = 1 to len - 1 do
      if a.(i) <> a.(!m - 1) then (
        a.(!m) <- a.(i);
        incr m)
    done;
    !m)

(* Whether instance [id] is woken by a trail entry on [v] that moved a bound or not
   ([bound]): the self-wake veto, then the trigger mask, then the advisor, each counted
   as it was. A top-level function since M20-pernode-T4 (D-0243), called directly from
   the walk's loops, where it was a closure applied by [List.iter]'s. *)
let[@inline] wants t store ~vetoed ~self_id id bound v =
  if vetoed && id = self_id then (
    t.ctr.c_vetoed <- t.ctr.c_vetoed + 1;
    false)
  else if wakes_id t id ~bound then (
    incr wakes;
    t.ctr.c_wakes <- t.ctr.c_wakes + 1;
    advises t store id v)
  else (
    incr masked_wakes;
    t.ctr.c_masked <- t.ctr.c_masked + 1;
    false)

(* A keyed ask declined, by its key or by its instance's [wc_fail] (D-0346): counted and,
   under BAGUETTE_DEBUG, recorded for [check_declined], as [advises] does an advisor's. *)
let[@inline] count_declined t id v =
  t.ctr.c_advised <- t.ctr.c_advised + 1;
  if Debug.enabled then t.declined <- (id, v) :: t.declined

(* A keyed ask whose key failed, answered by the instance: whether it wants the run. An entry
   of a counting row's unit cell (coefficient [coef] <> 0) is first offered to
   [Propagator.unit_decline], which declines it from the row's dense numbers when its
   [wc_fail] would (lib/core/prop/pb.ml, "THE UNIT ASK", D-0363), and otherwise does nothing;
   every other ask, and a unit ask it does not decline, is [wc_fail]'s. *)
let[@inline] keyed_fail t store id c coef slot keys kv sl j (d : Domain.t) =
  if coef <> 0 && !Propagator.unit_decline store slot c coef keys kv (sl / 3) d then (
    (* its key written by [unit_decline], which does not write the copy (D-0383) *)
    Array.unsafe_set
      (Array.unsafe_get t.kcopy.Propagator.kc_v sl)
      j (Array.unsafe_get keys c);
    false)
  else (Array.unsafe_get t.kc_fail id) store c d

(* [wants] for a KEYED instance (D-0342, "THE KEYED WATCH SET"): the same veto, mask and
   counters, the advisor's answer read off the entry's cell [c] over [v]'s domain [d]. *)
let[@inline] keyed_wants t store ~vetoed ~self_id id bound v (d : Domain.t) c coef upper
    kv =
  if vetoed && id = self_id then (
    t.ctr.c_vetoed <- t.ctr.c_vetoed + 1;
    false)
  else if wakes_id t id ~bound then (
    incr wakes;
    t.ctr.c_wakes <- t.ctr.c_wakes + 1;
    let yes = key_fails_c t d id c coef upper kv in
    if Debug.enabled then check_key t store id v yes;
    yes
    ||
    (count_declined t id v;
     false))
  else (
    incr masked_wakes;
    t.ctr.c_masked <- t.ctr.c_masked + 1;
    false)

(* THE WAKE WALK: every newly-touched variable's watchers, for the trail entries pushed
   since [since] (the positions [since .. trail_length - 1]), with the veto, the mask and
   the advisor applied ([wants]), in the order [propagate] enqueues them.

   The walk reads the trail by index ([Store.trail_entry] is O(1)), so it costs O(new
   entries) per run, as the module header says. Until M1-T24 it called
   [Store.trail_entries], which materialised the WHOLE trail as a fresh list on every run
   to look at the handful of entries that run had just pushed.

   ORDER. The walk runs DOWNWARDS, newest position first, and prepends each woken id to
   its result, so the result is oldest-entry-first and, within one entry, in ascending id
   order: [wake_static.(x)] is walked from its last cell down (newest instance, highest
   id, first) and prepended, and the self-watching ids, sorted descending, are merged into
   it by id. That is the order the original list-based walk produced (it prepended each
   entry's newest-first watcher list with [List.rev_append]), so the wake order -- and
   hence the propagation order, the search tree and the emitted proof -- is unchanged,
   not merely equal as a set. An upward walk would reverse it. test_engine.ml's "wake
   order" test pins it.

   FILTERING keeps that order. Dropping an id inside the walk yields a SUBSEQUENCE of what
   the unfiltered walk returns, never a permutation of it, so the veto, the mask and the
   advisor remove ids and reorder nothing. The mask reads each entry's KIND ([bound], from
   the [old]/[now] the entry carries, no new field on [Store.entry]), and the kind is per
   ENTRY, not per variable: one entry is one [Domain] operation, so its change moves a
   bound or punches holes but never both, and a watcher that wants bounds only cannot
   lose a bound move that happened to be bundled with a hole (M2-T5). *)
let watchers_of_new_entries ?self t store ~since =
  (* [self] is the instance that pushed these entries. When its claim is honoured (the
     self-wake veto), its own id is dropped from every entry's watcher list -- a
     subsequence again, never a reordering, as FILTERING above says. *)
  let vetoed = match self with Some id -> vetoes_self t id | None -> false in
  let self_id = match self with Some id -> id | None -> -1 in
  let acc = ref [] in
  (* What this walk declines is checked after it, by its caller ([check_declined]). *)
  if Debug.enabled then t.declined <- [];
  (* The self-watching instances of one slot that want this entry, into the scratch
     [dl] at [!dn] ([sort_desc_uniq]'s header). Under BAGUETTE_DEBUG the slice is copied
     first, a habit from when the I-P7 check ran inside the walk and could resync a
     slice; since D-0142 moved that check after the walk nothing here resyncs one, and
     the copy costs nothing that counts. *)
  let dn = ref 0 in
  let collect bound v sl =
    let nd = t.dyn_len.(sl) in
    if nd > 0 then (
      if Array.length !wake_scratch < !dn + nd then (
        let b = Array.make (2 * (!dn + nd)) 0 in
        Array.blit !wake_scratch 0 b 0 !dn;
        wake_scratch := b);
      let dl = !wake_scratch in
      let ids = if Debug.enabled then Array.sub t.dyn_ids.(sl) 0 nd else t.dyn_ids.(sl) in
      for j = 0 to nd - 1 do
        let id = ids.(j) in
        if wants t store ~vetoed ~self_id id bound v then (
          dl.(!dn) <- id;
          incr dn)
      done)
  in
  (* The keyed instances of one slot that want this entry, into the same scratch, their
     asks answered from their cells over [v]'s domain, read once (D-0342). *)
  let kcollect bound v sl =
    let nk = t.kd_len.(sl) in
    if nk > 0 then (
      let d = Store.get store v in
      if Array.length !wake_scratch < !dn + nk then (
        let b = Array.make (2 * (!dn + nk)) 0 in
        Array.blit !wake_scratch 0 b 0 !dn;
        wake_scratch := b);
      let dl = !wake_scratch in
      let ids = t.kd_ids.(sl) and cells = t.kd_cell.(sl) and coefs = t.kd_coef.(sl) in
      let slots = t.kd_slot.(sl) and keyss = t.kd_keys.(sl) in
      let kvs = Array.unsafe_get t.kcopy.Propagator.kc_v sl and upper = sl mod 3 = 2 in
      if Propagator.len_diag then !Propagator.kvisit slots nk;
      if not !Propagator.partial_drop then
        for j = 0 to nk - 1 do
          let id = Array.unsafe_get ids j in
          let c = Array.unsafe_get cells j
          and coef = Array.unsafe_get coefs j
          and kv = Array.unsafe_get kvs j in
          if Debug.enabled then check_copy t id c upper kv;
          if keyed_wants t store ~vetoed ~self_id id bound v d c coef upper kv then (
            let keys = Array.unsafe_get keyss j in
            if keyed_fail t store id c coef (Array.unsafe_get slots j) keys kv sl j d then (
              dl.(!dn) <- id;
              incr dn)
            else count_declined t id v;
            if !Propagator.keys_moved then key_moved t id)
        done
      else
        (* BAGUETTE_PB_PARTIAL (D-0382): the same walk, an entry whose key its ask set to the
           one no slot has removed in place ([drop_entry]), the entry moved into its place
           asked next *)
        let j = ref 0 and nk = ref nk in
        while !j < !nk do
          let jj = !j in
          let id = Array.unsafe_get ids jj in
          let c = Array.unsafe_get cells jj
          and coef = Array.unsafe_get coefs jj
          and keys = Array.unsafe_get keyss jj in
          (* the key read from the instance, as before the copy (D-0383) *)
          let kv = if upper then t.ks_hi.(id).(c) else t.ks_lo.(id).(c) in
          if keyed_wants t store ~vetoed ~self_id id bound v d c coef upper kv then (
            if keyed_fail t store id c coef (Array.unsafe_get slots jj) keys kv sl jj d
            then (
              dl.(!dn) <- id;
              incr dn)
            else count_declined t id v;
            if !Propagator.keys_moved then key_moved t id;
            if drop_entry t sl jj id c coef keys then decr nk else incr j)
          else incr j
        done)
  in
  for i = Store.trail_length store - 1 downto since do
    let e : Store.entry = Store.trail_entry store i in
    let x = Var.to_int e.var in
    if x < Array.length t.wake_static then (
      let stat = t.wake_static.(x) and ns = t.wake_len.(x) in
      (* The slots this entry asks are those of the bound moves of this entry AND of
         every newer entry of this walk on [x] -- see "the wake index by direction", and
         [t.moved]. *)
      let lm = lo_moved e and hm = hi_moved e in
      let m =
        Char.code (Bytes.unsafe_get t.moved x)
        lor (if lm then 1 else 0)
        lor if hm then 2 else 0
      in
      Bytes.unsafe_set t.moved x (Char.unsafe_chr m);
      let sl = 3 * x and lo = m land 1 <> 0 and hi = m land 2 <> 0 in
      let nd =
        t.dyn_len.(sl)
        + (if lo then t.dyn_len.(sl + 1) else 0)
        + if hi then t.dyn_len.(sl + 2) else 0
      in
      (* the keyed instances of the slots asked (D-0342); none on [3x] *)
      let nk =
        (if lo then t.kd_len.(sl + 1) else 0) + if hi then t.kd_len.(sl + 2) else 0
      in
      if Debug.enabled then
        record_unasked t e ~lo ~hi ~self:(if vetoed then self_id else -1);
      if ns > 0 || nd > 0 || nk > 0 then (
        let bound = lm || hm in
        (* The self-watching instances that want this entry, DESCENDING, to be merged
           into the static ones by id (see "the wake index of watched literals"). One
           instance can sit in two of the slots asked (two watches on [x]), hence the
           duplicates [sort_desc_uniq] drops. [dk] is the next one to merge. The keyed
           ones are visited after the others of each slot, which changes no woken set
           ([sort_desc_uniq] sorts it). *)
        dn := 0;
        if nd > 0 || nk > 0 then (
          collect bound e.var sl;
          if lo then (
            collect bound e.var (sl + 1);
            kcollect bound e.var (sl + 1));
          if hi then (
            collect bound e.var (sl + 2);
            kcollect bound e.var (sl + 2));
          dn := sort_desc_uniq !wake_scratch !dn);
        (* The merge, as two plain loops (D-0243): the static ids newest first (the
           array from its last cell down), each preceded by the self-watching ids
           above it, then those left. *)
        let dl = !wake_scratch and dk = ref 0 and dn = !dn in
        for k = ns - 1 downto 0 do
          let id = stat.(k) in
          while !dk < dn && dl.(!dk) > id do
            acc := dl.(!dk) :: !acc;
            incr dk
          done;
          if wants t store ~vetoed ~self_id id bound e.var then acc := id :: !acc
        done;
        while !dk < dn do
          acc := dl.(!dk) :: !acc;
          incr dk
        done))
  done;
  (* [t.moved] back to all zero, over the same entries. *)
  for i = since to Store.trail_length store - 1 do
    let x = Var.to_int (Store.trail_entry store i).Store.var in
    if x < Bytes.length t.moved then Bytes.unsafe_set t.moved x '\000'
  done;
  if t.kmoved <> [] then sync_moved t store;
  !acc

(* ------------------------------------------- attribution, checked by reading it back *)

exception Mis_attributed of string

(* THE ATTRIBUTION CHECK. After each [run], every trail entry that run pushed must be
   credited to the instance that just ran, and that instance must be one that watches the
   variable the entry changed. It exists because an id that is threaded through the store
   but never read changes no behaviour at all, so nothing else would notice a wrong one
   (M2-T7, which threaded it).

   The second half is the one with teeth: the first catches a stamp that was never
   written, the second catches a stamp that was written with a plausible but wrong id.
   That is exactly the failure clause learning (M2-T3) would turn into a wrong learned
   clause, since it resolves an entry's reason through this id, and exactly the kind of
   thing this codebase has repeatedly shipped green: a test disabled by [if true || ...]
   (found in M1-T45), and a deliberately wrong decision literal that left the whole
   suite green because nothing read it (M1-T50).

   It is ON BY DEFAULT, not behind BAGUETTE_DEBUG, and that is deliberate. A Debug-gated
   check of a field nobody else reads is indistinguishable from no check at all in every
   run the suite actually makes. The cost is at most one binary search in the instance's
   sorted scope per NEW TRAIL ENTRY (none on a hit of the [attr_ok] memo), bounded by the
   number of prunings, not by the trail or the variable count.

   The scope is a sorted array per instance ([t.scopes]). Until M6-T22 the watcher table
   was consulted ("the short [List.mem]"), on the argument that it is indexed by variable.
   The list it returns is short only while the watchers of one variable are few: with a
   learned database it is every learned clause naming the variable, and D-0138 measured
   that walk at 15 % of a QR48 solve. [t.scopes] is built from the same [inst_vars] at the
   same two places ([create], [add]), so the answer is the table's. *)
let check_attribution_of (t : t) id (inst : Propagator.instance) store ~since
    ~(conflict : Store.conflict option) =
  (* [id] is [inst]'s id, handed over by [run_one] from [ids_dense] (D-0375): the record
     [inst] is read for its name when a check raises, and only then. *)
  (* Membership in the instance's own sorted scope, through the [attr_ok] memo
     ([watches_memo]), which is the watcher table's answer by construction (both are
     built from [inst_vars], at [create] and at [add]). It used to be [List.mem id] over
     the watcher list of [e.var], and on a learned database that list is every learned
     clause naming the variable, newest first, with the model propagators that actually
     prune at its far end: on QR48 that walk, under OCaml's polymorphic [compare], was
     15 % of the solve's cycles (D-0138). *)
  for i = since to Store.trail_length store - 1 do
    let e : Store.entry = Store.trail_entry store i in
    if e.Store.prop <> id then
      raise
        (Mis_attributed
           (Printf.sprintf
              "M2-T7: propagator #%d %s pruned %s, but the trail credits that change \
               to                #%d. A trail entry must name the instance that made it; \
               conflict analysis                (M2-T3) resolves an entry's reason \
               constraint through this field, so a                wrong id here is a \
               wrong learned clause. Check that Engine.propagate                brackets \
               the run with Store.with_running and that Store.apply \
               stamps                t.current_prop."
              id inst.Propagator.inst_name
              (Store.name store e.Store.var)
              e.Store.prop))
    else if not (watches_memo t id e.Store.var) then
      raise
        (Mis_attributed
           (Printf.sprintf
              "M2-T7: the trail credits the change to %s to propagator #%d %s, which \
               does                not watch %s. Either the propagator pruned a variable \
               outside its own                scope -- which breaks I-P1, since \
               soundness is stated about its own                constraint -- or the \
               attribution is wrong."
              (Store.name store e.Store.var)
              id inst.Propagator.inst_name
              (Store.name store e.Store.var)))
  done;
  match conflict with
  | None -> ()
  | Some c ->
      if c.Store.c_prop <> id then
        raise
          (Mis_attributed
             (Printf.sprintf
                "M2-T7: propagator #%d %s reported a conflict, but the conflict \
                 is                  credited to #%d. A conflict is where M2-T3's \
                 resolution STARTS, so this                  id is the first constraint \
                 of the learned clause."
                id inst.Propagator.inst_name c.Store.c_prop))

let check_attribution t (inst : Propagator.instance) store ~since ~conflict =
  check_attribution_of t inst.Propagator.id inst store ~since ~conflict

(* ------------------------------------------------- I-P2, checked by re-running *)

(* I-P2: "when [engine.propagate] returns without failure, running any propagator again
   changes nothing". Until M2-T5 that invariant had no test of any kind. It is the one
   invariant that can detect an over-aggressive trigger mask, because a starved wake
   leaves a propagator with something still to say at what the engine calls a fixpoint,
   and leaves NO other trace: the answer may still be right, the proof still verifies
   (every line that was written was written correctly), and only the node count moves.

   So this runs every instance once more and fails loudly at the first one that prunes.
   "Prunes" is measured as the trail growing, which is precisely what [Store.apply]
   records for a real change and does not record for a no-op; a [Conflict] counts too,
   since a propagator that can fail at a fixpoint could have failed before it.

   It is deliberately NOT quiet-and-recoverable. An exception, with the propagator named
   and the domain move spelled out, because the failure it reports is one nobody would
   otherwise notice. Raising also leaves the store with the extra pruning applied, which
   does not matter: the run is over.

   Cost is one extra pass over every instance per [propagate] call, so it is behind
   BAGUETTE_DEBUG (see [propagate]) and off by default. Tests call it directly instead,
   the same way test_engine.ml passes [~audit:true] rather than relying on
   BAGUETTE_PROOF_AUDIT. *)
let check_fixpoint (t : t) (store : Store.t) : unit =
  let describe (inst : Propagator.instance) what =
    Printf.sprintf
      "I-P2 violated: at what the engine reported as a fixpoint, propagator #%d %s (%s) \
       %s.\n\
       A propagator with something left to say at a fixpoint means it was never woken by \
       a change it needed. The usual cause is a trigger mask that is too aggressive -- \
       see [trigger_of_consistency] in lib/core/engine.ml, and check whether this \
       propagator reads more of a domain than its declared consistency level implies."
      inst.Propagator.id inst.Propagator.inst_name
      (Propagator.consistency_to_string inst.Propagator.inst_consistency)
      what
  in
  iter_instances t (fun (inst : Propagator.instance) ->
      let before = Store.trail_length store in
      match inst.Propagator.run store with
      | Propagator.Conflict _ ->
          raise (Not_at_fixpoint (describe inst "reported a CONFLICT"))
      | Propagator.Fixpoint ->
          if Store.trail_length store > before then
            let e : Store.entry = Store.trail_entry store before in
            raise
              (Not_at_fixpoint
                 (describe inst
                    (Printf.sprintf "pruned %s from %s to %s (%s)"
                       (Store.name store e.var) (Domain.to_string e.old)
                       (Domain.to_string e.now)
                       (Domain.change_to_string (Domain.classify ~old:e.old ~now:e.now))))))

(* THE CLAIM RE-CHECKER, GCS's companion to the self-wake veto ("re-runs every honoured
   idempotence claim ... and aborts if it infers anything"), M2-T6.

   Called by [propagate] under BAGUETTE_DEBUG at the exact moment a claim is relied on:
   an honoured instance has just returned [Fixpoint] having pruned, and the veto is
   about to skip the re-wake its own prunings would have caused. So run it once more,
   right now, with nothing else having moved, and require that it prunes nothing and
   does not fail. Anything else is a wrong claim, and it raises [Not_at_fixpoint] with
   the instance named -- the same exception as I-P2's re-run, because it is the same
   statement made earlier and about one propagator: "this one still had something to
   say".

   [check_fixpoint] at the end of the loop would also see most wrong claims, but not
   all of them: a later run of some other propagator can wake the claimant for an
   unrelated reason and so cover the lost pruning up, at this node, while leaving the
   order of the trail (and so the proof) depending on luck. Checking at the claim is the
   only check that cannot be covered up. A re-run that prunes nothing writes nothing to
   the trail, the reason arena or the proof, so a BAGUETTE_DEBUG run answers and proves
   byte-identically to a plain one; the re-run is not counted in [counters]. *)
let check_claim (inst : Propagator.instance) (store : Store.t) : unit =
  let before = Store.trail_length store in
  let fail what =
    raise
      (Not_at_fixpoint
         (Printf.sprintf
            "M2-T6: propagator #%d %s claims single-call idempotence, and the engine \
             skipped re-waking it off its own prunings on the strength of that claim -- \
             but run again at once, with nothing else changed, it %s. The claim is wrong \
             for this instance (see the comment above Propagator.pack, the packing site \
             and the family's own header); remove it rather than this check."
            inst.Propagator.id inst.Propagator.inst_name what))
  in
  match
    Store.with_running store inst.Propagator.id (fun () -> inst.Propagator.run store)
  with
  | Propagator.Conflict _ -> fail "reported a CONFLICT"
  | Propagator.Fixpoint ->
      if Store.trail_length store > before then
        let e : Store.entry = Store.trail_entry store before in
        fail
          (Printf.sprintf "pruned %s from %s to %s" (Store.name store e.var)
             (Domain.to_string e.old) (Domain.to_string e.now))

(* ================================ the consistency oracle (M2-T10, BAGUETTE_CONSISTENCY)

   The oracle itself is lib/core/oracle.ml (moved there by M22-review-T9, D-0296): what
   each declared level owes, the brute-force support search and its counters. What stays
   here is the walk over this engine's instances, because it reads [t.scopes]. *)

(* Every instance, against the store as it stands. The caller is responsible for calling
   this AT A FIXPOINT: mid-pass the answer is meaningless, because a propagator that has
   not been woken yet has not been given the chance the level promises. *)
let check_consistency (t : t) (store : Store.t) : Oracle.violation list =
  Counters.c.oracle_nodes <- Counters.c.oracle_nodes + 1;
  let acc = ref [] in
  iter_instances t (fun inst ->
      let scope =
        Array.map Var.of_int
          (if inst.Propagator.id >= 0 && inst.Propagator.id < Array.length t.scopes then
             t.scopes.(inst.Propagator.id)
           else [||])
      in
      acc := !acc @ Oracle.check_instance_consistency ~scope inst store);
  !acc

(* The gated hot-path form: first violation raises, with the scene in the message. Same
   shape as [check_fixpoint] and for the same reason -- what it reports is something
   nobody would otherwise notice, so it must not be quiet and recoverable. *)
let check_consistency_exn (t : t) (store : Store.t) : unit =
  match check_consistency t store with
  | [] -> ()
  | v :: _ -> raise (Oracle.Weaker_than_declared v)

(* THE INCREMENTAL SEED, and why it is the full seed with the no-op runs removed (M6-T18,
   D-0098).

   RULE. Every [propagate] call walks a SEED -- one SLOT per instance, in id order, ahead
   of the FIFO -- and runs a slot only if its instance is DIRTY:

   (a) it watches a variable that a trail entry ABOVE THE LAST VALID FIXPOINT moved, with
       the trigger mask (and the advisor) applied ([seed_dirty]);
   (b) it is not known to be at its fixpoint at that fixpoint: not BORN at or before it
       (a learned constraint [add]ed since, or one born after a fixpoint a backjump has
       now gone back to); or
   (c) a run earlier in this call woke it before its slot came up. The full seed had it in
       the queue already, so the wake was deduplicated and it ran AT ITS SLOT; marking it
       dirty does exactly that. A wake for a slot already passed goes to the FIFO, as it
       did before.
   A resting instance a backtrack released is marked dirty too ([release_rests], only
   under BAGUETTE_REST_SATISFIED=on).

   A clean slot is skipped. Skipping is exact, not approximate: a clean instance's watched
   domains are what they were at a joint fixpoint (nothing above it moved them, by (a) and
   (c)), it was at its fixpoint there (by (b) and I-P2 at that return), and its output is
   a function of its watched domains (D-0034: a wake trigger declares what a propagator
   READS; D-0098's table audits every family against it). An instance whose advisor
   declined every such change is clean as well, because I-P7 allows a decline only when
   a run would change nothing. So the full seed's run at that slot would have pruned
   nothing, written nothing and woken nothing, and every run that IS made happens in the
   same order, on the same domains, as before. The trail, the proof and the search are the
   full seed's, minus its no-op runs.

   WHY. Until M6-T18 [propagate] enqueued every instance, in id order, on every call, and
   then fed the FIFO with the watchers of what each run changed. D-0094 (the run counters
   of M2-T6) measured that seed at 75-85 % of all runs, and nearly all of those runs
   change nothing: at a search node only the decision and its consequences are new, and a
   propagator that watches none of it is still at the fixpoint it reached at the parent.

   Which fixpoint is "the last valid one" is the low-water mark's job. [fixpoints] holds
   the [(trail length, epoch)] of every [Fixpoint] return whose state is still a prefix of
   the store's trail. The store's domains are a function of the trail, so a recorded state
   is still the store's exactly when no pop has gone below its length -- and
   [Store.take_low_water] says how far the pops went since the last call. Drop the records
   above it; the top one left is a joint fixpoint of the current trail, and everything
   above it is what changed. No assumption about where [Search] pops to is needed: a pop
   to a non-fixpoint position just leaves a little more of the trail to scan.

   BAGUETTE_DEBUG checks the argument where it is relied on: every skipped slot is run
   ([check_skip]) and must prune nothing, and [check_fixpoint] still re-runs everything at
   the end. A starved instance is caught at the slot it was skipped at, before any later
   wake could cover it up. *)

(* The seed's min-heap of dirty ids ([t.heap]), so the seed visits the dirty slots in id
   order without walking the clean ones.

   [heap_up] and [heap_down] are top-level functions of the array rather than local
   closures, so a push or a pop allocates nothing (M11-complexity-T14); one pop per SEEDED
   run, 266 per node on codes-cp's QR48. The moves are the ones the closures made. *)
let rec heap_up (h : int array) id i =
  if i > 0 then
    let p = (i - 1) / 2 in
    if h.(p) > id then (
      h.(i) <- h.(p);
      heap_up h id p)
    else h.(i) <- id
  else h.(i) <- id

let rec heap_down (h : int array) x len i =
  let l = (2 * i) + 1 in
  if l >= len then h.(i) <- x
  else
    let c = if l + 1 < len && h.(l + 1) < h.(l) then l + 1 else l in
    if h.(c) < x then (
      h.(i) <- h.(c);
      heap_down h x len c)
    else h.(i) <- x

let heap_push t id =
  heap_up t.heap id t.heap_len;
  t.heap_len <- t.heap_len + 1

let heap_pop t =
  let h = t.heap in
  let top = h.(0) in
  let len = t.heap_len - 1 in
  t.heap_len <- len;
  if len > 0 then heap_down h h.(len) len 0;
  top

(* Mark [id] dirty for this call's seed: the flag and the heap together. *)
let mark_dirty t id =
  if not t.dirty.(id) then (
    t.dirty.(id) <- true;
    heap_push t id)

(* [mark_dirty] for the newborn rule, the one route by which a REMOVED id could
   still be marked: [remove] takes an id out of every wake list and out of the resting
   levels, but not out of [newborns] and [births], which only a fixpoint rewrites. The
   wake and seed paths keep the plain [mark_dirty], with no test added to them. *)
let mark_born t id =
  if not (Flags.get t.removed id) then (
    t.kc_full.(id) ();
    mark_dirty t id)

let seed_dirty t store ~since ~epoch =
  let n = t.count in
  if Debug.enabled then t.declined <- [];
  let mark bound v id =
    if id >= 0 && id < n && wakes_id t id ~bound then
      (* An instance born after the fixpoint at [epoch] has never run on this
         state: [propagate] seeds it whatever it says, so its advisor is not
         asked -- and under BAGUETTE_DEBUG not checked, since a run of it is
         EXPECTED to prune (I-P7 is a contract between runs). *)
      if t.born.(id) > epoch || advises t store id v then mark_dirty t id
  in
  let mark_slot bound v sl =
    let nd = t.dyn_len.(sl) in
    (if nd > 0 then
       let ids =
         if Debug.enabled then Array.sub t.dyn_ids.(sl) 0 nd else t.dyn_ids.(sl)
       in
       for j = 0 to nd - 1 do
         mark bound v ids.(j)
       done);
    (* The keyed instances of the slot, [mark] with the advisor's answer read off their
       cells (D-0342, "THE KEYED WATCH SET"); counted and recorded as [advises] would. *)
    let nk = t.kd_len.(sl) in
    if nk > 0 then
      let d = Store.get store v in
      let ids = t.kd_ids.(sl) and cells = t.kd_cell.(sl) and coefs = t.kd_coef.(sl) in
      let slots = t.kd_slot.(sl) and keyss = t.kd_keys.(sl) in
      let j = ref 0 and nk = ref nk in
      while !j < !nk do
        let jj = !j in
        let id = ids.(jj) in
        if id >= 0 && id < n && wakes_id t id ~bound then (
          if t.born.(id) > epoch then (
            t.kc_full.(id) ();
            mark_dirty t id;
            incr j)
          else
            let yes = key_fails_k t d id cells.(jj) coefs.(jj) keyss.(jj) in
            if Debug.enabled then check_key t store id v yes;
            if
              yes
              && keyed_fail t store id cells.(jj) coefs.(jj) slots.(jj) keyss.(jj)
                   t.kcopy.Propagator.kc_v.(sl).(jj)
                   sl jj d
            then mark_dirty t id
            else count_declined t id v;
            if !Propagator.keys_moved then key_moved t id;
            (* BAGUETTE_PB_PARTIAL (D-0382): an entry its ask gave up, removed in place *)
            if
              !Propagator.partial_drop && yes
              && drop_entry t sl jj id cells.(jj) coefs.(jj) keyss.(jj)
            then decr nk
            else incr j)
        else incr j
      done
  in
  for i = Store.trail_length store - 1 downto since do
    let e : Store.entry = Store.trail_entry store i in
    let x = Var.to_int e.var in
    if x < Array.length t.wake_static then (
      let stat = t.wake_static.(x) and ns = t.wake_len.(x) in
      (* The slots this entry asks -- see "the wake index by direction". *)
      let sl = 3 * x and lo = lo_moved e and hi = hi_moved e in
      let nd =
        t.dyn_len.(sl)
        + (if lo then t.dyn_len.(sl + 1) + t.kd_len.(sl + 1) else 0)
        + if hi then t.dyn_len.(sl + 2) + t.kd_len.(sl + 2) else 0
      in
      if Debug.enabled then
        record_unasked t e ~lo ~hi ~self:(-1) ~skip:(fun id -> t.born.(id) > epoch);
      if ns > 0 || nd > 0 then (
        let bound = lo || hi in
        for k = ns - 1 downto 0 do
          mark bound e.var stat.(k)
        done;
        (* The self-watching instances of the slots asked; order is immaterial
           here, this only marks. *)
        mark_slot bound e.var sl;
        if lo then mark_slot bound e.var (sl + 1);
        if hi then mark_slot bound e.var (sl + 2)))
  done;
  if t.kmoved <> [] then sync_moved t store

(* Under BAGUETTE_DEBUG, the run a skipped slot would have made under the full seed,
   made after all, and required to do nothing. Same exception and same
   no-write property as [check_claim]; not counted. *)
let check_skip (inst : Propagator.instance) (store : Store.t) : unit =
  let before = Store.trail_length store in
  let fail what =
    raise
      (Not_at_fixpoint
         (Printf.sprintf
            "M6-T18: propagator #%d %s was skipped by the incremental seed as CLEAN -- \
             none of its watched variables moved since a joint fixpoint it was at -- but \
             run at its seed slot it %s. Either it reads something it does not watch \
             (D-0034: the watch is the declaration of what it reads; see D-0098's audit) \
             or the seed's low-water bookkeeping is wrong. Fix the watch, not this \
             check."
            inst.Propagator.id inst.Propagator.inst_name what))
  in
  match
    Store.with_running store inst.Propagator.id (fun () -> inst.Propagator.run store)
  with
  | Propagator.Conflict _ -> fail "reported a CONFLICT"
  | Propagator.Fixpoint ->
      if Store.trail_length store > before then
        let e : Store.entry = Store.trail_entry store before in
        fail
          (Printf.sprintf "pruned %s from %s to %s" (Store.name store e.var)
             (Domain.to_string e.old) (Domain.to_string e.now))

(* Run every propagator to a joint fixpoint (invariant I-P2): the seed slots in id order
   (only the dirty ones run, see above), then the FIFO, re-fed only by the watchers of
   variables a run actually changed. Under BAGUETTE_PRIORITY=classes the FIFO is one queue
   per cost class ([loops_by_class]). Returns [Conflict] at the first failing run, and
   raises [Stopped] when the [?stop] poll says yes. *)
let propagate ?stop ?(poll_runs = default_poll_runs) (t : t) (store : Store.t) : outcome =
  !Propagator.before_propagate store;
  let n = n_instances t in
  if t.pending <> [] then purge t;
  if n = 0 then Fixpoint
  else
    (* [t]'s own, all false on entry; this call clears what it sets, on every exit (see
       [t.dirty]). *)
    let dirty = t.dirty in
    (* The epoch of the fixpoint the seed is relative to, or -1 when there is none and
       every slot is dirty. *)
    let since_epoch =
      match t.seen with
      | Some (s, h) when s == store && t.incremental -> (
          let lw = Store.take_low_water store h in
          (* The resting instances whose literal's support a backtrack popped, seeded by
             this call ([rest_on], RESTING). [lw] is the first popped
             position, the start of the lowest popped level, or the length the last call
             ended at when nothing was popped. *)
          if t.rest_top >= 0 || t.released <> [] then
            release_rests t ~from:(Store.level_of_index store lw) (mark_dirty t);
          let rec drop = function
            | (len, _) :: rest when len > lw -> drop rest
            | l -> l
          in
          t.fixpoints <- drop t.fixpoints;
          match t.fixpoints with
          | [] -> -1
          | (since, e) :: _ ->
              seed_dirty t store ~since ~epoch:e;
              (* Rule (b): every id with [born > e], read off [births]. *)
              List.iter (mark_born t) t.newborns;
              let rec young = function
                | (b, ids) :: rest when b > e ->
                    List.iter (mark_born t) ids;
                    young rest
                | _ -> ()
              in
              young t.births;
              if Debug.enabled then check_declined t store;
              e)
      | _ ->
          (* Every slot is seeded: the resting instances too, whatever was popped. *)
          release_rests t ~from:0 (fun _ -> ());
          t.seen <-
            (if t.incremental then Some (store, Store.register_low_water store) else None);
          t.fixpoints <- [];
          -1
    in
    if since_epoch < 0 then (
      (* Every slot: an ascending array is already a min-heap. A keyed instance runs
         without its failures named (D-0344). *)
      Array.fill dirty 0 n true;
      for id = 0 to n - 1 do
        t.kc_full.(id) ()
      done;
      for id = 0 to n - 1 do
        t.heap.(id) <- id
      done;
      t.heap_len <- n);
    let in_queue = t.in_queue in
    let queue =
      if t.fifo_busy then Ring.create ()
      else (
        t.fifo_busy <- true;
        Ring.clear t.fifo;
        t.fifo)
    in
    (* Under [classes], one FIFO per cost class, and [queue] stays empty; under [off], no
       class queue and [queue] is the FIFO. *)
    let cq = t.class_queue in
    (* Under [two] (D-0287) [queue] is the FIFO of every instance but the deferred ones,
       run exactly as under [off], and [queues] is one queue, the deferred learned PB rows
       and globals; [prio] is then false, so the four-class loop is not taken. *)
    let two = t.priority && cq == two_map in
    let prio = t.priority && not two in
    let deferred id = two && cq.(Char.code (Bytes.unsafe_get t.cls id)) = 1 in
    let queues =
      if two then [| Ring.create () |]
      else if prio then Array.init Propagator.n_cost_classes (fun _ -> Ring.create ())
      else [||]
    in
    let enqueue =
      if prio then (fun id ->
        if (not in_queue.(id)) && id >= 0 && id < n then (
          in_queue.(id) <- true;
          Ring.push id queues.(Char.code (Bytes.unsafe_get t.cls id))))
      else if two then (fun id ->
        if (not in_queue.(id)) && id >= 0 && id < n then (
          in_queue.(id) <- true;
          Ring.push id (if deferred id then queues.(0) else queue)))
      else fun id ->
        if (not in_queue.(id)) && id >= 0 && id < n then (
          in_queue.(id) <- true;
          Ring.push id queue)
    in
    (* Every queued id unmarked, and under [classes] its seed mark too (a seed id waits in
       its class queue with [dirty] set, see [loops]). *)
    let clear_queues () =
      Ring.iter (fun id -> in_queue.(id) <- false) queue;
      Ring.clear queue;
      Array.iter
        (fun q ->
          Ring.iter
            (fun id ->
              in_queue.(id) <- false;
              dirty.(id) <- false)
            q;
          Ring.clear q)
        queues
    in
    (* Seed slots below [cursor] have been passed; a wake for one at or above it is a
       wake the full seed's queue would have deduplicated (rule (c) above). *)
    let cursor = ref 0 in
    let wake id = if id >= !cursor && id < n then mark_dirty t id else enqueue id in
    let conflict = ref None in
    (* Set by the stop poll at the end of a completed [Fixpoint] run. The poll also
       ENDS both loops itself -- the cursor to [n], the queue emptied -- rather than the
       loops testing [stopped] in their guards: the seed loop's guard is evaluated once
       per instance SLOT, run or skipped, which on a large learned database is billions
       of times in one run (3.5e9 skipped slots in D-0136's 600 s run), and one more test
       there measured +0.7 % instructions. Here the cost is per RUN, and only when the
       caller passed [?stop]. *)
    let stopped = ref false in
    let poll =
      match stop with
      | None -> fun () -> ()
      | Some stop ->
          (* A countdown left by a caller with a longer period is cut to this one's. *)
          let poll_runs = max 1 poll_runs in
          if t.poll_left > poll_runs then t.poll_left <- poll_runs;
          fun () ->
            t.poll_left <- t.poll_left - 1;
            if t.poll_left <= 0 then (
              t.poll_left <- poll_runs;
              if stop () then (
                stopped := true;
                (* The slots and the queue this abandons, cleared. *)
                for i = 0 to t.heap_len - 1 do
                  dirty.(t.heap.(i)) <- false
                done;
                t.heap_len <- 0;
                cursor := n;
                clear_queues ()))
    in
    let run_one id =
      (* The run and the id off the dense fields, not the record (D-0375): the record is
         read only by [check_attribution] when it raises. *)
      let run = t.run_fn.(id)
      and iid = if t.ids_dense then id else t.instances.(id).Propagator.id in
      if Debug.enabled then check_dense t id;
      let before = Store.trail_length store in
      incr runs;
      t.ctr.c_runs <- t.ctr.c_runs + 1;
      (* The whole of the attribution threading (M2-T7), in one bracket: everything
         [inst] pushes while this call is in flight is stamped with [inst]'s own id, and
         nothing else can be.
         [check_attribution] then reads it back on both arms -- a propagator may push
         prunings and *then* conflict, so the conflict arm has new entries to check too,
         which is why the check is not simply folded into [watchers_of_new_entries]. *)
      match Store.run_as store iid run store with
      | Propagator.Conflict c ->
          check_attribution_of t iid t.instances.(id) store ~since:before
            ~conflict:(Some c);
          t.ctr.c_contra <- t.ctr.c_contra + 1;
          bump_by_id t id ~eff:false;
          conflict := Some c
      | Propagator.Fixpoint ->
          check_attribution_of t iid t.instances.(id) store ~since:before ~conflict:None;
          let pruned = Store.trail_length store > before in
          if pruned then t.ctr.c_effectful <- t.ctr.c_effectful + 1;
          bump_by_id t id ~eff:pruned;
          if pruned && Debug.enabled && vetoes_self t id then
            check_claim t.instances.(id) store;
          (* A run that pushed nothing has no entry to walk, so the walk is not called (it
             would return [] after its setup); nine runs in ten on codes-cp's QR48 are
             such runs (M11-complexity-T14). [t.declined] is [[]] here either way: every
             walk and every seed is followed by [check_declined], which empties it. *)
          if pruned then
            List.iter wake (watchers_of_new_entries ~self:id t store ~since:before);
          if Debug.enabled then check_declined t store;
          (* The stop poll, AFTER the run and its wakes, so the run is whole whatever
             the poll says. Not on the [Conflict] arm: that call is leaving anyway. *)
          poll ()
    in
    (* The slots [!cursor .. upto - 1] are passed CLEAN: counted, and under
       BAGUETTE_DEBUG run by [check_skip], exactly as the slot-by-slot walk did. *)
    let pass_clean upto =
      t.ctr.c_skipped <- t.ctr.c_skipped + (upto - !cursor);
      if Debug.enabled then
        for q = !cursor to upto - 1 do
          check_skip t.instances.(q) store
        done
    in
    (* The loop under [classes] (the header's cost-class queue). The dirty seed slots go,
       in id order, into their class queues, keeping their [dirty] mark as "came from the
       seed" (counted in [c_seeded] when run); clean slots are passed exactly as below,
       before any run, which is where [check_skip]'s premise (nothing has moved what they
       watch since the fixpoint) holds most plainly. Then: the head of the cheapest
       non-empty class, until every class is empty. A wake lands in its class's queue; one
       for an id already queued is deduplicated as under the FIFO. *)
    let loops_by_class () =
      while t.heap_len > 0 do
        let id = heap_pop t in
        pass_clean id;
        cursor := id + 1;
        enqueue id
      done;
      pass_clean n;
      cursor := n;
      let ncls = Array.length queues in
      let rec next k =
        if k >= ncls then -1
        else
          let q = Array.unsafe_get queues k in
          if Ring.is_empty q then next (k + 1) else Ring.pop q
      in
      let go = ref true in
      while !go && Option.is_none !conflict do
        let id = next 0 in
        if id < 0 then go := false
        else (
          in_queue.(id) <- false;
          if dirty.(id) then (
            dirty.(id) <- false;
            t.ctr.c_seeded <- t.ctr.c_seeded + 1);
          run_one id)
      done
    in
    let loops () =
      if prio then loops_by_class ()
      else (
        (* The seed walks the dirty slots in id order off [t.heap] -- the same
           runs, in the same order, as the walk over every slot, which cost O(n) per call
           on a learned database of n. *)
        while Option.is_none !conflict && t.heap_len > 0 do
          let id = heap_pop t in
          pass_clean id;
          cursor := id + 1;
          if deferred id then
            (* [two]: a deferred seed waits in its queue with its [dirty] mark, as a
               seed does under [classes]. *)
            enqueue id
          else (
            dirty.(id) <- false;
            t.ctr.c_seeded <- t.ctr.c_seeded + 1;
            run_one id)
        done;
        if Option.is_none !conflict then (
          pass_clean n;
          cursor := n);
        let go = ref true in
        while !go && Option.is_none !conflict do
          if not (Ring.is_empty queue) then (
            let id = Ring.pop queue in
            in_queue.(id) <- false;
            run_one id)
          else if two && not (Ring.is_empty queues.(0)) then (
            (* [two]: the deferred queue runs one instance only when the FIFO is empty,
               and what that run wakes goes back to the FIFO first. *)
            let id = Ring.pop queues.(0) in
            in_queue.(id) <- false;
            if dirty.(id) then (
              dirty.(id) <- false;
              t.ctr.c_seeded <- t.ctr.c_seeded + 1);
            run_one id)
          else go := false
        done)
    in
    (* A [Conflict] leaves the seed slots past the cursor and the queue's
       members marked; an exception (a BAGUETTE_DEBUG check, an attribution failure)
       can leave anything. Both are cleared here, so the next call starts all false. *)
    (match loops () with
    | () ->
        for i = 0 to t.heap_len - 1 do
          dirty.(t.heap.(i)) <- false
        done;
        t.heap_len <- 0;
        clear_queues ();
        if queue == t.fifo then t.fifo_busy <- false
    | exception e ->
        Array.fill dirty 0 n false;
        t.heap_len <- 0;
        Array.fill in_queue 0 n false;
        if queue == t.fifo then (
          Ring.clear queue;
          t.fifo_busy <- false);
        raise e);
    (* Reset the low-water mark HERE, at the end of the call, and not only at its start:
       the next call must see the pops since this call RETURNED. Read only at the start,
       the mark would still stand at this call's starting length, below every fixpoint
       recorded at the end of it, and the next call would drop that record and fall back
       to the full seed -- conservative, so never wrong, but it threw away most of the
       gain on mario until it was measured (D-0098). [propagate] never pops, so this
       read loses nothing. *)
    (match t.seen with
    | Some (s, h) when s == store -> ignore (Store.take_low_water store h)
    | _ -> ());
    match !conflict with
    | Some c -> Conflict c
    | None when !stopped ->
        (* Stopped: not a fixpoint, so neither the I-P2 check nor the fixpoint record
           below. The next
           call (there is none in a solve: the search is ending) would reseed from the
           last recorded fixpoint, exactly as after a [Conflict]. *)
        raise Stopped
    | None ->
        (* I-P2, checked rather than asserted in a comment. Only on the no-failure
           return: I-P2 says nothing about a [Conflict], and re-running propagators
           against a store that has already failed would be meaningless. *)
        if Debug.enabled then check_fixpoint t store;
        (* Record this state as a joint fixpoint, for the incremental seed. Every instance
           is at its fixpoint here (I-P2); one not known at the fixpoint the seed started
           from is born now. A record at the same length is the same state, so it is
           replaced. *)
        if t.incremental then (
          let e = t.epoch + 1 in
          t.epoch <- e;
          (* Every id with [born > since_epoch] is born at [e]: [newborns] and the head
             of [births] down to [since_epoch], merged into one entry. *)
          let rec take acc = function
            | (b, ids) :: rest when b > since_epoch -> take (List.rev_append ids acc) rest
            | rest -> (acc, rest)
          in
          let merged, rest = take t.newborns t.births in
          List.iter (fun id -> t.born.(id) <- e) merged;
          t.births <- (if merged = [] then rest else (e, merged) :: rest);
          t.newborns <- [];
          let len = Store.trail_length store in
          t.fixpoints <-
            (match t.fixpoints with
            | (l, _) :: rest when l = len -> (len, e) :: rest
            | l -> (len, e) :: l));
        (* The consistency oracle, here and not in [Search]: "at a fixpoint" is a property
           this loop knows and its caller can only assume, and this is the same return
           that I-P2 is checked on, for the same reason -- both are statements about the
           state the engine has just finished producing. [Search] calls [propagate]
           exactly once per node (see its [dfs]), so a per-fixpoint check IS a per-node
           check, and the node count [oracle_nodes] reports is the search's own.

           Not on the [Conflict] arm: a failed store is not a fixpoint, the domains are
           whatever the failing propagator left behind, and "every remaining value has a
           support" is not a claim any level makes about a scene with no solutions. *)
        if Debug.consistency_enabled then check_consistency_exn t store;
        Fixpoint
