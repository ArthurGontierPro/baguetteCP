(* search.ml: the search. A depth-first walk over binary decisions ([dfs]) in which every
   decision, every pruning made under it and every backtrack is written into the VeriPB
   proof, so that the checker verifies the answer without trusting the walk (M1-T10 made
   the search proof-logged). docs/SPEC.md 3.4 governs it. The DEFAULT since D-0261 is the
   free search: the annotation's order alternating with the activity order, Luby restarts
   and phase saving (bin/main.ml fills them in); `--fixed-search` gives the annotation
   alone, else first-fail with min-value branching, depth first, no restarts. Under the
   free search the CDCL loop runs (D-0330), and since D-0367 its conflicts go to the single
   PB analysis, `C'` ([free_search_pb_defaults]: one PB row per conflict, a clause its
   degree-1 case, and since D-0371 that clause is the clause loop's minimised 1UIP clause,
   BAGUETTE_PB_CLAUSE=loop); `--no-cdcl` and `--fixed-search` keep the clause loop with PB
   rows beside.

   What is in this file, in order:
     - the node outcomes ([node], [nogood]) and the counters ([stats]) that tests, --stats
       and the time-limit summary read;
     - the branching orders: SPEC 3.4's default ([spec_order]), the annotation's orders
       ([sequence]), the two decision shapes ([Split] at a bound, [Assign] of one value),
       phase saving and the activity order;
     - [config], what the search does with a conflict, which strategies run and the
       break knobs a test sets to watch the checker reject a wrong proof, and
       [default_config];
     - the pieces a conflict uses: nogoods, the root conflict, the settle bridge
       ([bridges]), PB conflict analysis, learned constraints that propagate (a unit as a
       permanent bound, a wider clause as an engine instance), branch and bound;
     - [dfs], the search that goes back one level, and [cdcl], the CDCL loop (D-0219; the
       free search's default since D-0330, under --fixed-search --cdcl or BAGUETTE_CDCL=1),
       which can backtrack chronologically on a long jump (--chrono, D-0224);
     - [search_core], which runs the root probe (lib/core/probe.ml, BAGUETTE_PROBE=root,
       off by default, D-0250) and then [dfs] or [cdcl]; [solve] and [optimise], which
       delete every proof id the search still holds and write the conclusion.

   Restarts (SPEC 3.4, D-0137, on by default since D-0261) are the backjump the search
   already writes, taken to a level a policy chooses, so they need no proof rule of their
   own. Read the two sections below before changing how anything reaches the proof.

   ---------------------------------------------------------------------------
   How a decision enters a proof that never assumes it
   ---------------------------------------------------------------------------

   THE RULE. A decision is never written as a fact. Every pruning made inside a branch is
   written as one line (lib/core/trace.ml) that mentions no decision at all:

       rup 1 <the order literal the pruning established>
             1 ~<a bound fact the propagator read> ... >= 1 ;

   It says "these bounds imply that bound", a consequence of one model row, so it is
   globally valid. The decisions appear in exactly one line, the branch's NOGOOD (the
   clause "not all of these decisions"), written when the branch fails. The nogood is RUP
   because the checker now has the trace to propagate along: negating it asserts each
   decision as a unit, and the trace lines then re-derive the branch's prunings one row at
   a time up to the conflict. This is the form the Glasgow Constraint Solver uses, and
   D-0018 is the record (a branch nogood is RUP over the branch's own logged trace).

   The trace is written lazily: when a branch fails, by walking the trail, not at every
   pruning on every successful path. [Trace]'s header says why that is sound here and
   what would break it.

   WHY A DECISION CANNOT BE A FACT. A decision is not implied by the model, and neither
   [rup] nor [pol] can derive an unentailed literal: a bare literal in a [pol] is the
   trivial axiom [lit >= 0], and [rup] requires a genuine logical consequence (D-0009
   demonstrates this against veripb, and records that a bound fact in a [pol] needs a
   constraint id, not a literal). [a] (assumed, unchecked) is forbidden outside
   debugging (docs/PROOF-FORMAT.md section 2). [red] (redundance) does not apply either:
   it adds a constraint that preserves *satisfiability* under a witness substitution,
   and there is none for an arbitrary domain split (a solution with x=3 cannot be
   "witnessed" into one with x>=5; it may simply not exist).

   The two standard resolutions are:
     (a) every derived constraint carries the negated decision literals, so it is
         globally valid rather than valid-under-assumption;
     (b) nothing is logged inside a branch; the branch's refutation is derived only
         when it closes.
   The rule above is (a) applied *per pruning* rather than per conflict.

   History, in one paragraph. This module used to implement (b), and that was the defect
   D-0018 is about. The nogood over the active decisions was emitted as a [rup] and
   veripb rejected it, because with nothing logged inside the branch the database held
   only the model rows, and the checker was asked to re-derive a multi-row bounds
   fixpoint in one step of unit propagation, which PB unit propagation cannot do. D-0012
   (the nogood is not RUP from the model rows alone), D-0014 (decision-free lemmas help
   but do not close it) and D-0017 (SAT runs fail too, because their nogoods are checked
   as well) concluded that the nogood was *unreachable* and needed new machinery. It was
   not, and it did not: the solver already performed that fixpoint and can simply write
   down each step.

   **A conflict with no decision active** renders the propagator's own [Explanation.t] as
   a [pol] chain: D-0013's derivation of a bounds conflict (weaken out the other
   variables, divide, add), which M1-T12 made [Explanation.t] able to express. D-0018
   keeps it: where a pruning is not plain RUP over its row, the [pol] is what the trace
   line falls back on (D-0018 point 2). No such fallback was needed for any [int_lin_le]
   pruning when M1-T13 (the branching half of D-0013) was done; its hand-back report
   says what was run.

   ---------------------------------------------------------------------------
   How a decision and a backtrack become proof steps
   ---------------------------------------------------------------------------

   Branching splits on a single order-encoding literal [l = x_ge_(k+1)] for the chosen
   variable [x] at the chosen value [k] (docs/SPEC.md 3.4's default, [spec_order] below,
   is first-fail with [k = lo]: try [x = lo] -- i.e. [~l] -- before [x > lo] -- i.e.
   [l]). Which variable, which [k] and which side first are the *only* things the order
   decides, and none of them reaches anything below this paragraph: one literal, one
   level, one trace, one nogood, whatever the order says.

   Both branches run inside their own [Store] decision level, and the proof writer is
   moved to the same level with [Writer.set_level]: backtracking deletes proof lines by
   level, not reason by reason (D-0008). *Every* decision opens a level and *every*
   backtrack WIPES one, which is the sense in which "every branching decision and every
   backtrack MUST be reflected in the proof" (docs/SPEC.md 3.4) holds here. A wipe is
   [Justify.wipe_level l]: it deletes every proof line tagged at level [l] or above.
   VeriPB 3.0 has no wipe command, so the writer keeps the level tags itself and writes
   the deletions (D-0024); this file says [w] for such a wipe. Each pruning's trace line
   is tagged with the level of the trail entry that produced it, so one [w] retires
   exactly the lines whose prunings the matching [Store.backtrack] undid.

   Ordering is load-bearing and has its own [Debug.check] below: the nogood is emitted
   **before** the level it mentions is wiped. D-0018 point 4 exists because reversing
   these two is the bug someone rediscovers; gcs/solve.cc:296-297 has the same two lines
   in the same order.

   When both branches of a decision fail, their two nogoods --
     "~l" branch:  (negated ancestor decisions) \/ l
     "l"  branch:  (negated ancestor decisions) \/ ~l
   -- resolve on [l] (itself a [rup], found trivially by unit propagation against the
   two clauses, both still live in the database at that point) into the ancestor-only
   nogood, i.e. the failure is propagated exactly one level up, mirroring chronological
   backtracking. The two child nogoods are then retired with a single [w] at the level
   they were tagged with, and the combined nogood survives, tagged one level up. With
   learning on (the default, M2-L3), a nogood keeps only the decisions the conflict rests
   on, and a frame whose level it does not name skips its sibling and passes the nogood
   up unchanged: that skip is the backjump. Recursing this to the root produces, when the
   whole search space is exhausted, the empty clause -- an unconditional contradiction --
   which is exactly the id [conclusion UNSAT] cites (invariant I-S2: UNSAT is printed only
   when the proof establishes it, not on the solver's own "I looked everywhere"
   bookkeeping).

   ---------------------------------------------------------------------------
   Literal sets are tables, not lists (D-0186)
   ---------------------------------------------------------------------------

   A conflict handles sets of decision literals: the union of two child nogoods
   ([combine_nogoods]), the decisions a settle bridge protects ([bridges]) and the
   nogood literals kept for them ([dfs]). Membership in such a set is asked of a
   [Lit_tbl], keyed through [Lit.equal] itself, so the predicate is the one a list scan
   would apply, and every list a caller receives is still built in the same order, so no
   caller sees a difference. Why: each set was a list asked [List.exists Lit.equal], so a
   conflict at depth [d] cost O(d^2) literal comparisons, each a string compare of two
   variable names; on the differential lane that was a third of 2011 roster's
   instructions and half of 2018 soccer's. D-0186 (M16-file-review-T1, the core read file
   by file for costs quadratic in the tree's depth) has the profiles.

   A walk made at every node allocates nothing per element: the staged order of an
   annotated search ([sequence]) gathers a phase's live variables in one pass into a
   scratch array and copies out the live prefix, the array [Array.of_seq] gave. A
   [Debug.check] made per node or per conflict sits under [if Debug.enabled], so that
   its closure (and in [bridges] its [Printf] message) is not built when nothing checks
   it. *)

module Lit = Baguette_proof.Lit
module Writer = Baguette_proof.Writer
module Encoding = Baguette_proof.Encoding

(* A literal-keyed table through [Lit.equal], never the polymorphic compare (D-0186,
   above). It is the same table lib/core/reduce.ml and pb_analysis.ml use since D-0144
   took the quadratic list scans out of learning and PB analysis. *)
module Lit_tbl = Hashtbl.Make (struct
  type t = Lit.t

  let equal = Lit.equal
  let hash = Hashtbl.hash
end)

type assignment = (Var.t * int) list
type outcome = Sat of assignment | Unsat

(* Raised if the independently-checked solution (invariant I-S1) fails the caller's
   own [check] -- a propagator soundness bug (I-P1), never a normal outcome. [solve]
   must not paper over this by pretending UNSAT or silently retrying. *)
exception Unsound_solution of assignment

(* A run stopped by its caller's [config.stop] -- in practice `--time-limit` -- before
   the search answered (M6-T9, the time limit that stops cleanly and still reports). It is
   NOT an outcome of the search, it is the absence of one, which is why it is an exception
   and not a third [outcome] constructor: every caller that matches [Sat | Unsat] keeps
   meaning exactly what it meant.

   By the time it is raised the proof has ALREADY ENDED, validly: everything the search
   derived is on the page (its learned constraints included), every id this solve was
   handed has been deleted (I-X2: every id is deleted exactly once), and the last three
   lines are `output NONE`, the conclusion, `end pseudo-Boolean proof`. The conclusion is
   NONE on a satisfaction run (veripb reports `VERIFIED NO CONCLUSION`) and BOUNDS on an
   optimisation run (M6-T24: an interrupted run ends its proof with the strongest
   conclusion it can check), so a stopped run still yields a CHECKED record of every line
   it wrote, which is the evidence M6-T9 exists to produce.

   [best] is an optimisation run's incumbent and its objective value in model units,
   [None] for a satisfaction run or an optimisation run that found nothing. Every
   improving solution has already been printed by [b_on_solution] as it was found. Its
   value is the proof's upper bound, and the lower bound that BOUNDS needs is the
   objective's declared one, which the .opb implies: the search has derived no better one
   to cite (D-0225, the record of M6-T24). *)
exception Stopped of { best : (assignment * int) option }

(* Internal: raised at node entry by [dfs] when [config.stop] says so, and caught by
   [search_core], which re-raises it with the state the finaliser needs. Never escapes
   this module.

   [dfs] also raises it when [Engine.propagate] stops BETWEEN two
   propagator runs ([Engine.Stopped]), because [config.stop] said yes at one of the
   engine's polls. That point is as good as node entry for the finaliser, and for the
   same reasons: no propagator is mid-run, the engine never writes the proof, and this
   node has not yet written a line (its trace, its conflict line and its nogood are all
   written AFTER [propagate] returns, in [dfs]'s [Conflict] arm). What the stopped node
   leaves is trail entries whose explanations were never rendered, and the finaliser
   does not read the trail. A half-propagated node is therefore concluded NONE exactly
   as a node stopped at its entry is: NONE claims nothing about it. (This second poll is
   M6-T21's, D-0136: the time limit overshot because one node could run long.) *)
exception Limit_hit

(* A nogood: the literals of a clause already asserted into the proof, each PAIRED WITH
   THE DECISION LEVEL it negates. The pairing is the whole of what makes a backjump
   decidable locally (M2-L3, clause learning with backjumping). A frame owning level
   [lvl] skips its sibling exactly when no pair in the nogood carries [lvl]: the clause is
   then already false under the decisions ABOVE [lvl], so it refutes the sibling too.
   Recomputing the level from the literal is not available -- semantic minimisation merges
   two thresholds on one variable and keeps the DEEPER one's level, which is precisely the
   information that would be lost. See lib/core/learn.ml. *)
type nogood = (Lit.t * int) list

(* One node's outcome, before it has been reported to its own caller: a solution, or a
   nogood with the [Writer.cid] of its clause (still live in the proof), so the caller can
   drop its own most recent decision literal and re-derive the next nogood up, or a
   restart.

   [NRestart t] is the third outcome, "a restart to level [t] is under way" (D-0137
   section 1: a restart is the backjump this solver already writes, taken to a level the
   policy chooses; M10-search-strategy-T2). Every frame whose level is above [t] closes
   its level the way the backjump arm does -- step the writer down, wipe -- with no nogood
   to keep, and passes it up; the [dfs] whose node sits at level [t] re-enters that node
   with its decision stack unchanged, the move branch and bound (M5-T1) and the assignment
   decision (M7-T12) already make. It never reaches [solve]: the root's [dfs] is at level
   0 and re-enters for any [t >= 0]. Only produced when [config.restarts] is not
   [Restart.No_restarts]. *)
type node = NSat of assignment | NFail of nogood * Writer.cid | NRestart of int

(* -------------------------------------------------------- the node count (M1-T36) *)

(* The search-tree node count, kept by the search itself rather than read back out of
   the proof it wrote (M1-T36 replaced the benchmark's proxy for it, below).

   WHAT A NODE IS HERE. One node is one child dispatched by [branch], plus the root.
   [branch] explores a decision's two sides through [explore_le]/[explore_ge], and each
   of those is one visit to one node of the tree: propagation runs there, and the visit
   ends in a solution, a failure or a further decision. Counting at the dispatch rather
   than inside [dfs] is deliberate and it is what makes the count TOTAL -- the
   [Store.Conflict] arms of [explore_le]/[explore_ge] never reach [dfs], so a counter
   living in [dfs] would silently miss a node that was visited and failed.

   WHAT IT IS NOT. [bench/run_bench.sh] reported `lvl` -- the number of level markers in
   the emitted .pbp -- as a stand-in for this, and labelled it a proxy. It is a
   different number, and not by a constant factor:

     * a level marker is written per child explored AND once more when a branch steps
       back down to emit its combined nogood ([Writer.set_level] is the only thing that
       writes one), so an internal node whose two children both fail contributes THREE
       markers and TWO nodes, while one whose first child is satisfiable contributes ONE
       marker and (down that path) one node. The ratio is a property of the tree's
       shape, so it cannot be divided out;
     * a marker is a property of the PROOF. It moves when the proof's shape changes with
       the tree standing still, so it cannot test a claim of the form "the same search
       tree costs no more", which is the claim D-0026 made when it turned reasons into
       declarative data and justifications into cutting planes;
     * there is no marker at all without --proof, so the proxy is not even defined for
       a run that emits no proof.

   [decisions] counts decisions taken: one per [branch] call, which is one per internal
   node. [max_depth] is the deepest decision stack reached -- the depth of the TREE, not
   the deepest level marker in the proof.

   THE ARITHMETIC IS CHECKED, because a number nothing reads is decoration and this
   project has shipped one (M1-T48: an option found to be a no-op on every model because
   nothing tested it). Branching is binary and every decision push lands (I-D2: a
   domain's bounds are values of the domain, never holes; [check_decision_landed]
   asserts it), so:

       nodes =  2 * decisions + 1     when the tree was exhausted (Unsat)
       nodes <= 2 * decisions + 1     when it was not (Sat: the search stops at the
                                      first solution, so right siblings go unvisited)

   [solve] asserts exactly that under [Debug.check], and test/unit/test_engine.ml
   asserts it outside [Debug.check] on searches whose trees it knows. An off-by-one
   anywhere in the accounting, or a count taken at the wrong event, breaks the equality
   on every complete search. *)
(* -------------------------------------------------- the bridge record (M1-T66)

   What a settle bridge rested on, as data rather than as bytes in the proof. A BRIDGE is
   the line that carries a decision pushed at a hole onto the bound the store actually
   recorded (a decision [x >= 3] over the holes 3 and 4 settles at [x >= 5]); it is
   written by [bridges] below, where the full story is.

   The bridge is recorded here as a *derivation*: which decision it bridged, from which
   literal onto which bound, which holes the push walked over, and -- the part that
   matters for I-S4 (a line citing a hole is supported only while the hole's own line is
   live) and for clause learning (M2-L3) -- which line on the page states each of those
   holes, at which level. A test can then assert that the step was derived, in the
   vocabulary of the derivation rather than of the emitted text. [br_unnamed] is the
   honest remainder: holes the push walked over that no line this solver wrote states,
   so the bridge rests on the model's own rows for them (I-X10: every trace line is RUP
   against the .opb plus the lines before it).

   Why a record and not a check on the proof text: M1-T55 put the settle step on the
   page, and M1-T66 asked how anyone would know if it stopped being there. The answer,
   measured twice (by M1-T45, which reclaimed the hole splits [random_order] refused, and
   by the orchestrator, 2026-09-17), was: nothing would, except
   one byte-level assertion in test/unit/test_engine.ml that greps the proof text for the
   line. Disable [bridges] outright and 34/34 models still pass and every checker still
   accepts, because the settle is re-derivable from the page without it -- see the
   paragraph headed "why its absence is invisible, and what this record does about it"
   above [bridges].

   [Trace.record_citation] is called for every hole in [br_cited], so a decision settle
   now enters the same I-S4 audit as a propagator settle. Before M1-T66 it did not enter
   it at all: [Trace.emit] skips level-start entries, so a decision push gets no trace
   line and therefore recorded no citation, and the one kind of settle whose line is
   written at the *deepest* open level -- the one furthest from the holes it cites -- was
   the one kind the audit could not see. *)
type bridge = {
  br_var : string;
  br_assumed : Lit.t; (* the literal the branch assumed *)
  br_settled : Lit.t; (* the bound the trail actually recorded *)
  br_ancestors : Lit.t list;
  br_holes : int list; (* the values the push settled over, ascending *)
  br_cited : (int * Writer.cid * int) list; (* hole, its line, that line's level *)
  br_unnamed : int list; (* holes no line of ours states *)
  br_cid : Writer.cid;
  br_level : int;
}

(* Keeping every bridge of a long search would be a leak in a process that shares 15 GB
   with other sessions, and no caller needs more than the first few: a test names the
   scene it built. So the list is capped and [n_bridges] carries the true total, which is
   the number a measurement wants. *)
let bridge_cap = 256

(* Buckets for [stats.lbd_hist], the histogram the retention policy (M2-L4) is chosen
   from. Index
   [lbd_buckets - 1] is the overflow bucket, so an LBD of 16 or more is counted as 16
   rather than growing the array -- the distribution's shape is what the policy is chosen
   from, and its tail is one bucket. *)
let lbd_buckets = 17

(* ------------------------------------------- a learned unit as a GLOBAL bound (M2-L12)

   A learned clause of ONE literal, as a permanent bound tightening. M2-L12 made learned
   constraints propagate, units first; D-0052 planned it (a clause over order literals is
   a widening of bool_clause, so the wider clauses came second, as instances of
   lib/core/prop/clause.ml). Units come first because they are most of what is learned:
   over the 39 models of test/models/, instrumented at the point the clause is built
   ([stats.width_hist]), **72 of 88 learned clauses have exactly one literal**, 5 have
   two, 8 have three and 3 have four. The provisional figure D-0052 refused to build
   on -- "roughly 70, +/-5, parsed out of proof text" -- is confirmed at 72 by a counter
   that cannot mistake an [Ne] hole line for a learned clause. (Those 39 models are the
   suite of the time; it has grown since.)

   A unit 1UIP clause has backjump level 0. It is not a constraint that needs a
   propagator, a watch list, a survey or two-open logic: it is a bound that holds
   everywhere in the search tree from the moment it is derived. So it is applied
   directly, with [Store.set_lo] / [Store.set_hi], and the only machinery it needs is the
   justification every pruning needs.

   WHERE IT IS APPLIED, and why that is not "level 0" in the literal sense. The store's
   trail records changes at the level in force; it cannot write a change BELOW the
   current level, and the clause is derived deep in the tree. So [apply_globals] re-runs
   the list at the top of every [dfs] node instead, before [Engine.propagate]. The effect
   is the one a level-0 tightening would have -- the bound holds at every node from here
   on -- and the cost is one walk of a deduplicated list per node plus, at each node
   where it actually moves a bound, exactly the trail entry and trace line that pruning
   would have cost anyway. It is emphatically NOT mutable propagator state: the list only
   grows, it is never undone, and nothing in it depends on the current branch.

   THE JUSTIFICATION IS THE CLAUSE ITSELF, [Explanation.Clause [g_lit]], which renders as
   `rup g_lit >= 1`. That is reverse unit propagation in one step against the learned
   constraint [Learn.introduce] put on the page -- negating the target falsifies that
   constraint outright. Which is exactly why [register_learned] below calls
   [Retention.cite]: the line is RUP only while the constraint is LIVE, so the retention
   database must not evict a constraint something still cites (D-0052's "new
   obligation"; D-0051, which gave every learned constraint one owner and found keeping
   everything best while nothing propagated a learned constraint, lists this change as
   what would reverse that finding). *)
type global = {
  g_lit : Lit.t; (* the unit literal, as it appears in the learned clause *)
  g_cid : Writer.cid; (* the learned constraint the [rup] rests on *)
  g_var : Var.t;
  g_pos : bool; (* true: the literal is [x >= g_k]; false: [x <= g_k - 1] *)
  g_k : int;
  g_decl_lo : int;
  g_decl_hi : int;
  g_fact : Reason.fact; (* what applying it concludes (D-0043: a reason's conclusion) *)
  g_expl : Explanation.t;
      (* Built ONCE per global and shared, because lib/core/justify.ml memoises on
         physical identity: one `rup` per decision level per unit, cited again
         afterwards, exactly as lib/core/prop/clause.ml shares its own. *)
}

(* The per-solve state of the opt-in search strategies of D-0137 (restarts, phase
   saving, the activity order; M10-search-strategy) -- the restart policy's counters, the
   saved phases, the activity scores. Built by [search_core] from [config] and
   [None] unless one of them was asked for, so that the default search takes not one
   extra branch through any of it. *)
type strat = {
  st_restart : Restart.t;
  st_phase : Phase.t option;
  st_activity : Activity.t option;
      (* the activity scores (M10-T3, the VSIDS-style activity order), when the order is
         [Activity_order] or [Alternate] *)
  st_guide : Guide.t option;
      (* The incumbent as a guide (BAGUETTE_OPT=phase|lns|lns2, D-0303, lib/core/guide.ml):
         the solution phase and the neighbourhoods. [None] when the mode is off (lns2 is the
         default, D-0312) or the solve is not an optimisation, and then nothing below reads
         it. *)
  st_reuse : bool;
      (* Partial restarts by the trail-reuse rule (D-0137 section 1.1: a restart keeps the
         decisions the activity order would take again); only ever [true] with
         [Activity_order], where the rule is defined. *)
  st_alternate : bool;
      (* The order alternates the annotation (even restart runs) and the activity (odd
         runs), [alternate]; read by BAGUETTE_JUMP_REUSE ([reuse_back]). *)
  mutable st_lbd : int option;
      (* The LBD of the clause learned at the conflict being handled, set by
         [learn_at_conflict] and consumed by the restart decision in [dfs]'s conflict
         arm. [None] there means nothing was learned, and then no restart is taken. *)
}

type stats = {
  mutable strat : strat option;
  mutable restart_unexplored : int;
  mutable restart_targets : int;
  (* [restart_unexplored]: second children a restart left undispatched -- a split frame
     unwound while its FIRST child was running (M10-T2, restarts). M1-T36's identity
     counts that child as dispatched, so [stats_expected_nodes] subtracts this. 0 without
     restarts.
     [restart_targets]: the sum of the levels restarts kept (0 for a full restart), so
     the mean kept prefix of the trail-reuse rule is this over the restart count
     (M10-T3). *)
  mutable nodes : int;
  mutable conflicts : int;
      (* M6-T9: nodes whose propagation (or a learned unit) failed, at ANY level, the
         root's included. Read by --stats and by the --time-limit summary line; nothing
         inside the search reads it. *)
  mutable decisions : int;
  mutable max_depth : int;
  mutable n_bridges : int;
  mutable bridges_rev : bridge list;
  (* ----------------------------------------------- clause learning, backjumps (M2-L3) *)
  mutable skipped : int;
      (* Siblings NOT explored because the branch's nogood was already false without
         this level's decision. The M1-T36 identity is stated over it below; a backjump
         that reported no skip would be a backjump that did not happen. *)
  mutable assigns : int;
      (* Assignment decisions taken ([branch_assign], the [x = m] decision shape of
         M7-T12). Counted separately from [decisions] because such a decision is NOT a
         binary internal node: it opens two levels, dispatches ONE child, and continues as
         a re-entry of the node it was taken at rather than as a sibling. The M1-T36
         identity is corrected by exactly [3 * assigns] below and stays an equality. *)
  mutable assign_backjumps : int;
      (* Assignment decisions discharged by the backjump arm -- the child's nogood
         named neither assignment level, so the node was refuted outright and the value
         was never removed. NOT a [skipped]; see [branch_assign]'s backjump arm. *)
  mutable assign_clauses_rev : Writer.cid list;
      (* The assignment clauses emitted at LEVEL 0, newest first, and the whole
         of who owns them (I-X2). An assignment clause is filed at the level of the node
         that took the decision, so at every level above 0 the frame owning that level
         wipes it on the way out, exactly as it wipes a child nogood. Level 0 is never
         wiped, so those are retired by [retire_assign_clauses] at the end of the search,
         beside the trace's own permanent lines. *)
  mutable n_learned : int; (* 1UIP clauses put on the page *)
  mutable n_converts : int;
      (* ...of which [Learned.to_linear_row] would accept (it refuses a threshold strictly
         inside an integer's ladder). This was the fork D-0044's amendment posed: restrict
         the cut to the shapes that convert (i), or accept a proof-only learned
         constraint (ii). M2-L3 took (ii), and since M2-L13 a learned row propagates
         whether or not it converts, so this is a MEASUREMENT only: lib/core/learn.ml's
         header has the history, and the retention policy (M2-L4) read the number. *)
  mutable learned_rev : Writer.cid list;
      (* Every id [Learn.introduce] and [Pb_analysis.introduce] handed back, newest
         first. AN AUDIT TRAIL, NOT A DELETION LIST -- M2-L4 took that job away from it,
         and the distinction is the whole of lib/core/retention.ml's section 1. Deleting
         from this list is deleting every id ever introduced, which double-deletes
         anything the retention policy already evicted; [db] holds what is still live and
         is what [solve] sweeps. Kept because "how many distinct ids did this search
         introduce" is what test (a)'s exactly-once audit counts against. *)
  mutable db : Retention.t;
      (* M2-L4: the learned-constraint database and the SOLE owner of a learned id's
         lifetime. Replaced at [solve] entry with one built from [config.retention];
         [stats_create] gives it the default so that a [stats] used without a [solve] --
         which several tests do -- is still well formed. *)
  mutable lbd_hist : int array;
      (* M2-L4. Index i counts learned CLAUSES whose LBD is i, with index [lbd_buckets-1]
         the overflow bucket. A histogram rather than a list because the retention policy
         is chosen from the DISTRIBUTION and this is O(1) memory on a search of any
         depth. Clause path only: the PB path's rows have no LBD of their own -- see
         [Retention]'s header for what they are scored on instead. *)
  mutable width_hist : int array;
  (* Index i counts learned CLAUSES of exactly i literals, with index
     [lbd_buckets-1] the overflow bucket -- the same bucketing as [lbd_hist] because
     the two are read side by side and a clause cannot have more literals than it has
     levels plus one anyway.

     This exists because D-0052 marked the figure its own sequencing rests on --
     "roughly 70 of 88 learned clauses are unit" -- as PROVISIONAL, +/-5, having
     extracted it by parsing level-0 `rup` lines out of proof TEXT, which also catches
     [Ne] hole lines and every other level-0 `rup`. A counter incremented where the
     clause is built cannot catch anything else: it counts exactly the clauses
     [Learn.at_conflict] returned and [Learn.introduce] put on the page. Width 1 is
     the population step 1 acts on -- a unit clause has backjump level 0 and is a
     permanent global bound tightening. (This counter was M2-L12's step 0.) *)
  (* -------------------------------- learned units and clauses that propagate (M2-L12) *)
  mutable globals_rev : global list;
      (* Learned units, newest first, DEDUPLICATED by literal. Replaced at [solve] entry
         for the reason [db] is. Deduplication matters here and not for the clause
         instances below: one model (width_sat_depth) derives 49 of the suite's 72 units,
         many of them the same bound twice, and this list is walked at every node. *)
  mutable globals_fwd : global list;
      (* [List.rev globals_rev], kept beside it by [push_global] so [apply_globals] does
         not reverse the list at every node. D-0140 inventoried the costs that grow with
         the run (its row S6 is this reversal) and D-0152 removed the search's
         per-node ones. *)
  mutable n_global_prunes : int;
      (* Times applying a global actually MOVED a bound. This is the counter that says
         whether step 1 did anything: a learned unit that never prunes is a learned unit
         the search had already re-derived for itself. *)
  mutable n_global_conflicts : int; (* ...and times it refuted the node outright *)
  mutable n_global_declined : int;
      (* Units this search could not apply -- a [Lit.Eq] literal (the direct encoding has
         no bound to move, and D-0019 point 3 and D-0052 both say not to reach for an
         interior removal, then [Store.remove_with_facts], now [Store.remove]) or a name
         the encoding does not declare. Counted
         rather than silently skipped, because "step 1 captured the unit population" is a
         claim this number can refute. *)
  mutable n_clause_instances : int;
      (* Multi-literal learned clauses (M2-L12 step 2) registered with the engine as
         [Clause.Learned_clause] instances. *)
  mutable n_clause_declined : int;
  (* ...and those [Clause.of_lits] refused, for the same two reasons as
     [n_global_declined]. *)
  (* ------------------------------------------ learned PB rows that propagate (M2-L13) *)
  mutable n_pb_instances : int;
      (* Learned PB ROWS registered with the engine as [Pb.Learned_pb] instances -- the
         solving-side object of D-0054, which separated a proof line from a propagation
         explanation (lib/core/prop/pb.ml). Distinct from [n_clause_instances], which
         counts the degree-1 case arriving by the M2-L3 clause path; a conflict can
         contribute to both, because both objects are learned from it. *)
  mutable n_pb_inst_declined : int;
      (* ...and the rows [Pb.of_terms] refused: a [Lit.Eq] literal, or a name the
         encoding does not declare. Same two reasons as [n_global_declined], counted
         rather than silently skipped for the same reason. *)
  mutable learned_kinds : Bytes.t;
      (* One byte per engine id at or above
         [first_learned_id], saying which kind of learned instance has that id
         ([kind_pb], [kind_clause], or [kind_none]). Read by [count_learned_activity] to
         tell a pruning made by a learned PB row from one made by a learned clause, at
         every trail entry of every node. It replaced two id LISTS ([pb_inst_ids_rev],
         [clause_inst_ids_rev]) walked by a polymorphic [List.mem] per entry, which made
         every node pay for the size of the learned database. An array indexed by id is
         never iterated, so the determinism argument the lists were kept for (no
         [Hashtbl] iteration in a solve) holds for it as it held for them. (D-0152, row
         S1 of D-0140's inventory; M11-complexity-T4.) *)
  mutable n_pb_prunes : int;
      (* Bounds actually MOVED by a learned PB instance. This is the counter M2-L13
         turns on and the one M2-L12 reported as 0 for the clause path: an instance with
         no prunings is a propagator that exists and does nothing, which is the result
         D-0054 reinterpreted. Counted off the TRAIL (whose entries carry the pushing
         instance in its [prop] field since M2-T7) rather than by the propagator, which
         has no stats. *)
  mutable n_pb_inst_conflicts : int; (* ...and conflicts one reported outright *)
  mutable n_clause_prunes : int; (* the same two, for the M2-L12 clause instances *)
  mutable n_clause_inst_conflicts : int;
  mutable first_learned_id : int;
      (* [Engine.next_id] at [solve] entry: every instance id at or above it was
         registered mid-search by this row or by M2-L12, and every id below it is a model
         row's. The engine only ever appends ([Engine.add]), which is what makes the
         range test sound; [Search]'s own comment on why the engine cannot be reset
         between solves is the other half of that. *)
  mutable i_s4_supports : int; (* hole lines the learned clauses' derivations rest on *)
  mutable i_s4_crossings : int; (* ...of which sit above level 0 -- data, not a fault *)
  mutable i_s4_broken_rev : string list; (* ...of which were already retired: faults *)
  mutable n_min_dropped : int;
  (* Literals semantic minimisation removed from a nogood. A reduction that never
     fires is a reduction whose break lane cannot redden, which is why it is counted
     rather than assumed to be doing something. *)
  (* -------------------------------------------------- PB conflict analysis (M2-L6) *)
  mutable n_pb_attempts : int;
      (* Conflicts PB analysis was asked about. The denominator of the fallback rate, and
         NOT [n_learned]: a conflict at no decision level is never analysed at all. *)
  mutable n_pb_learned : int; (* ...of which produced a PB row that went on the page *)
  mutable n_pb_fallback : int;
      (* ...of which handed the conflict back to the M2-L3 clause path. This is the
         counter docs/ROADMAP.md M2-L6 test (b) exists for: the clause path is permanent
         (D-0044), so a build that ALWAYS fell back would look green in every other
         measure the suite has. It cannot look green in this one. *)
  mutable n_pb_steps : int; (* pivots eliminated, over all successful analyses *)
  mutable n_pb_converts : int;
      (* ...of which [Learned.to_linear_row] accepts. Measured against the clause path's
         [n_converts], which is the comparison lib/core/pb_analysis.ml's "why the PB row
         can propagate where the clause cannot" makes and does not assume.

         NOT "of which could be a runtime instance", which is what this comment said
         until M2-L4 measured it. The EMPTY CONTRADICTION converts -- to a zero-term
         [Linear] that propagates nothing -- and is counted here. Suite-wide on
         2026-09-18: 36 conversions of 38 learned rows, of which **10 are the empty
         contradiction** (backjump_lineq_unsat 3, near_limit_unsat 3, offset_unsat 4), so
         26 could actually propagate. Read this beside [n_pb_nondegenerate], which is the
         counter that can tell them apart, and see bin/main.ml's block above `pb-nondeg`.
         The counter is left as it is on purpose: test_ladder.ml's degenerate control pins
         that it CANNOT make the distinction, which is the property M2-L11 (the ladder
         lift, below) established. *)
  mutable n_pb_stronger : int;
  (* ...of which convert where the SAME conflict's clause does not. This is test (a)
     as a counter: the number of times this row did something M2-L3 could not -- with
     [n_pb_converts]'s caveat above inherited in full, because it is the same predicate.
     Suite-wide 36, of which the same 10 are vacuous. *)
  (* ------------------------------------- the ladder lift in PB analysis (M2-L11) *)
  mutable n_pb_nondegenerate : int;
      (* Learned PB rows that are NOT the empty contradiction, i.e. that still carry at
         least one literal. This is docs/ROADMAP.md M2-L11 test (b) and it is the number
         the whole row turns on. A counter that cannot tell a contradiction from an
         inequality cannot report an improvement, so this one exists to be quoted BESIDE
         [n_pb_stronger] and never instead of it.

         AND IT IMMEDIATELY CORRECTED THE RECORD. M2-L6 reported "pb-stronger 36 of 36,
         and every one of those 36 is the degenerate case". That is not what the suite
         says: re-measured 2026-09-18 over the same 38 models, 26 of those 36 carry
         literals. The degenerate ones are the int_lin_eq family -- backjump_lineq_unsat
         (3), near_limit_unsat (3), offset_unsat (4) -- where the two halves of an
         equality add to 0 >= k in ONE elimination, which is exactly the family M2-L6's
         own test (a) inspected. width_sat_depth alone contributes 24 non-degenerate rows,
         of the shape `+2 a_ge_1 ... +2 a_ge_99 >= 98`. So the generalisation ran from one
         family to the suite, and it stood because nothing counted. *)
  mutable n_pb_lifted : int;
      (* Analyses in which at least one elimination resolved against the model row PLUS a
         ladder chain (lib/core/ladder.ml) rather than the model row alone. 0 means this
         build is behaviourally M2-L6: the lift is a RETRY after the bare row fails, so a
         build in which it never fires derives exactly what M2-L6 derived. That is what
         makes this counter the one that says whether M2-L11 is doing anything. *)
  mutable n_pb_rungs : int;
      (* ...and how many ladder rows those analyses cited in total. Separate from
         [n_pb_lifted] because one analysis can climb many rungs, and a build that lifts
         often but one rung at a time is a different thing from one that lifts rarely and
         far. *)
  mutable pb_rows_rev : Pb_analysis.t list;
      (* The PB rows learned, newest first, capped. Kept so a test can run the ORACLE on
         what a real solve actually derived -- test (e) -- instead of on a scene built to
         make the oracle pass. Capped for the reason [bridges_rev] is. *)
  mutable pb_fallback_rev : string list;
  (* Why, newest first, capped. A rate with no breakdown behind it cannot be acted
     on, and the breakdown is what says whether the traffic is [No_row] (expected,
     D-0044) or [Not_conflicting] (a finding about the reduction). *)
  (* -------------- which levels license the backjump: closure or PB row (M2-L15) *)
  mutable n_level_compared : int;
      (* Conflicts at which BOTH a decision closure and a PB row were obtained, so the
         two level sets could be put side by side. The denominator of everything below,
         and it is neither [n_learned] nor [n_pb_learned]: a conflict that falls back has
         no PB set, and one under no decision has no closure. *)
  mutable n_level_same : int; (* ...and the two sets were equal *)
  mutable n_level_narrower : int;
      (* ...and the PB row's set is a STRICT SUBSET of the closure's. THIS IS THE TRAP,
         and it is the only one of the four arms that is dangerous: a narrower set filters
         MORE literals out of the branch nogood, so it licenses a HIGHER jump than the
         closure justifies, and the clause that comes out is not entailed. Every one of
         these is a conflict at which [config.backjump_on_pb] would emit an unprovable
         nogood. See [pb_level_verdict]. *)
  mutable n_level_wider : int;
      (* ...and the closure's is a strict subset of the PB row's. Harmless as a backjump
         -- it skips less -- and interesting as data: it means the row's literals were
         falsified at levels the conflict does not actually rest on, which is what
         "the levels a derived row names are not a dependency set" looks like from the
         other side. *)
  mutable n_level_incomparable : int;
      (* ...and neither contains the other. Counted apart because "differ" would let a
         reader assume the disagreement is one-directional, and it is not. *)
  mutable n_level_assert_deeper : int;
      (* Conflicts at which the PB row's own [asserting_level] -- the SAT solver's
         backjump level, Le Berre et al.'s subject -- is strictly below the LOWEST level
         the closure names, i.e. the row would resume beneath EVERY decision the conflict
         actually rests on. That is the maximal over-jump and it is the figure the CDCL
         instinct deserves to have put next to it.

         Compared against the lowest and not the deepest ON PURPOSE. Against the deepest
         it is near-vacuous: [assertive_slack]'s postcondition already guarantees the row
         asserts at [conflict_level - 1], and the closure's deepest level is the conflict
         level, so the comparison would read 103 of 103 over the suite and mean only that
         the criterion did its job. Measured that way first; the number was 103 of 103,
         and a counter that cannot come out false is decoration. *)
  mutable n_level_pb_empty : int;
      (* Conflicts at which the learned PB row names NO level at all -- the empty
         contradiction [0 >= k] (see [n_pb_nondegenerate]), whose [levels] is [[]].

         Split out of [n_level_narrower] because it is the same arm with a different
         meaning and the worst case in it: filtering the branch nogood by the empty set
         leaves the EMPTY CLAUSE, i.e. a claim that the model is unconditionally
         unsatisfiable, emitted at a node where it is not. Folding it in with php's
         genuine partial subsets would let a reader think the dangerous arm is uniform,
         and it is not. *)
  mutable level_diffs_rev : string list;
      (* The disagreements, newest first, capped: one line each, closure set against PB
         set. Capped for the reason [pb_fallback_rev] is. *)
  mutable stopped_in_propagation : bool;
      (* The run was stopped by a poll INSIDE [Engine.propagate] (M6-T21) rather than at a
         node entry. Read by the CLI's `limit:` line and by the lane that pins the
         poll. *)
  mutable stopped_in_trace : bool;
  (* The run was stopped by a poll inside a conflict's [Trace.emit] (M6-T23, D-0149: the
     stop is also polled inside a conflict's trace and PB analysis). Read by the CLI's
     `limit:` line ([at=trace]). *)
  mutable stopped_in_analysis : bool;
  (* The run was stopped inside the 1UIP walk ([Analysis], through [Deadline.poll], D-0278:
     a walk over wide rows ran for 100 s with nothing asking). Read by the CLI's `limit:`
     line ([at=analysis]). A [Deadline.Stop] from a propagator's own loop sets
     [stopped_in_propagation]. *)
  (* ------------- where a search resumes after a conflict, both searches (D-0219) *)
  mutable cdcl_run : bool;
      (* This solve ran the CDCL loop ([cdcl], D-0219, M19-config-T10) rather than [dfs].
         M1-T36's identity is a statement about a binary tree walked once, which the CDCL
         loop does not build, so [stats_consistent] answers [true] for such a run instead
         of a false alarm. *)
  mutable lo_resumes : int;
      (* Conflicts after which the search went on below the root: the frame that explores
         a second child ([dfs]), or the level the CDCL loop backjumps to. *)
  mutable lo_skipped : int;
      (* Over those, the levels skipped: in [dfs], the siblings left unexplored between
         the conflict and the resume ([skipped] and [assign_backjumps]); in the CDCL loop,
         the levels undone beyond the chronological one, [d - 1 - b] for a conflict at
         level [d] that backjumps to [b]. 0 on every resume of a search that never
         backjumps. *)
  mutable lo_skip_mark : int; (* [skipped + assign_backjumps] at the pending conflict *)
  mutable lo_far : int; (* resumes with [lo_skipped] > 0 *)
  mutable lo_jump_max : int;
  mutable lo_checked : int;
      (* Learned clauses evaluated at the resume point, against the store as it stands
         there, before anything is propagated. *)
  mutable lo_asserting : int;
      (* Of those, the ones with every literal false but one, and that one unassigned:
         the clause is UNIT where the search resumes. *)
  mutable lo_pending : (Lit.t list * int) option;
      (* The last learned clause and its conflict level, until a resume reads it. *)
  mutable lo_pruned : Bytes.t;
      (* Per learned instance (offset as [learned_kinds]): has it pruned at least once. *)
  mutable lo_clauses_pruning : int;
  mutable lo_pb_pruning : int;
  mutable lo_fallback : int;
      (* CDCL loop: conflicts the 1UIP walk gave no clause for (a factless conflict at the
         conflict level), refuted by the branch nogood instead ([cdcl]). *)
  mutable lo_direct : int;
      (* CDCL loop: assertions no consumer made, pushed from the clause ([cdcl]). *)
  mutable lo_chrono : int;
      (* Conflicts after which the loop went back to the level below the clause's highest
         one (chronological backtracking, D-0224, M19-config-T11) instead of jumping to
         its asserting level, the jump skipping more than [config.chrono] levels. *)
  mutable lo_repushed : int;
      (* Fallback assertions pushed again after a later backtrack left
         their nogood unit ([cdcl]'s [repush]). *)
  mutable lo_undone : int;
      (* CDCL loop (D-0328): trail entries undone beyond the chronological level, summed
         over the backjumps: the entries of the levels [b + 1 .. d - 1] a jump from [d] to
         [b] pops, which a re-descent re-derives when the order takes the same decisions
         again. 0 in [dfs]. *)
  mutable last_pb : Learned.t option;
      (* CDCL loop (D-0328): the PB row learned at the conflict being handled, when its
         instance is on the engine, for [pb_row_jump]. Set by [pb_at_conflict]. *)
  mutable lo_pb_rows : int;
      (* CDCL loop: conflicts that learned a PB row with an instance on the engine. *)
  mutable lo_pb_jumps : int;
      (* ...of which the row asserted strictly below the clause's asserting level and the
         loop went there (BAGUETTE_PB_JUMP=on, D-0328). *)
  mutable lo_pb_lower : int;
  mutable lo_pb_same : int;
  mutable lo_pb_higher : int;
      (* The same conflicts, measured whatever BAGUETTE_PB_JUMP says: the row's own
         asserting level ([pb_row_jump]) strictly below the clause's, equal to it, or above
         it (no level below the conflict counts as above). *)
  mutable lo_pb_clause_reasons : int;
      (* BAGUETTE_PB_ONLY (D-0328): reasons the PB analysis took as the clause "the
         entry's facts imply the pivot" because their propagator has no row. *)
  mutable lo_pb_conflict_clauses : int;
      (* ...and conflicts it started from the clause of the conflict's facts. *)
  mutable lo_pb_ladder_reasons : int;
      (* ...and rungs it resolved through the ladder clause onto their entry's bound. *)
  mutable lo_pb_sole : int;
      (* BAGUETTE_PB_ONLY: conflicts whose only learned constraint is the PB row, the loop
         jumping where it propagates ([pb_row_jump]). *)
  mutable lo_pb_nojump : int;
      (* ...rows learned whose jump level could not be computed (a value or bit literal,
         or no level below the conflict), so the conflict also learned its clause. *)
  mutable lo_pb_nojump_lits : int; (* ...of which the row holds a value or bit literal. *)
  mutable lo_pb_declined : int; (* ...rows whose runtime instance was declined, idem. *)
  mutable lo_pb_capped : int;
      (* D-0352: rows over BAGUETTE_PB_PROPAGATE_MAX not stated under BAGUETTE_PB_ONLY, the
         conflict learning its clause instead. *)
  mutable lo_pb_walked : int;
      (* BAGUETTE_PB_CLAUSE=walk (D-0350): conflicts learned as the clause loop learns them
         because their 1UIP walk resolved only clauses ("THE CLAUSE CASE" in [cdcl]). *)
  mutable lo_pb_walk_rich : int;
      (* ...walks made and not taken: an entry resolved had a row richer than a clause. *)
  mutable lu_walk_entries : int;
  mutable lu_cls_reason : int;
  mutable lu_pb_reason : int;
      (* D-0398, BAGUETTE_CDCL_STATS only: under BAGUETTE_PB_CLAUSE=loop, the entries the
         whole 1UIP walk resolved, and of them those a learned clause instance or a learned
         PB row instance pushed: how often a learned constraint's pruning is a reason of a
         later conflict, by kind. Counted always (one byte load an entry), read by nothing. *)
  mutable clausal : Bytes.t;
      (* ...per instance id, whether its static PB row is no more than a clause ('\001'),
         richer ('\002'), or not yet read ('\000'). *)
  mutable ts_saved : int;
      (* BAGUETTE_TRAIL_SAVE (D-0336): trail entries put in a saved segment at a backjump,
         decisions included, and of the implied ones those whose shape is not replayed
         ([ts_shape]: a bulk entry, a settle's line, several holes). *)
  mutable ts_shape : int;
  mutable ts_kept : int; (* ...trace line ids those entries kept past the wipe. *)
  mutable ts_facts : int; (* ...facts materialised for them. *)
  mutable ts_pushed : int;
      (* Saved entries replayed (pushed, their kept lines moved to the new level), and the
         trail entries those pushes made (a fix replays as two). *)
  mutable ts_entries : int;
  mutable ts_held : int; (* ...saved entries whose claim already held when reached. *)
  mutable ts_dead : int;
      (* ...saved entries passed at a fixpoint with a fact that does not hold, or a hole
         now on a bound. *)
  mutable ts_conflicts : int; (* ...replays stopped because the claim emptied a domain. *)
  mutable ts_conf_runs : int;
  mutable ts_conf_new : int;
      (* The propagator runs of the [Engine.propagate] calls that followed a replay, and
         the trail entries they pushed: the confirmation the engine still pays (D-0336
         section 1), and what it found beyond the replay. *)
  mutable ts_reused : int;
      (* Saved entries whose facts were not materialised again because a replay pushed
         them, from the same arrays. *)
  mutable ts_unreached : int;
      (* ...saved items a later backjump (or the end) discarded before the walk reached
         them. *)
}

let stats_create () =
  {
    strat = None;
    restart_unexplored = 0;
    restart_targets = 0;
    nodes = 0;
    conflicts = 0;
    decisions = 0;
    max_depth = 0;
    n_bridges = 0;
    bridges_rev = [];
    skipped = 0;
    assigns = 0;
    assign_backjumps = 0;
    assign_clauses_rev = [];
    n_learned = 0;
    lbd_hist = Array.make lbd_buckets 0;
    width_hist = Array.make lbd_buckets 0;
    n_converts = 0;
    learned_rev = [];
    db = Retention.create ();
    globals_rev = [];
    globals_fwd = [];
    n_global_prunes = 0;
    n_global_conflicts = 0;
    n_global_declined = 0;
    n_clause_instances = 0;
    n_clause_declined = 0;
    n_pb_instances = 0;
    n_pb_inst_declined = 0;
    learned_kinds = Bytes.empty;
    n_pb_prunes = 0;
    n_pb_inst_conflicts = 0;
    n_clause_prunes = 0;
    n_clause_inst_conflicts = 0;
    first_learned_id = max_int;
    i_s4_supports = 0;
    i_s4_crossings = 0;
    i_s4_broken_rev = [];
    n_min_dropped = 0;
    n_pb_attempts = 0;
    n_pb_learned = 0;
    n_pb_fallback = 0;
    n_pb_steps = 0;
    n_pb_converts = 0;
    n_pb_stronger = 0;
    n_pb_nondegenerate = 0;
    n_pb_lifted = 0;
    n_pb_rungs = 0;
    pb_rows_rev = [];
    pb_fallback_rev = [];
    n_level_compared = 0;
    n_level_same = 0;
    n_level_narrower = 0;
    n_level_wider = 0;
    n_level_incomparable = 0;
    n_level_assert_deeper = 0;
    n_level_pb_empty = 0;
    level_diffs_rev = [];
    stopped_in_propagation = false;
    stopped_in_trace = false;
    stopped_in_analysis = false;
    cdcl_run = false;
    lo_resumes = 0;
    lo_skipped = 0;
    lo_skip_mark = 0;
    lo_far = 0;
    lo_jump_max = 0;
    lo_checked = 0;
    lo_asserting = 0;
    lo_pending = None;
    lo_pruned = Bytes.empty;
    lo_clauses_pruning = 0;
    lo_pb_pruning = 0;
    lo_direct = 0;
    lo_fallback = 0;
    lo_chrono = 0;
    lo_repushed = 0;
    lo_undone = 0;
    last_pb = None;
    lo_pb_rows = 0;
    lo_pb_jumps = 0;
    lo_pb_lower = 0;
    lo_pb_same = 0;
    lo_pb_higher = 0;
    lo_pb_clause_reasons = 0;
    lo_pb_conflict_clauses = 0;
    lo_pb_ladder_reasons = 0;
    lo_pb_sole = 0;
    lo_pb_nojump = 0;
    lo_pb_declined = 0;
    lo_pb_nojump_lits = 0;
    lo_pb_capped = 0;
    lo_pb_walked = 0;
    lo_pb_walk_rich = 0;
    lu_walk_entries = 0;
    lu_cls_reason = 0;
    lu_pb_reason = 0;
    clausal = Bytes.empty;
    ts_saved = 0;
    ts_shape = 0;
    ts_kept = 0;
    ts_facts = 0;
    ts_pushed = 0;
    ts_entries = 0;
    ts_held = 0;
    ts_dead = 0;
    ts_conflicts = 0;
    ts_conf_runs = 0;
    ts_conf_new = 0;
    ts_reused = 0;
    ts_unreached = 0;
  }

let stats_learned s = List.rev s.learned_rev
let stats_db s = s.db

(* The LBD histogram (read by the retention work, M2-L4) as [(lbd, count)], ascending,
   empty buckets dropped. The last bucket is the overflow one, so a pair [(16, n)] means
   "16 or more". *)
let stats_lbd s =
  Array.to_list (Array.mapi (fun i n -> (i, n)) s.lbd_hist)
  |> List.filter (fun (_, n) -> n > 0)

(* The learned-CLAUSE WIDTH histogram as [(width, count)], ascending,
   empty buckets dropped, last bucket overflow. Same shape as [stats_lbd]. *)
let stats_width s =
  Array.to_list (Array.mapi (fun i n -> (i, n)) s.width_hist)
  |> List.filter (fun (_, n) -> n > 0)

(* The learned units in force (the globals above), oldest first, as their literals. A test
   reads this to name the bound it expects to have moved. *)
let stats_globals s = List.rev_map (fun g -> g.g_lit) s.globals_rev

(* -------------------------------------------------- PB analysis's counters (M2-L6) *)

(* The same cap and the same reason as [bridge_cap]: keeping every reason of a long
   search would be a leak in a process that shares 15 GB, and no caller needs more than
   the first few. The RATE is computed from [n_pb_fallback], which is uncapped. *)
let pb_reason_cap = 64
let stats_pb_fallbacks s = List.rev s.pb_fallback_rev
let stats_pb_rows s = List.rev s.pb_rows_rev

(* The level-set disagreements of [n_level_narrower] and its siblings, oldest first. Same
   shape and same cap as [stats_pb_fallbacks], and read for the same reason -- a rate with
   no breakdown behind it cannot be acted on. *)
let stats_level_diffs s = List.rev s.level_diffs_rev

(* The fraction of analysed conflicts that fell back to the clause path, in [0., 1.].
   [0.] when nothing was analysed -- which is honestly "no fallbacks happened", and a
   caller that needs to tell that apart from "none of the many attempts fell back" has
   [n_pb_attempts] to look at. *)
let stats_pb_fallback_rate s =
  if s.n_pb_attempts = 0 then 0.
  else float_of_int s.n_pb_fallback /. float_of_int s.n_pb_attempts

let stats_i_s4_broken s = List.rev s.i_s4_broken_rev

(* The bridges this search derived, oldest first, up to [bridge_cap] of them. *)
let stats_bridges s = List.rev s.bridges_rev

let record_bridge s b =
  s.n_bridges <- s.n_bridges + 1;
  if s.n_bridges <= bridge_cap then s.bridges_rev <- b :: s.bridges_rev

(* The kind of the learned instance with engine id [id], kept in
   [learned_kinds] at [id - first_learned_id]. The table grows by doubling, so
   registering costs amortised O(1), and an id outside it is [kind_none]. *)
let kind_none = '\000'
let kind_pb = '\001'
let kind_clause = '\002'

let learned_kind s id =
  let i = id - s.first_learned_id in
  if i < 0 || i >= Bytes.length s.learned_kinds then kind_none
  else Bytes.unsafe_get s.learned_kinds i

let set_learned_kind s id k =
  let i = id - s.first_learned_id in
  if i >= 0 then (
    let n = Bytes.length s.learned_kinds in
    if i >= n then (
      let b = Bytes.make (Stdlib.max (i + 1) (Stdlib.max 64 (2 * n))) kind_none in
      Bytes.blit s.learned_kinds 0 b 0 n;
      s.learned_kinds <- b);
    Bytes.set s.learned_kinds i k)

(* ------------------------------ what a learned clause does at the resume (D-0219)

   What a learned clause does where the search resumes after its conflict, measured the
   same way on [dfs] and on the CDCL loop so that the two can be put side by side. None
   of it is read by the search; it is printed by [report_learning] under
   BAGUETTE_CDCL_STATS=1 and changes no byte of stdout or of the proof. They were added
   with the CDCL loop (M19-config-T10) to measure why [dfs] rarely jumps. *)

(* The truth of an order literal in the store as it stands: [1] true, [-1] false, [0]
   unassigned. A literal of another kind answers [0]: a learned clause has none (its
   literals are negated bound facts, [Reason.lit_of_fact]). *)
let lit_status store (l : Lit.t) =
  match l.Lit.v with
  | Lit.Ge (nm, k) -> (
      match Store.var_named store nm with
      | None -> 0
      | Some x ->
          let d = Store.get store x in
          let t = if Domain.lo d >= k then 1 else if Domain.hi d < k then -1 else 0 in
          if l.Lit.positive then t else -t)
  | Lit.Eq _ ->
      Clause.Value_clause.status_of store l (* D-0325's value and interval literals *)
  | Lit.Bit _ -> 0

(* A resume after the pending conflict, [sk] levels skipped, the store standing at the
   resume point. *)
let observe_resume stats store ~sk =
  match stats.lo_pending with
  | None -> ()
  | Some (lits, _) ->
      stats.lo_pending <- None;
      stats.lo_resumes <- stats.lo_resumes + 1;
      stats.lo_skipped <- stats.lo_skipped + sk;
      if sk > 0 then stats.lo_far <- stats.lo_far + 1;
      if sk > stats.lo_jump_max then stats.lo_jump_max <- sk;
      if lits <> [] then (
        stats.lo_checked <- stats.lo_checked + 1;
        match List.filter (fun l -> lit_status store l >= 0) lits with
        | [ l ] when lit_status store l = 0 ->
            stats.lo_asserting <- stats.lo_asserting + 1
        | _ -> ())

let dfs_skipped stats = stats.skipped + stats.assign_backjumps - stats.lo_skip_mark

let mark_pruned stats id ~pb =
  let i = id - stats.first_learned_id in
  if i >= 0 then (
    let n = Bytes.length stats.lo_pruned in
    if i >= n then (
      let b = Bytes.make (Stdlib.max (i + 1) (Stdlib.max 64 (2 * n))) '\000' in
      Bytes.blit stats.lo_pruned 0 b 0 n;
      stats.lo_pruned <- b);
    if Char.equal (Bytes.get stats.lo_pruned i) '\000' then (
      Bytes.set stats.lo_pruned i '\001';
      if pb then stats.lo_pb_pruning <- stats.lo_pb_pruning + 1
      else stats.lo_clauses_pruning <- stats.lo_clauses_pruning + 1))

(* One stderr line, under BAGUETTE_CDCL_STATS=1 only: stderr is otherwise silent unless
   --time asks for timings, and the model tests enforce that (M1-T49). *)
let report_learning_enabled =
  match Sys.getenv_opt "BAGUETTE_CDCL_STATS" with Some ("1" | "on") -> true | _ -> false

let report_learning s =
  Phase.Descent.report ~loop:s.cdcl_run;
  if report_learning_enabled then
    Printf.eprintf
      "cdcl-stats: loop=%s nodes=%d decisions=%d conflicts=%d learned=%d resumes=%d \
       skipped=%d far=%d jump_max=%d asserting=%d/%d clause_instances=%d \
       clauses_pruning=%d pb_instances=%d pb_pruning=%d units=%d unit_prunes=%d \
       direct=%d fallback=%d chrono=%d repushed=%d undone=%d pb_rows=%d pb_jumps=%d \
       pb_lower=%d pb_same=%d pb_higher=%d pb_clause_reasons=%d pb_conflict_clauses=%d \
       pb_ladder_reasons=%d pb_sole=%d pb_nojump=%d pb_nojump_lits=%d pb_declined=%d \
       ts_saved=%d ts_shape=%d ts_kept=%d ts_facts=%d ts_pushed=%d ts_entries=%d \
       ts_held=%d ts_dead=%d ts_conflicts=%d ts_unreached=%d ts_conf_runs=%d \
       ts_conf_new=%d ts_reused=%d\n\
       %!"
      (if s.cdcl_run then "cdcl" else "dfs")
      s.nodes s.decisions s.conflicts s.n_learned s.lo_resumes s.lo_skipped s.lo_far
      s.lo_jump_max s.lo_asserting s.lo_checked s.n_clause_instances s.lo_clauses_pruning
      s.n_pb_instances s.lo_pb_pruning (List.length s.globals_rev) s.n_global_prunes
      s.lo_direct s.lo_fallback s.lo_chrono s.lo_repushed s.lo_undone s.lo_pb_rows
      s.lo_pb_jumps s.lo_pb_lower s.lo_pb_same s.lo_pb_higher s.lo_pb_clause_reasons
      s.lo_pb_conflict_clauses s.lo_pb_ladder_reasons s.lo_pb_sole s.lo_pb_nojump
      s.lo_pb_nojump_lits s.lo_pb_declined s.ts_saved s.ts_shape s.ts_kept s.ts_facts
      s.ts_pushed s.ts_entries s.ts_held s.ts_dead s.ts_conflicts s.ts_unreached
      s.ts_conf_runs s.ts_conf_new s.ts_reused;
  (* D-0350, under BAGUETTE_PB_CLAUSE=walk or walkrow only (both are 0 otherwise, and
     nothing printed) *)
  if report_learning_enabled && s.lo_pb_walked + s.lo_pb_walk_rich > 0 then
    Printf.eprintf "pb-walk: walked=%d rich=%d\n%!" s.lo_pb_walked s.lo_pb_walk_rich;
  (* D-0398: what the learned constraints do later, by kind: prunings, conflicts they report
     outright, and entries of theirs a later conflict's 1UIP walk resolves (the last under
     BAGUETTE_PB_CLAUSE=loop only, 0 otherwise). *)
  if report_learning_enabled then
    Printf.eprintf
      "learned-use: cls_inst=%d pb_inst=%d cls_prune=%d pb_prune=%d cls_confl=%d \
       pb_confl=%d walk_entries=%d cls_reason=%d pb_reason=%d\n\
       %!"
      s.n_clause_instances s.n_pb_instances s.n_clause_prunes s.n_pb_prunes
      s.n_clause_inst_conflicts s.n_pb_inst_conflicts s.lu_walk_entries s.lu_cls_reason
      s.lu_pb_reason;
  if report_learning_enabled && s.lo_pb_capped > 0 then
    Printf.eprintf "pb-capped: %d\n%!" s.lo_pb_capped

(* The node count M1-T36's identity predicts (above [type stats]), widened term by term
   and never relaxed to an inequality, which would stop catching the off-by-one it
   exists for, on every search.

   Clause learning (M2-L3) widens it by exactly one term. Branching is
   still binary and every push still lands; what changed is that a backjump dispatches
   ONE child at an internal node instead of two, and [skipped] counts each time it did.
   With learning off [skipped] is 0 and this is M1-T36's equation unaltered.

   The assignment decision (M7-T12) widens it by exactly one more term. An assignment
   decision bumps [decisions] by 2 (it opens two levels, [x >= m] and [x <= m], each a
   real decision the nogood machinery sees) but dispatches ONE child: the sibling is a
   RE-ENTRY of the same node, which -- as M5-T1 already established for the
   branch-and-bound re-entry -- is not a node [branch] dispatched and is not counted.
   So an assignment contributes 1 node where the equation expects 4, and [3 * assigns]
   is the correction. With no [indomain_median] in the model [assigns] is 0 and this is
   the M2-L3 equation unaltered.

   Restarts subtract [restart_unexplored]: a split frame unwound by a restart while its
   first child ran dispatched one child where the identity counts two. *)
let stats_expected_nodes s =
  (2 * s.decisions) + 1 - s.skipped - (3 * s.assigns) - s.restart_unexplored

(* Restarts taken, 0 when restarts are off. *)
let stats_restarts s =
  match s.strat with None -> 0 | Some st -> Restart.restarts st.st_restart

let stats_phase s =
  match s.strat with Some { st_phase = Some p; _ } -> Some p | _ -> None

let stats_activity s =
  match s.strat with Some { st_activity = Some a; _ } -> Some a | _ -> None

let stats_guide s =
  match s.strat with Some { st_guide = Some g; _ } -> Some g | _ -> None

(* Does this pair of counts satisfy the identity? [exhausted] is whether the search
   closed its whole tree. Public because [solve] checks it only under BAGUETTE_DEBUG and
   the tests must be able to check it always. A CDCL run answers [true]: it builds no
   binary tree walked once. *)
let stats_consistent s ~exhausted =
  if s.cdcl_run then true
  else if exhausted then s.nodes = stats_expected_nodes s
  else s.nodes <= stats_expected_nodes s

(* ------------------------------------------------------------- the branching order

   Which variable is branched on, at which value, and which side first. docs/SPEC.md 3.4
   fixes the default -- first-fail, indomain_min -- and [spec_order] is it; it is the
   default of [solve]. A model's search annotation replaces it with the orders built by
   [sequence] below, and the opt-in strategies wrap it (phase saving, the activity order).
   [random_order] (M2-T11, the fuzzer that randomises the branching order from its seed)
   exists because M1's whole nogood story (D-0018, and D-0021: every pruning gets a trace
   line, not only those under a decision) is a claim about *whatever* tree the search
   happens to build: the branch's own trace is what its refutation rests on, so a
   different tree is a different proof, and a fuzzer that only ever drives one tree shape
   tests one shape of that claim. It is a test facility and nothing more.

   What an order may vary is the *choice*. It may not vary the logging discipline around
   it, and it cannot: everything below this point -- one level per decision, the trace
   before the nogood, the nogood before the wipe (D-0018 point 4) -- is written once and
   is the same code for every order. If making some order verify seems to need a change
   to the emission, that is the emission relying on the fixed order, which is a finding
   and not a patch. *)

(* Every unfixed variable, in declaration order; empty exactly when everything is fixed.

   An order chooses from this array and can choose nothing else, which is what keeps
   completeness (I-S2) a property of this module rather than of the strategy it is handed:
   [dfs] reports a solution exactly when the array is empty, so a strategy decides the
   *shape* of the tree and never which leaves it has. *)
let unfixed store =
  (* The store's unfixed set read in index order ([Store.unfixed_vars], D-0376): the
     array the two passes over every domain built here before (M6-T13, D-0087), the same
     variables in the same ascending store-index order. "Unfixed" is
     [not (Domain.is_fixed d)], which agrees with [Domain.size d > 1] on every stored
     domain: I-D2 keeps both bounds members and I-D1 keeps lo <= hi, so the size is 1
     exactly when lo = hi (D-0152, row S4 of D-0140's inventory). The scan read every
     domain record at every node, 30 % of a 25 000-variable opd run's cycles (D-0375
     section 5); the set costs a bit test at each trail write that fixes or unfixes a
     variable. *)
  Store.unfixed_vars store

(* One decision. [d_split] is read as: the low branch is [x <= d_split], the high branch
   is [x >= d_split + 1], and the single order literal [x_ge_(d_split+1)] is the one thing
   the two branches disagree about -- so the two child nogoods still resolve on exactly
   one literal, as they always did. [d_split] must lie in [lo, hi), which makes both
   pushes strictly narrowing, which is what [check_decision_landed] asserts.

   docs/SPEC.md 3.4's indomain_min is [d_split = lo] with the low side first (that branch
   then fixes [x = lo], which is what [Search] has always emitted); indomain_max would be
   [d_split = hi - 1] with the high side first. *)
type decision = { d_var : Var.t; d_split : int; d_high_first : bool }

(* ------------------------------- the assignment decision, a second shape (M7-T12)

   An ASSIGNMENT decision: "try [a_var = a_value], and if that fails carry on with
   [a_var <> a_value]". [a_value] must be strictly interior to the variable's current
   domain -- [lo < a_value < hi] and a member of it -- because at a boundary the shape
   is not needed: [x <= lo] IS [x = lo] and its sibling collapses to the single literal
   [x >= lo + 1], which is what [type decision] above already expresses exactly.
   [indomain_median] dispatches on that and is the only producer today.

   WHY THIS IS A SECOND TYPE AND NOT A THIRD FIELD. [type decision] is one order
   literal, and its two branches disagree about exactly that literal. An assignment
   disagrees about TWO: [x = m] is [x >= m /\ x <= m], and its sibling [x <> m] is the
   DISJUNCTION [x <= m-1 \/ x >= m+1] (D-0019). The sibling is therefore not an
   assumption a nogood can name, and that -- not the propagation and not the search --
   is the whole of M7-T12. The sibling is discharged by DERIVATION, not by resolution
   (D-0077): see [branch_assign].

   WHAT IT IS NOT. It is NOT two nested splits. [x >= m] then [x <= m] gives the same
   first branch, but its siblings are [x <= m-1] and [x >= m+1] explored SEPARATELY,
   and the value choice at each is then made over a domain that is not the one the
   annotation is about -- M7-T9 (the missing search strategies) measured that drift and
   refused to ship it as [indomain_median]. This shape explores ONE child and then
   RE-ENTERS the same node with the value removed, so the next value choice sees the whole
   remaining domain. *)
type assign = { a_var : Var.t; a_value : int }

(* What an order may ask for. [Split] is every value choice that predates M7-T12. *)
type choice = Split of decision | Assign of assign

(* An order is asked for a choice given the store and the non-empty array of unfixed
   variables. *)
type order = Store.t -> Var.t array -> choice

(* The [Split] a caller knows it is going to get. Tests that assert on a value choice's
   [d_split]/[d_high_first] go through this; an [Assign] has neither and saying so is
   better than a field that lies. *)
let as_split = function
  | Split d -> d
  | Assign a ->
      invalid_arg
        (Printf.sprintf
           "Search.as_split: an assignment decision (value %d) is not a split" a.a_value)

(* First-fail (docs/SPEC.md 3.4): the unfixed variable (domain size > 1) with the
   smallest domain, ties broken by declaration order (the store's variable index).

   The scan stops at the first candidate of size 2 (D-0152). Every candidate is unfixed
   ([type order] says so, and [unfixed] and both arms of [sequence] filter for it), so no
   size is below 2, and the comparison is strict, so no later candidate can replace one of
   size 2: the answer is the one the full scan gives. On a Boolean model that is the first
   candidate, where the scan read every unfixed variable at every node. *)
let first_fail store cands =
  let n = Array.length cands in
  let best = ref cands.(0) in
  let bsize = ref (Domain.size (Store.get store cands.(0))) in
  let i = ref 1 in
  while !i < n && !bsize > 2 do
    let size = Domain.size (Store.get store cands.(!i)) in
    if size < !bsize then (
      best := cands.(!i);
      bsize := size);
    incr i
  done;
  !best

(* Anti-first-fail (docs/SPEC.md 3.4; D-0083 mapped the corpus annotations baguette
   refused onto orders, this one among them, M7-T19): the unfixed variable with the
   LARGEST domain, measured exactly as [first_fail] measures it ([Domain.size], the live
   value count, holes excluded). TIES ARE BROKEN BY [first_fail]'s RULE: the comparison is
   strict, so the EARLIEST candidate in the array the caller handed over wins -- at the
   top level that is declaration order, inside a phase the annotation's array order. It is
   [first_fail] with the comparison reversed and NOTHING else changed; in particular it is
   not "first_fail's ordering reversed", which would also reverse the tie-break and pick
   the LAST of several equally large domains. *)
let anti_first_fail store cands =
  let best = ref cands.(0) in
  let bsize = ref (Domain.size (Store.get store cands.(0))) in
  for i = 1 to Array.length cands - 1 do
    let size = Domain.size (Store.get store cands.(i)) in
    if size > !bsize then (
      best := cands.(i);
      bsize := size)
  done;
  !best

(* Input order (docs/SPEC.md 3.4): the FIRST unfixed variable in the order the caller
   handed them over. [unfixed] builds its array by ascending store index, and
   `lib/flatzinc/compile.ml` builds the store in `Model.vars` order, so at the top level
   that is declaration order; inside a [phase] below it is the order the annotation's
   array wrote, which is the order `int_search(vs, input_order, ...)` actually means. *)
let input_order _store cands = cands.(0)

(* ---------------------------- `smallest` and `largest`, read as Gecode does (M7-T9)

   WHICH READING OF THE MINIZINC SPEC THESE TAKE, AND WHY. The spec's wording is
   "smallest: choose the variable with the smallest value in its domain" and "largest:
   choose the variable with the largest value in its domain". Read literally, "the
   smallest value in its domain" is that variable's domain MINIMUM and "the largest value
   in its domain" is its domain MAXIMUM, so the two are not the same comparison run
   backwards: [smallest] minimises over the candidates' domain minima, [largest]
   MAXIMISES over their domain maxima. That is also what Gecode's `INT_VAR_MIN_MIN` and
   `INT_VAR_MAX_MAX` do, which is what the MiniZinc-to-Gecode backend maps these two onto,
   so the literal reading and the reference implementation agree.

   The reading NOT taken, and it is the plausible one: "largest" as the variable with the
   largest domain MINIMUM, i.e. [smallest] with the comparison flipped and the projection
   left alone. Nothing in the spec supports it, it disagrees with Gecode, and on a
   candidate set whose domains are nested it gives a different variable -- so it is a
   different search, not a different spelling of the same one.

   Both read the CURRENT domain, not the declared one: [Store.get] is the live domain and
   every candidate is unfixed by construction ([unfixed]), so neither is looking at a
   bound the search has already pruned away. Ties go to the earliest candidate, which is
   the order the caller handed them over -- [input_order]'s rule, for the same reason.

   Neither touches the hole set. A domain's minimum and maximum are its bounds whatever
   holes sit between them ([Domain.lo] / [Domain.hi] are total and I-D2 keeps both
   members), so unlike [indomain_median] below there is nothing here that a lazily
   allocated hole set can make wrong. *)
let smallest store cands =
  let best = ref cands.(0) in
  let blo = ref (Domain.lo (Store.get store cands.(0))) in
  for i = 1 to Array.length cands - 1 do
    let lo = Domain.lo (Store.get store cands.(i)) in
    if lo < !blo then (
      best := cands.(i);
      blo := lo)
  done;
  !best

let largest store cands =
  let best = ref cands.(0) in
  let bhi = ref (Domain.hi (Store.get store cands.(0))) in
  for i = 1 to Array.length cands - 1 do
    let hi = Domain.hi (Store.get store cands.(i)) in
    if hi > !bhi then (
      best := cands.(i);
      bhi := hi)
  done;
  !best

(* docs/SPEC.md 3.4, and the default of [solve]: first-fail, min-value branching. This is
   the normative default -- what a model with NO search annotation gets, and what
   [sequence] below falls back to for the variables an annotation did not mention. *)
let spec_order store cands =
  let v = first_fail store cands in
  Split { d_var = v; d_split = Domain.lo (Store.get store v); d_high_first = false }

(* [spec_order store (unfixed store)] without the array (D-0376): [first_fail]'s scan,
   the same strict [<] and the same stop at a size of 2, over the unfixed variables read
   off the store in index order ([Store.next_unfixed]), which is the order of that array.
   The store has at least one unfixed variable (the caller's contract). *)
let spec_order_unfixed store =
  let first = Store.next_unfixed store 0 in
  if first < 0 then invalid_arg "Search.spec_order_unfixed: no unfixed variable";
  let best = ref first in
  let bsize = ref (Domain.size (Store.get store first)) in
  let i = ref (Store.next_unfixed store (first + 1)) in
  while !i >= 0 && !bsize > 2 do
    let size = Domain.size (Store.get store !i) in
    if size < !bsize then (
      best := !i;
      bsize := size);
    i := Store.next_unfixed store (!i + 1)
  done;
  let v = !best in
  Split { d_var = v; d_split = Domain.lo (Store.get store v); d_high_first = false }

(* --------------------------------------------- annotated search: phases (M7-T2)

   A FlatZinc `int_search`/`bool_search` annotation is two independent choices -- which
   variable, then how to split it -- over a NAMED SUBSET of the variables, and
   `seq_search` is a list of those consulted in order. So the order is factored the same
   way: a [var_select] picks from candidates, a [val_select] turns the pick into a
   decision, and a [phase] pairs them with the subset they govern.

   Splitting the value choice out is what makes obligation (a) of M7-T2 (honour the
   search annotations) testable at all:
   [indomain_min] and [indomain_max] produce DIFFERENT decisions on the same variable, and
   a test can assert on the decision rather than on the answer.

   These constructors live in `core` and not in `flatzinc` because [order] is core's type
   and the dependency runs one way (CLAUDE.md, "Where things are"). `compile.ml` supplies
   the subsets; it does not get to define what an order is. *)

type var_select = Store.t -> Var.t array -> Var.t
type val_select = Store.t -> Var.t -> choice

(* [d_split] must lie in [lo, hi) ([type decision]); both of these are in range because a
   candidate is by construction unfixed, so [hi > lo].

   indomain_min splits at [lo] and takes the LOW side first -- that branch fixes [x = lo].
   indomain_max splits at [hi - 1] and takes the HIGH side first -- that branch fixes
   [x = hi]. Neither is "the other one reversed": the split point moves too, because
   trying the largest value first is only one decision if the branch that assumes it
   fixes the variable. *)
let indomain_min store v =
  Split { d_var = v; d_split = Domain.lo (Store.get store v); d_high_first = false }

let indomain_max store v =
  Split { d_var = v; d_split = Domain.hi (Store.get store v) - 1; d_high_first = true }

(* ------------------------------------- `indomain_split`, a range bisection (M7-T9)

   MiniZinc: "bisect the variable's domain, excluding the upper half first". So the split
   point is the midpoint of the domain's RANGE and the LOW side goes first -- which is
   this type's native shape, and the only value choice here that is not an assignment in
   disguise: [indomain_min]/[indomain_max] are splits whose first branch happens to fix
   the variable, and this one's first branch deliberately does not.

   THE MIDPOINT IS THE RANGE MIDPOINT, NOT THE MEDIAN VALUE, and that is the spec's
   reading rather than a convenience: "bisect the domain" is the interval bisection
   Gecode's `INT_VAL_SPLIT_MIN` performs ("values not greater than the mean of the
   smallest and largest value"), and it stays the range midpoint when the domain has
   holes. [indomain_median] is the one that counts values, which is why the two are
   different annotations and not spellings of one.

   [lo + (hi - lo) / 2] rather than [(lo + hi) / 2]: OCaml's [/] truncates toward zero, so
   the second form rounds the WRONG WAY on a domain straddling zero ([(-5 + 0) / 2 = -2],
   not [-3]), and it can overflow where this cannot. [hi > lo] on any candidate ([unfixed]
   admits only domains of size > 1), so the result lies in [lo, hi) as [type decision]
   requires, and both branches are non-empty because [lo] is a member of the low side and
   [hi] of the high side (I-D2).

   HOLES ARE NOT A SPECIAL CASE HERE, and it is worth saying why, because they are one for
   [indomain_median]. The midpoint may land ON a hole, in which case [Domain.settle] walks
   the pushed bound past it and the decision lands strictly stronger than the order
   literal its nogood negates. That is the exact shape M1-T45 investigated and M1-T55
   closed (a decision taken at a hole, carried onto the settled bound by a bridge line):
   see [bridges] below, and [test_hole_split_sweep] in test/unit/test_engine.ml, which
   forces every such shape and checks each proof. The normative default already makes this
   decision, so [indomain_split] adds no case the search did not have.

   WHAT IT COSTS IN THE PROOF -- MEASURED, not assumed. The row that opened this
   (docs/ROADMAP.md M7-T9) predicted the justification would be CHEAPER than
   [indomain_min]'s because the branch is an order literal and the order encoding is built
   out of exactly those (D-0028: a justification's size is proportional to the declared
   domain width). The prediction is about the wrong quantity. Both
   branchings emit the SAME per-decision lines: [branch] writes one order literal
   [x_ge_(k+1)] either way, and neither the bridge nor the nogood is shaped by where [k]
   sits. What differs is the TREE -- how many decisions there are -- and bisection is the
   asymptotically smaller one on a wide domain. See the numbers in test_flatzinc.ml's
   [test_split_vs_min_proof_size]. *)
let indomain_split store v =
  let d = Store.get store v in
  let lo = Domain.lo d and hi = Domain.hi d in
  Split { d_var = v; d_split = lo + ((hi - lo) / 2); d_high_first = false }

(* -------------------------------- `indomain_median`, a value count (M7-T12)

   MiniZinc: "assign the variable its median value". THE MEDIAN IS A VALUE COUNT, not a
   range midpoint -- that is [indomain_split] above, and the two are different
   annotations because a domain with holes tells them apart. The median here is the
   LOWER median, the value at index [(size - 1) / 2] of the domain's values in
   ascending order, which is Gecode's `INT_VAL_MED` ("median value, rounding downwards")
   and is what docs/SPEC.md 3.4 now states.

   THE DISPATCH IS THE POINT. At a boundary the median is expressible as an ordinary
   one-literal split and the assignment shape is not used:

     - [m = lo]: [x <= lo] is [x = lo] and its sibling is the single literal
       [x >= lo + 1]. That is [indomain_min]'s decision exactly, and a domain of size 2
       always lands here (lower median of two values is the smaller).
     - [m = hi]: symmetrically [indomain_max]'s.
     - otherwise: [Assign], the shape this row exists for.

   So the assignment machinery is reached only where it is genuinely needed, and every
   model whose medians all sit at a boundary emits the proof it would have emitted
   before. That is not an optimisation; it is what keeps the new shape's blast radius
   equal to its necessity. *)
let indomain_median store v =
  let d = Store.get store v in
  let values = Domain.to_list d in
  let m = List.nth values ((List.length values - 1) / 2) in
  if m = Domain.lo d then Split { d_var = v; d_split = m; d_high_first = false }
  else if m = Domain.hi d then Split { d_var = v; d_split = m - 1; d_high_first = true }
  else Assign { a_var = v; a_value = m }

(* One `int_search(...)` annotation. [p_vars] is the annotation's array, IN THE ORDER IT
   WAS WRITTEN, which is what [input_order] reads; it may name a variable twice and may
   omit variables entirely, and neither is this type's problem. *)
type phase = { p_vars : Var.t array; p_var : var_select; p_val : val_select }

(* ------------------------------------------------- the STAGED form of an order (M6-T13)

   THE COST THIS REMOVES. [dfs] used to build [unfixed store] -- a scan of EVERY variable
   in the store -- at every node, and [sequence] then put every one of those candidates in
   a [Hashtbl] so it could ask which of a phase's variables were live. So a node cost
   O(store), constrained or not: on a 7-variable pigeonhole padded with 2000 unconstrained
   variables (bench/m6t11/gen.py ne 7 2000) the run was GC and [Hashtbl.replace] for
   variables no phase names and no propagator watches. D-0085 left this as a leftover of
   its constant-factor levers, and D-0087 removed it.

   WHY IT IS THE SAME ANSWER. [dfs] only ever hands an order [unfixed store], and against
   THAT array "[v] is a candidate" is exactly "[Domain.size (Store.get store v) > 1]" --
   [unfixed]'s own test. So a phase's live subset can be read off the store directly, in
   the phase's own array order, with no candidate array at all; the fallback is reached
   exactly when every phase is exhausted, and it is then handed [unfixed store], the very
   array it was handed before. Which variable is chosen, how ties break, and which value
   is tried first are untouched -- SPEC 3.4 is not reopened, and byte identity of every
   artefact over the suite is the evidence (D-0087).

   WHY THE ORDER TYPE DID NOT CHANGE. [order] is a plain function that tests, the fuzzer
   and compile.ml all construct, and [sequence]'s closure is still a complete [order] --
   called with ANY candidate array (test_compile.ml's [decision_of ~cands] passes subsets
   that are not [unfixed store]) it filters by membership in that array exactly as it
   always did. The staged form is extra: [sequence] records it against its closure in
   [staged_orders], keyed by PHYSICAL identity through an ephemeron (so a dropped order is
   collectable), and [dfs] asks [staged_of] -- one [==] per node after the first. An order
   with no staged form takes the old path, unchanged. *)
type staged = Store.t -> choice option

let staged_orders : (order, staged) Ephemeron.K1.Bucket.t = Ephemeron.K1.Bucket.make ()

(* A one-entry cache in front of the bucket: a solve asks about the same order at every
   node, so after the first node this is a single physical comparison. *)
let staged_cache : (order * staged option) option ref = ref None

let staged_of (o : order) : staged option =
  match !staged_cache with
  | Some (o', s) when o' == o -> s
  | _ ->
      let s = Ephemeron.K1.Bucket.find staged_orders o in
      staged_cache := Some (o, s);
      s

(* The phases a [sequence] was built from, keyed by the order it returned, the
   same way [staged_orders] is. The activity order reads an annotation's VALUE choice for
   a variable from here (D-0137 section 4; M10-T3), so compile.ml does not have to hand
   it over. *)
let sequence_phases : (order, phase list) Ephemeron.K1.Bucket.t =
  Ephemeron.K1.Bucket.make ()

(* `seq_search`: consult each phase in turn, and take the first whose subset still holds
   an unfixed variable. That IS the composition rule -- a later annotation is reached only
   once every variable of every earlier one is fixed -- and it is M7-T2 obligation (b).

   [fallback] is what happens when no phase has an unfixed variable left but the search
   still needs a decision, which is the ordinary case: a FlatZinc annotation is not
   obliged to mention every variable, and the solver must still be able to branch on the
   ones it did not. [Search] would otherwise have no decision to make and the model would
   be answered wrong, so the fallback is not optional and not a default -- it is stated.
   `compile.ml` passes [spec_order], and docs/SPEC.md 3.4 says so ("Variables no
   annotation mentions").

   [full], the plain [order], builds a table of every candidate per call: O(variables)
   per node, paid only once no phase has a live variable and [dfs] falls back on it with
   the [unfixed] array. The staged form below answers every node where a phase is live
   (D-0186). *)
let sequence ?(fallback = spec_order) (phases : phase list) : order =
  let full store cands =
    let live = Hashtbl.create (2 * Array.length cands) in
    Array.iter (fun v -> Hashtbl.replace live (Var.to_int v) ()) cands;
    let rec go = function
      | [] -> fallback store cands
      | ph :: rest -> (
          let sub =
            Array.of_seq
              (Seq.filter
                 (fun v -> Hashtbl.mem live (Var.to_int v))
                 (Array.to_seq ph.p_vars))
          in
          match Array.length sub with
          | 0 -> go rest
          | _ -> ph.p_val store (ph.p_var store sub))
    in
    go phases
  in
  (* The staged form: [None] means "no phase has a live variable", and [dfs] then does
     what it always did with [unfixed store] -- solution if empty, [full] otherwise, which
     reaches [fallback] with that same array. A variable outside the store is never a
     candidate of [unfixed], so it is not live here either. *)
  let scratch = ref [||] in
  let staged store =
    let n = Store.n_vars store in
    let is_live v =
      let i = Var.to_int v in
      i >= 0 && i < n && not (Domain.is_fixed (Store.get store v))
    in
    (* The live variables of a phase, in the phase's order, as one pass into a
       scratch array and one copy of the live prefix. It was [Array.of_seq (Seq.filter
       ...)], a [Seq] cell, a closure call and a list cell per variable at every node:
       8 % of 2024 monitor-placement's instructions, whose phase is every Boolean of
       the model. The array is the one [Array.of_seq] built. The scratch is this order's
       own and is copied out before [p_var] or [p_val] runs, so nothing they do can
       see it. (D-0186.) *)
    let rec go = function
      | [] -> None
      | ph :: rest -> (
          let vars = ph.p_vars in
          let len = Array.length vars in
          if Array.length !scratch < len then scratch := Array.make len (Var.of_int 0);
          let buf = !scratch in
          let k = ref 0 in
          for j = 0 to len - 1 do
            let v = vars.(j) in
            if is_live v then (
              buf.(!k) <- v;
              incr k)
          done;
          match !k with
          | 0 -> go rest
          | k -> Some (ph.p_val store (ph.p_var store (Array.sub buf 0 k))))
    in
    match go phases with
    | Some c -> Some c
    | None ->
        (* No phase is live. Under the default fallback the choice is [full]'s on
           [unfixed store], which is [spec_order]'s on that array, answered off the
           store's unfixed set without the array or [full]'s table of it (D-0376); with
           nothing unfixed, [None], the solution [dfs] reports. Another fallback takes
           [dfs]'s path as before. *)
        if fallback == spec_order && Store.n_unfixed store > 0 then
          Some (spec_order_unfixed store)
        else None
  in
  Ephemeron.K1.Bucket.add staged_orders full staged;
  Ephemeron.K1.Bucket.add sequence_phases full phases;
  full

(* ------------------------------------- phase saving (D-0137 section 3, M10-T2)

   Phase saving tries first, for a variable, the value it was last fixed at before a
   backtrack undid it (lib/core/phase.ml). [phased ph o] is [o] with its VALUE choice
   replaced by the saved phase of the variable [o] chose, when [ph] holds one still in
   that variable's domain; the variable choice is [o]'s, untouched. The saved value [s]
   becomes a ONE-LITERAL decision, the shape every default and annotated search makes: at
   [lo] the literal [x <= lo] first (that branch is [x = lo]), at [hi] [x >= hi] first,
   and strictly inside [x <= s] first, with [s] at the top of that branch, so the next
   decision on [x], if the order takes [x] again with the same phase, is [x >= s] there
   and lands on [s]. So no decision shape and no proof line is new.

   NOT D-0077's assignment [x = s], and that is a measured choice (D-0137 section 3,
   addendum): with the assignment shape, `--search activity --restarts luby
   --phase-saving` wrote a branch nogood veripb refuses on 2017_hrc_exp1-1-5670 (node
   2801, a decision level the closure does not name is needed), and with this split the
   same run verifies. The root cause is not found; until it is, phase saving does not
   produce the assignment shape.

   Both forms of [o] are wrapped -- the full one, and the staged one [dfs] asks first --
   so that a staged order keeps its O(phase) node instead of falling back to
   [unfixed store]. *)
let value_decision store v s =
  let d = Store.get store v in
  if s = Domain.lo d then Split { d_var = v; d_split = s; d_high_first = false }
  else if s = Domain.hi d then Split { d_var = v; d_split = s - 1; d_high_first = true }
  else Split { d_var = v; d_split = s; d_high_first = false }

let phased (ph : Phase.t) (o : order) : order =
  let apply store c =
    let v = match c with Split d -> d.d_var | Assign a -> a.a_var in
    match Phase.saved ph store v with
    | None -> c
    | Some s ->
        Phase.note_used ph;
        value_decision store v s
  in
  let full store cands = apply store (o store cands) in
  (match staged_of o with
  | Some st ->
      Ephemeron.K1.Bucket.add staged_orders full (fun store ->
          Option.map (apply store) (st store))
  | None -> ());
  full

(* ------------------------------------- the re-descent replay (D-0339 section 3)

   [replayed ph o] is [o] preceded by the decisions the CDCL loop's last backjumps undid
   and the re-descent has not taken again ([Phase.next_replay]): each still open one is
   taken as the one-literal decision it was, the same [Split] at the same literal and the
   same side first, and [o] is asked once none is left (lib/core/phase.ml says why). It
   goes on after [phased] and before [guided], so a neighbourhood's prefix, which follows
   a restart and so an empty queue, is not delayed by it. *)
let replayed (ph : Phase.t) (o : order) : order =
  let pick store =
    match Phase.next_replay ph store with
    | None -> None
    | Some (v, (l : Lit.t)) -> (
        match l.Lit.v with
        | Lit.Ge (_, k) ->
            Some (Split { d_var = v; d_split = k - 1; d_high_first = l.Lit.positive })
        | Lit.Eq _ | Lit.Bit _ -> None)
  in
  let full store cands = match pick store with Some c -> c | None -> o store cands in
  (match staged_of o with
  | Some st ->
      Ephemeron.K1.Bucket.add staged_orders full (fun store ->
          match pick store with Some c -> Some c | None -> st store)
  | None -> ());
  full

(* ------------------------------ the incumbent as a guide (D-0303, M19-config-T7)

   [guided g o] is [o] with two changes, both of the kind [phased] makes (lib/core/guide.ml
   says why the proof does not see them): while a neighbourhood's prefix is being placed
   the decision is the next prefix variable at its incumbent value, and otherwise the
   VALUE of [o]'s decision is the incumbent's when it is still in the domain. The value
   becomes the one-literal split of [value_decision], as a saved phase does. It goes on
   after [phased], so the incumbent's value wins over the saved one. *)
let guided ~(node : unit -> int) (g : Guide.t) (o : order) : order =
  let pick store =
    match Guide.pick g store ~node:(node ()) with
    | Some (v, s) -> Some (value_decision store v s)
    | None -> None
  in
  let phase store c =
    let v = match c with Split d -> d.d_var | Assign a -> a.a_var in
    match Guide.incumbent g store v with None -> c | Some s -> value_decision store v s
  in
  let full store cands =
    match pick store with Some c -> c | None -> phase store (o store cands)
  in
  (match staged_of o with
  | Some st ->
      Ephemeron.K1.Bucket.add staged_orders full (fun store ->
          match pick store with
          | Some c -> Some c
          | None -> Option.map (phase store) (st store))
  | None -> ());
  full

(* ------------------------------------------ the median sweep's test knob (M7-T31)

   [median_values o] is [o] with every decision's VALUE replaced by
   [indomain_median]'s for the variable [o] chose, so that an interior median becomes
   D-0077's assignment decision wherever the domain allows one. It exists for one
   purpose: a sweep over the model suite and the lane corpus that takes the assignment
   shape everywhere, under any order and any strategy, without re-flattening a model.
   It is reached only through the environment variable BAGUETTE_TEST_VALUE_CHOICE=median,
   read once where [default_config] is built, into [test_hooks.median_values] (D-0296),
   and it is NOT a command-line flag: SPEC 3.4 fixes the value choice a model gets, and this changes it.
   Unset, the order is the same value, so a default run cannot see it. It wraps both
   forms of [o], as [phased] does, and it goes on last, after [phased], so the median
   is the value every decision takes. It was built for M7-T31, a branch nogood the
   checker refused under restarts, which D-0148 resolved (a factless pruning that
   settled over a hole is not a root of the decision closure). *)
let median_values (o : order) : order =
  let apply store c =
    let v = match c with Split d -> d.d_var | Assign a -> a.a_var in
    indomain_median store v
  in
  let full store cands = apply store (o store cands) in
  (match staged_of o with
  | Some st ->
      Ephemeron.K1.Bucket.add staged_orders full (fun store ->
          Option.map (apply store) (st store))
  | None -> ());
  full

(* ------------------------- the activity order (D-0137 section 4, M10-search-strategy-T3)

   The variable is [Activity.select]'s (the highest VSIDS-style score, bumped by the
   variables of each learned clause and decayed, lib/core/activity.ml); the value is the
   annotation's value choice for that variable when some phase of the annotation names it
   (the first such phase, as [sequence] would consult them), and SPEC 3.4's [indomain_min]
   otherwise. A saved phase, when [--phase-saving] is on, is applied on top by [phased],
   as for every other order. It ranks every unfixed variable, which is [unfixed store], and
   since D-0376 its staged form reads them off the store's unfixed set instead of the
   array. *)
let annotated_value (annotation : order) : val_select =
  match Ephemeron.K1.Bucket.find sequence_phases annotation with
  | None -> indomain_min
  | Some phases -> (
      let tbl = Hashtbl.create 64 in
      List.iter
        (fun ph ->
          Array.iter
            (fun v ->
              let i = Var.to_int v in
              if not (Hashtbl.mem tbl i) then Hashtbl.replace tbl i ph.p_val)
            ph.p_vars)
        phases;
      fun store v ->
        match Hashtbl.find_opt tbl (Var.to_int v) with
        | Some f -> f store v
        | None -> indomain_min store v)

let activity_order (a : Activity.t) ~(value : val_select) : order =
  let full store cands = value store (Activity.select a store cands) in
  (* Its staged form (D-0376): [full] on [unfixed store], the variable read off the store's
     unfixed set ([Activity.select_unfixed]) without the array; [None] when nothing is
     unfixed, the solution [dfs] reports. *)
  Ephemeron.K1.Bucket.add staged_orders full (fun store ->
      if Store.n_unfixed store = 0 then None
      else Some (value store (Activity.select_unfixed a store)));
  full

(* Chuffed's `-f` (D-0137 section 4): the annotation on even runs, the activity order on
   odd ones, the run index being the restart policy's. The staged form follows the same
   parity: the annotation's own on an even run and the activity order's on an odd one
   (D-0376; [None] before, which sent [dfs] to [unfixed store] and the full form). *)
let alternate ~(run : unit -> int) ~(annotation : order) ~(activity : order) : order =
  let full store cands =
    if run () land 1 = 0 then annotation store cands else activity store cands
  in
  (* Each run asks its own side's staged form, and a side without one sends [dfs] to the
     full form, as [None] always did (the activity order has one since D-0376). *)
  (match (staged_of annotation, staged_of activity) with
  | None, None -> ()
  | sa, sv ->
      Ephemeron.K1.Bucket.add staged_orders full (fun store ->
          match if run () land 1 = 0 then sa else sv with
          | Some st -> st store
          | None -> None));
  full

(* A branching order driven by [r], for the fuzzer (test/unit/test_random.ml). Every
   draw comes from [r], so one seed reproduces one whole tree. Three draws per decision
   -- the variable, the split, and which side goes first -- and NO rejection of any
   split in [lo, hi), which is the only shape constraint [branch] imposes.

   ---------------------------------------------------------------------------
   A split at a hole is allowed, and [bridges] carries it (M1-T45)
   ---------------------------------------------------------------------------

   The rule: [random_order] may split at any [k] in [lo, hi), holes included. A split at
   a hole puts on the trail a bound strictly STRONGER than the [x_ge_(k+1)] its nogood
   negates ([Domain.settle] walks a bound over a hole), and [bridges] writes the step
   from one to the other, so the checker can replay it. [spec_order] makes the same kind
   of decision whenever [lo + 1] is a hole, so the fuzzer and the default are symmetric.

   History. This function used to refuse to split at a [k] unless both [k] and [k + 1]
   were in the domain, retrying up to eight times and falling back to [lo]. The refusal
   was about the proof and not about the search: [Domain.settle] walks a bound over a
   hole, so a decision at a hole puts a bound on the trail strictly STRONGER than the
   [x_ge_(k+1)] its nogood negates, and the checker cannot replay the difference unless
   the difference is written down.

   Three things settled that, in this order, and the last one is the one that matters:

     1. The guard shipped DISABLED. It read [if true || (Domain.mem d k && Domain.mem d
        (k + 1))], which short-circuits, so the membership test, the retry recursion and
        the [tries] counter were all dead and every draw was taken whatever the domain
        looked like -- an unfinished-debugging edit no compiler warning catches. It was
        restored rather than deleted, deliberately, because "the guard is load-bearing"
        was a claim nobody had tested.
     2. Then it was measured. With it disabled, and with [random_order] further biased
        to prefer a holey variable AND a hole split within it, 2051 splits out of 495723
        over 108000 solver runs landed where it refused, and NOT ONE was rejected by
        veripb. So it was conservative, not measured-necessary. The guard was also never
        total: the fallback after eight misses could itself land at a hole.
     3. M1-T55 then wrote the missing step down. [bridges] below states, per settled
        decision and conditioned on that decision's ancestors, the implication from the
        literal the branch assumed to the bound the settle established. That is exactly
        what a hole split was missing, and it had to be written anyway: [spec_order] --
        the normative order, the CLI's only one -- splits at [d_split = lo] and
        [explore_ge] pushes [set_lo v (lo + 1)], which lands on a hole whenever [lo + 1]
        is one. So the normative default ALREADY makes the decision this guard refused,
        has no guard of its own and never did, and M1-T55 closed that by emitting the
        bridge rather than by adding one.

   Point 3 is the argument, and M1-T45's bar was the right way round: taking these
   shapes back needed an instance showing what the guard catches. There is none.
   [test_hole_split_sweep] in test/unit/test_engine.ml forces EVERY split shape the
   guard used to refuse -- a hole below the split, a hole above it, and holes on both
   sides at once -- over every interior hole pattern of a width-5 domain, at the root
   and one level down so the ancestor conjunct of [bridges] is under test too, and runs
   the real checker over each resulting proof. Every one verifies. What the guard bought
   was 0.4% fewer tree shapes for the fuzzer and one asymmetry with the normative order;
   what it cost was a class of decision the default makes and the fuzzer could not.

   If a hole split is ever rejected under this function, that is now a finding about
   [bridges] or about a propagator, which is what a fuzzer is for -- it is not a finding
   about this function. *)
let random_order r store cands =
  let v = cands.(Random.State.full_int r (Array.length cands)) in
  let d = Store.get store v in
  let lo = Domain.lo d and hi = Domain.hi d in
  Split
    {
      d_var = v;
      d_split = lo + Random.State.full_int r (hi - lo);
      d_high_first = Random.State.bool r;
    }

let extract_assignment store : assignment =
  List.init (Store.n_vars store) (fun i ->
      let v = Var.of_int i in
      (v, Domain.lo (Store.get store v)))

(* -------------------------------- what the search does with a conflict: [config]

   What the search is allowed to do with a conflict, as a value rather than as an
   environment variable, because several fields exist ONLY so that a test can perform a
   BREAK (a deliberately wrong proof step) and watch the checker reject it. A knob a test
   cannot set is a knob whose break lane does not exist, and this project has shipped one
   (M1-T45). The fields below are documented in the order they arrived; the record
   itself, after branch and bound, documents the later ones in place.

   Clause learning (M2-L3: 1UIP learning over order literals, with backjumping):

   [learn]      off is M1's search exactly: the nogood is the whole decision stack, no
                cut is taken, no clause is put on the page and [stats.skipped] stays 0.
                It is what test (c) measures against, and what a caller that wants the
                hand-derived tree of M1-T36's accounting tests asks for.
   [policy]     [Learn.Strongest] is the semantic minimisation. [Learn.Weakest] is this
                row's test (a2) break: it keeps the threshold the other one drops, so the
                nogood claims strictly more than the cut supports, and the checker
                rejects it. It is wrong on purpose and is not reachable from the CLI.
   [break_i_s4] retires the conflict level BEFORE the learned clause is derived instead
                of after, which is this row's test (b) break -- D-0018 point 4 and I-S4
                read backwards. The [rup] is then checked against a database that no
                longer holds the trace lines it rests on. Also not CLI-reachable.

   PB conflict analysis (M2-L6) adds three, and the first is the one a reader should look
   at twice.

   [pb]         PB conflict analysis (lib/core/pb_analysis.ml). On, and ADDITIVE: when it
                succeeds, the derived inequality goes on the page ALONGSIDE the M2-L3
                clause, not instead of it. That is not hedging. The clause is what the
                search's nogood and backjump rest on -- through [Learn.levels], which come
                from the decision closure and not from either learned object; M2-L15
                re-asked that after learned PB rows began to propagate and MEASURED it
                rather than leaving it a preference, see [pb_level_verdict] -- and M2-L3
                owns a body of assertions about it that this field has no business
                disturbing. What the PB row adds is a strictly stronger constraint on the
                page, which since M2-L13 also gets a runtime instance (lib/core/prop/
                pb.ml) when [propagate_learned] is on, and which the retention database
                (M2-L4) may evict like any learned constraint. Off is the state every
                M2-L3 measurement was taken in, so a comparison against those numbers has
                a switch to set.
   [reduction]  which [Reduce.t] brings the pivot's coefficient to 1. [round_to_one]
                dominates [division] (D-0044, which made the learned object a PB
                inequality with the clause as its degree-1 case), and [division] is here
                so a test can show the difference on a real conflict rather than on a
                hand-built row.
   [pb_criterion] the slack-based stopping rule. See lib/core/pb_analysis.ml on why an
                assertive constraint is not a sufficient stop condition for PB.

   The ladder lift (M2-L11: a reason row strengthened by the order encoding's ladder rows
   so that it propagates its pivot) adds one, and it is a BREAK KNOB in the same sense
   [break_i_s4] is -- except that turning it off is not wrong, it is M2-L6.

   [pb_ladder]  whether a reason row that does not PB-propagate its pivot may be
                strengthened by the order encoding's ladder rows (lib/core/ladder.ml)
                before the reduction is tried again. ON. Off is exactly the M2-L6 build:
                the lift is a RETRY after the bare row fails, so with it off every
                conflict takes the derivation M2-L6 took and the counters land on M2-L6's
                numbers. That is what makes it the break lane for this row -- a test can
                assert that the fixture's learned rows DISAPPEAR when the ladder is
                withheld, which is the only way to show the chain is load-bearing rather
                than decorative.
   [break_ladder_mult] writes one ladder row at the WRONG multiplier on the [pol] while
                still claiming the right conclusion, which is this row's proof-level
                break. Wrong on purpose, sound but not the claimed row, and not
                CLI-reachable. See [Ladder.derive]'s [~break]. *)
(* -------------------------------- branch and bound: the objective, the incumbent (M5-T1)

   The objective, and the incumbent, as data. Read this before [record_improving] and
   before [optimise]; the whole of M5-T1's proof argument is here rather than spread
   over the three of them.

   THE SHAPE, IN ONE SENTENCE. A branch-and-bound bound is *exactly* an M2-L12 global
   unit -- a permanent, decision-free bound tightening applied at the top of every node
   -- whose supporting constraint happens to come from `soli` rather than from
   [Learn.introduce]. Everything below reuses [type global], [global_of] and
   [apply_globals] unchanged. No new [Explanation] constructor was needed and none was
   added: the justification is [Explanation.clause [the bound literal]], which is what a
   learned unit already uses, and it renders as one `rup`.

   WHY THAT IS SOUND, measured against veripb 3.0.2 rather than argued. `soli <lits>`
   logs an improving solution AND yields the id of the strictly-improving constraint the
   checker builds for itself from the objective it read out of the .opb -- we never
   assert that constraint, so we cannot assert it wrongly. On an objective variable
   [obj] with declared domain [lo, hi], the .opb objective is the order encoding's own
   sum, so the constraint the checker adds for an incumbent of value [v] is
   "obj <= v - 1", and the single order literal ~obj_ge_v is RUP against it:

       @s1 soli ... y_ge_1 y_ge_2 y_ge_3 y_ge_4 ~y_ge_5 ;
           -> ConstraintId 11: 1 ~y_ge_1 1 ~y_ge_2 1 ~y_ge_3 1 ~y_ge_4 1 ~y_ge_5 >= 2
       @b1 rup +1 ~y_ge_4 >= 1 ;                                          ACCEPTED

   The `rup` needs the LADDER to get there -- negating it asserts y_ge_4, the ladder
   rows @c5..@c7 propagate y_ge_3, y_ge_2, y_ge_1, and the improving constraint is then
   falsified outright. That is one unit-propagation sweep over rows that are already in
   the .opb, which is the reason this needs no `pol` and no new machinery.

   `obju` IS NOT USED, AND THAT IS THE POINT. docs/PROOF-FORMAT.md's table of traps
   (section 2a, the "objective update" row) files it against M5: `obju ... ;` is refused
   with *"Proofgoal #1 could not be autoproven. Please add an explicit subproof for
   proofgoal #1."* (re-measured on 3.0.2, 2026-09-21, not quoted from the note). It is
   refused because an objective UPDATE changes the function being minimised and owes a
   proof that the change is sound. Branch and bound does not change the objective -- it
   tightens a BOUND on a fixed objective -- so the rule it needs is `soli`, which owes no
   such goal. The trap is avoided by not being in its way, and [test_proof.ml]'s
   [obju_needs_a_subproof] keeps the measurement honest by performing it.

   WHAT THE CONCLUSION RESTS ON, and why it is not decorative. `conclusion BOUNDS <lo>`
   is CHECKED: 3.0.2 refuses a claim no database constraint syntactically implies, with
   *"Constraint not syntactically implied by any constraint in the database."*, and
   refuses a cited id that implies a weaker bound than claimed, with *"Expected
   constraint is not syntactically implied by the constraint at the hint."* Both were
   performed. So the lower bound is load-bearing, and there are exactly two ways this
   search can produce one:

     (1) THE TREE IS EXHAUSTED under the last improving constraint. The root refutation's
         contradiction implies every bound, and it is what [Writer.Bounds]'s [lower_id]
         cites. This is the ordinary case and the one the `pol`/`rup` machinery pays for.
     (2) THE INCUMBENT SITS ON THE OBJECTIVE'S DECLARED FLOOR (or ceiling, maximising).
         Then "obj <= v - 1" is already unsatisfiable as written -- the checker builds
         `1 ~y_ge_1 1 ~y_ge_2 1 ~y_ge_3 >= 4` over three terms -- so the improving
         constraint IS the contradiction and is cited directly. There is no literal
         ~obj_ge_lo in the encoding to make a global out of, which is the mechanical
         reason this case is separate rather than a shortcut.

   Note which literal each direction needs. Minimising, the bound is [obj <= v - 1],
   which the order encoding writes as [Lit.le obj (v - 1)] = ~obj_ge_v. Maximising, the
   .opb objective is NEGATED (docs: "An objective is minimised; FlatZinc maximisation is
   negated by the caller"), the checker's objective value is -v, and the bound is
   [obj >= v + 1] = obj_ge_(v+1). The numbers reported in `conclusion BOUNDS` are in the
   CHECKER's units -- negated under maximisation -- and [optimise] is where that is
   applied, once. *)
type direction = Minimise | Maximise

type objective = {
  o_var : Var.t;
  o_name : string; (* the encoding's name for it: the literals are built from this *)
  o_dir : direction;
  o_decl_lo : int; (* DECLARED, not current: the floor case above is about this one *)
  o_decl_hi : int;
}

(* The running state of a branch-and-bound search. Mutable and shared by reference
   through [config], because it is the one thing in a solve that genuinely is mutable
   search state: [stats] may not hold it (passing a [stats] must change no byte of the
   emitted proof, and this changes every byte) and [trace] is about prunings. *)
type bnb = {
  b_obj : objective;
  b_check : assignment -> bool;
      (* I-S1, per improving solution and not merely per run. An optimisation search
         prints several solutions and every one of them is a solution printed, so every
         one of them is re-checked independently. *)
  b_on_solution : assignment -> unit;
      (* SPEC 2.2: each improving solution is printed as it is found, terminated by
         `----------`. It is a callback and not a list because the FlatZinc convention
         is a running report, not a summary -- a user who kills a long optimisation has
         still been told the best answer found so far. *)
  mutable b_best : (assignment * int) option;
      (* the incumbent and its value IN MODEL UNITS (the objective variable's own
         value), never the checker's negated units *)
  mutable b_soli_ids : Writer.cid list; (* every id `soli` handed back, for I-X2 *)
  mutable b_floor : Writer.cid option;
      (* Case (2) above: the improving constraint that is itself the contradiction.
         [Some] means the search is over and this is what the conclusion cites. *)
}

(* Which variable order a solve uses: the annotation's, the activity order, or the two
   alternating at each restart (D-0137 section 4, M10-search-strategy-T3). *)
type search_mode =
  | Annotated (* the order handed to [solve]: SPEC 3.4's default or the annotation *)
  | Activity_order (* [activity_order], every run *)
  | Alternate (* the annotation and the activity order, switching at each restart *)

(* THE TEST HOOKS (M22-review-T9, D-0296): every switch of this module that exists only for
   a test, in ONE record, [config.test_hooks], which is [no_test_hooks] -- every field off --
   for every caller but a test that names one. Seven are BREAKS: each makes the search write
   a proof the checker must refuse (or, [backjump_on_pb], a clause it cannot re-derive), and
   the lane that sets it asserts the rejection's wording. None is reachable from the
   command line. They were seven fields of [config] until D-0296; a reader of [config] now
   sees the solver's knobs, and a reader of this record sees everything a test can break.
   The eighth, [median_values], is not a break: it is the median sweep's value choice
   (BAGUETTE_TEST_VALUE_CHOICE=median, read where [default_config] is built). *)
type test_hooks = {
  break_i_s4 : bool;
  break_ladder_mult : bool;
  break_pb_degree : bool;
      (* The break for learned PB rows that propagate (M2-L13). Registers the learned PB
         row's runtime instance with a degree
         ONE HIGHER than the row that is on the page, so the propagator enforces a
         constraint the proof does not state and its prunings are no longer RUP against
         it. The point is that a wrong slack rule is NOT visible in the answer -- an
         over-strong propagator still returns UNSAT on an unsatisfiable model -- so the
         only oracle for it is the checker, and this is what puts the checker in front of
         one. test/unit/test_pb.ml runs it and asserts the REJECTION's wording. *)
  backjump_on_pb : bool;
      (* A BREAK: backjump on the levels the learned PB row names. M2-L15 re-did the
         calculation after M2-L13 and exists to refuse this. OFF.

         On, the branch nogood is filtered by the level set the LEARNED PB ROW names
         ([Pb_analysis.levels]) instead of by the decision closure's
         ([Learn.levels]). That is the rule a reader arrives with -- M2-L13 gave the PB
         row a propagator, so surely the row can drive the backjump too -- and it is
         unsound for a reason that has nothing to do with propagation: the nogood is a
         clause over DECISIONS, and the row's levels are not a statement about which
         decisions the conflict rests on. [stats.n_level_narrower] counts the conflicts
         at which the two disagree in the dangerous direction, and on every one of those
         this knob emits a clause the checker cannot re-derive.

         Wrong on purpose and NOT CLI-reachable, exactly as [break_i_s4],
         [break_ladder_mult] and [break_pb_degree] are. test/unit/test_pb.ml runs it and
         asserts the rejection's wording. *)
  break_assign_clause : bool;
      (* The FIRST BREAK of the assignment decision (M7-T12, D-0077: its sibling is
         discharged by a derived clause). OFF.

         On, the assignment clause is emitted with only its LOWER half -- `x <= m-1`
         and not `x >= m+1`. That is a STRENGTHENING of the child's nogood rather than
         a weakening, so it is no longer a superset of a RUP clause and is simply false:
         it claims the failed branch refuted everything at or above m. The hole is then
         punched on a clause the node does not entail, and every line the re-entry writes
         rests on it. Wrong on purpose and NOT CLI-reachable, like the two below. *)
  break_assign_facts : bool;
      (* The assignment decision's SECOND BREAK, and the one worth the most. OFF.

         On, the hole the assignment punches carries [Reason.none] instead of the active
         decisions, so [Trace] writes its line with an EMPTY TAIL: a bare `x <> m`,
         asserted unconditionally. That is D-0075's defect exactly (a line that states
         less than the reasoning read), in a new place -- the solver's reasoning is
         unchanged and the answer it returns is still right, and the only thing that can
         see it is the checker, over a SATISFIABLE model: over a contradictory database
         every [red] and [rup] is vacuously accepted (D-0053, D-0066 as D-0073 amends
         it). At the ROOT the tail is empty honestly,
         so this break is invisible there and the lane that exercises it has to take its
         assignment under at least one decision. *)
  break_bridge_levels : bool;
      (* The BREAK of the level-0 nogood defect M7-T6 found and D-0070 fixed: a decision
         that settles past a hole, and a level filter that could not see it. OFF.

         On, the nogood is filtered by [Learn.levels] ALONE, which is what this module
         did before M7-T6: the decision literals a [bridges] line rests on are no longer
         held back from the filter. It is wrong for a reason that is invisible in the
         answer -- the solver's own reasoning is unchanged and the assignment it returns
         is still correct -- so the ONLY oracle for it is the checker, and per D-0066 the
         checker is an oracle for it only on a SATISFIABLE model. On an UNSAT one the
         database is contradictory and every [rup] is vacuously accepted, which is why
         this defect survived to M7.

         Wrong on purpose and NOT CLI-reachable, exactly as [break_i_s4],
         [break_ladder_mult], [break_pb_degree] and [backjump_on_pb] are.
         test/unit/test_learn.ml runs it over a SAT model and asserts the rejection. *)
  median_values : bool;
      (* [median_values] wraps the order last, after [phased], so every decision takes
         [indomain_median]'s value (M7-T31, D-0148). Set from BAGUETTE_TEST_VALUE_CHOICE=median
         by [default_config]; see [median_values] above. Sound: the proof is still valid,
         only the value choice SPEC 3.4 fixes is changed, which is why it is a test knob. *)
}

let no_test_hooks =
  {
    break_i_s4 = false;
    break_ladder_mult = false;
    break_pb_degree = false;
    backjump_on_pb = false;
    break_assign_clause = false;
    break_assign_facts = false;
    break_bridge_levels = false;
    median_values = false;
  }

(* BAGUETTE_TRAIL_SAVE's settings (D-0336). [Ts_on]: each backjump's saved segment
   replaces the last one; [Ts_keep]: the unconsumed rest of the last one is kept behind
   the new one (Hickey and Bacchus's saving over several backtracks), cut back to the new
   segment when the two together would hold more items than the store has variables. *)
type trail_save = Ts_off | Ts_on | Ts_keep

type config = {
  learn : bool;
  policy : Learn.policy;
  pb : bool;
  reduction : Reduce.t;
  pb_criterion : Pb_analysis.criterion;
  pb_ladder : bool;
  retention : Retention.policy;
      (* Which learned constraints the retention database keeps (M2-L4).
         [Retention.keep_all] is the pre-M2-L4 behaviour and test (c)'s "policy off" side;
         [Retention.default] is the policy, [tiered] since D-0226, and the measurement
         that chose it is in lib/core/retention.ml's header. Swappable for the same reason
         [reduction] and [pb_criterion] are (D-0044): the interesting alternatives are not
         parameterisations of one another. *)
  bnb : bnb option;
      (* Branch and bound (M5-T1). [None] is a satisfaction search and is every pre-M5
         caller's behaviour unchanged: [dfs] returns [NSat] at the first solution exactly
         as it always did. [Some] turns the same tree into a branch-and-bound search --
         see [type bnb] above and [record_improving] below.

         It lives on [config] rather than being threaded as an argument because that is
         what [config] is: the record that says how this solve behaves. It is NOT one of
         the swappable components D-0044 is about, and it is not a break lane; it is the
         one field here that carries mutable state, which [type bnb] justifies. *)
  stop : unit -> bool;
      (* The stop predicate (M6-T9). Asked once at the entry of every node; [true] stops
         the search there and [solve]/[optimise] end the proof with `conclusion NONE` and
         raise [Stopped]. Default [never]: the search is byte-for-byte what it was. NODE
         granularity, deliberately -- a node is the one place the store, the trail and the
         proof are all in a state the finaliser can sweep, and a check inside propagation
         or conflict analysis would have to unwind a half-written derivation. The cost is
         that a single node that takes longer than the remaining budget overruns it; the
         CLI's caller keeps its own wall-clock `timeout` above `--time-limit` for that.

         ALSO asked inside [Engine.propagate] (M6-T21, D-0136), after every
         [stop_poll_runs]-th completed propagator run, so that one node with a long
         propagation cannot hold the stop past the limit. (The 2026-11-17 overshoot,
         49 s past 600, was mostly NOT that: it was [Retention.retire]'s quadratic
         end-of-search sweep, fixed in the same row. D-0136 has both measured.)
         Between two runs is the one point inside a node with the node-entry property
         above (see [Limit_hit]), so a [true] there leaves through the same path. A
         predicate that depends only on the world (the clock, the node count) is
         unaffected by being asked more often; one that COUNTS its calls is not, which
         is why [stop_poll_runs = 0] exists.

         The same knob governs two more polls (M6-T23, D-0149: the stop was never asked
         there, and runs with --proof overshot by minutes), inside a conflict's
         [Trace.emit] (every trail entry) and inside PB conflict analysis (every
         elimination and every ladder rung): [inner_stop] below. So [0] still
         means node entry only, everywhere. *)
  stop_poll_runs : int;
      (* Completed propagator runs between two asks of [stop] inside
         [Engine.propagate]; [0] asks at node entry only, which is M6-T9's contract
         exactly. Default [Engine.default_poll_runs]. With [stop] at its default
         [never] the value changes nothing but one decrement per run. *)
  propagate_learned : bool;
      (* Whether a learned constraint gets a runtime consumer (M2-L12, and M2-L13 for the
         PB rows): a unit becomes a
         global bound tightening applied at every node, a wider one becomes a
         [Clause.Learned_clause] instance registered with the engine, a learned PB row
         a [Pb.Learned_pb] instance. ON.

         OFF is exactly the pre-M2-L12 build -- every learned constraint proof-only,
         the "fork (ii)" lib/core/learn.ml's header describes -- and it is
         here for the same reason [pb_ladder] is: an improvement that cannot be switched
         off is an improvement nobody can measure. It is also what makes test (a)'s break
         possible, which is the obligation "assert the bound moves, and that it does NOT
         without step 1" states in one sentence.

         Turning it off does not make the proof different in kind, only smaller: the
         learned constraints still go on the page, nothing cites them, and
         [Retention]'s citation guard has nothing to guard. *)
  rest_satisfied : bool;
      (* RESTING ([Clause.Learned_clause], [Engine.rest_on]). A learned clause whose run
         finds one of its two watched literals TRUE keeps both watches, leaves the wake
         index but for that literal's slot, and is run again after a backtrack that pops
         the literal's support. It loses no pruning (every node reaches the same
         fixpoint), but it changes the order prunings land in, so the trees and the
         proofs, on most of the differential lane. OFF: a default-behaviour change, for
         the user (D-0173 section 5). CLI: BAGUETTE_REST_SATISFIED=on. D-0173
         (M11-complexity-T17) found that the learned clauses that "cannot prune" were
         SATISFIED ones, which is what resting skips. *)
  restarts : Restart.policy;
      (* The restart policy (D-0137 sections 1-2, M10-search-strategy-T2: Luby,
         geometric, Glucose's LBD average, lib/core/restart.ml). [Restart.No_restarts] is
         SPEC 3.4's
         default and every pre-M10 caller's behaviour: [search_core] then builds no
         strategy state and no [NRestart] is ever produced. Any other policy restarts the
         search to level 0 when it says so, after a conflict that learned something. *)
  phase_saving : bool;
      (* Replace the order's value choice by the variable's saved phase ([phased], D-0137
         section 3). OFF by default. *)
  search : search_mode;
      (* The variable order ([search_mode], D-0137 section 4). [Annotated] is the order
         the caller passed (SPEC 3.4's default, or the annotation) and every pre-M10
         caller's. *)
  reuse_trail : bool;
      (* Partial restarts under [Activity_order] (D-0137 section 1.1). Ignored
         with any other order, where the rule is not defined. OFF. *)
  cdcl : bool;
      (* Run the CDCL loop ([cdcl], D-0219, M19-config-T10) instead of [dfs]: on a
         conflict, learn the 1UIP clause, backjump to its asserting level and let it
         propagate there. OFF by default; BAGUETTE_CDCL=1 turns it on (read here, so
         that every caller building on [default_config] gets it), and so does the CLI's
         --cdcl. Forces the learned clause's consumer on whatever
         [propagate_learned] says. *)
  opt : Guide.mode;
      (* The incumbent as a search guide (D-0303, M19-config-T7, lib/core/guide.ml):
         [Phase] takes the incumbent's value first, [Lns] adds neighbourhoods between the
         free search's restarts. Read from BAGUETTE_OPT here, [Lns2] by default (D-0312), and only
         ever acting on an optimisation under the free search (it needs restarts and a
         [strat]); under `--fixed-search` it is ignored. *)
  activity_vars : Activity.vars;
  phase_vars : Phase.vars;
  phase_target : Phase.target;
  redescent : bool;
  (* D-0339 section 3: BAGUETTE_REDESCENT=replay, the CDCL loop's re-descent takes the
     decisions a backjump undid first ([replayed]). OFF by default. *)
  (* D-0339: target and best phases with rephasing (lib/core/phase.ml), read from
     BAGUETTE_TARGET_PHASE here, [Target_off] by default; a value choice only. *)
  (* D-0309's two measurement switches (lib/core/activity.ml, lib/core/phase.ml), read
     from BAGUETTE_ACTIVITY_VARS and BAGUETTE_PHASE_VARS here, [All_vars] by default. *)
  chrono : int option;
      (* Chronological backtracking for long jumps (D-0224, M19-config-T11), under [cdcl]
         only. [Some t]: when the backjump to the
         learned clause's asserting level would skip more than [t] levels, go back to the
         level below the clause's highest one instead and assert the literal there
         (chronological backtracking for long jumps, Nadel and Ryvchin 2018, the literal
         recorded at that level). [None] (the default): D-0219's loop exactly. Ignored by
         [dfs]. BAGUETTE_CHRONO=T, or the CLI's --chrono T. *)
  pb_jump : bool;
  pb_only : bool;
  jump_reuse : bool;
  (* Under [cdcl] only (D-0328): BAGUETTE_JUMP_REUSE=on keeps the levels the order
     would take again as they are ([reuse_back]). OFF by default. *)
  trail_save : trail_save;
  (* Under [cdcl] only (D-0336, M19-config-T25): trail saving (Hickey and Bacchus, SAT
     2020). A backjump keeps the entries of the levels it undoes, with their trace lines,
     and the re-descent pushes them again while their facts hold ([Saved] below).
     BAGUETTE_TRAIL_SAVE=off|on|keep, [Ts_off] by default. *)
  (* Under [cdcl] only (D-0328, the user's direction of 2026-12-04: everything in PB).
     Every reason enters PB conflict analysis as a PB constraint: the propagator's row
     when it has one, else the clause "the entry's facts imply the pivot" (the
     conflict's own facts for the conflict), written as a `rup` and cited by id
     ([pb_entry_clause]). OFF by default; BAGUETTE_PB_ONLY=on. Ignored by [dfs]. *)
  (* Under [cdcl] only (D-0328, M19-config-T23): when the conflict also learned a PB
     row with an instance on the engine, and that row propagates (or conflicts) at a
     level strictly below the clause's asserting level, backjump there and let the
     row's instance propagate, as RoundingSat does (Elffers and Nordstrom, IJCAI
     2018). See [pb_row_jump]. OFF by default; BAGUETTE_PB_JUMP=on. Ignored by
     [dfs]. *)
  test_hooks : test_hooks;
      (* The switches that exist only for tests ([type test_hooks]). [no_test_hooks] in
         every caller but a break lane; [default_config] sets [median_values] from
         BAGUETTE_TEST_VALUE_CHOICE. *)
}

let default_config =
  {
    learn = true;
    policy = Learn.Strongest;
    pb = true;
    pb_ladder = true;
    reduction = Reduce.round_to_one;
    pb_criterion = Pb_analysis.assertive_slack;
    retention = Retention.default;
    propagate_learned = true;
    rest_satisfied = false;
    bnb = None;
    stop = (fun () -> false);
    stop_poll_runs = Engine.default_poll_runs;
    restarts = Restart.No_restarts;
    phase_saving = false;
    search = Annotated;
    reuse_trail = false;
    cdcl =
      (* Anything but unset, 0/off or 1/on FAILS, the discipline of bin/main.ml's other
         measurement knobs: a run that silently used the default because the spelling
         was wrong is the trap CLAUDE.md records twice. *)
      (match Sys.getenv_opt "BAGUETTE_CDCL" with
      | None | Some ("" | "0" | "off") -> false
      | Some ("1" | "on") -> true
      | Some v ->
          prerr_endline
            (Printf.sprintf "baguette: BAGUETTE_CDCL=%S is not a setting. Use 1 or 0." v);
          exit 2);
    opt = Guide.mode_of_env ();
    activity_vars = Activity.vars_of_env ();
    phase_vars = Phase.vars_of_env ();
    phase_target = Phase.target_of_env ();
    redescent = Phase.redescent_of_env ();
    chrono =
      (* The same discipline: a non-negative integer, or unset/off. *)
      (match Sys.getenv_opt "BAGUETTE_CHRONO" with
      | None | Some ("" | "off") -> None
      | Some v -> (
          match int_of_string_opt v with
          | Some t when t >= 0 -> Some t
          | _ ->
              prerr_endline
                (Printf.sprintf
                   "baguette: BAGUETTE_CHRONO=%S is not a setting. Use a level count >= \
                    0 or off."
                   v);
              exit 2));
    pb_jump =
      (match Sys.getenv_opt "BAGUETTE_PB_JUMP" with
      | None | Some ("" | "0" | "off") -> false
      | Some ("1" | "on") -> true
      | Some v ->
          prerr_endline
            (Printf.sprintf
               "baguette: BAGUETTE_PB_JUMP=%S is not a setting. Use on or off." v);
          exit 2);
    jump_reuse =
      (match Sys.getenv_opt "BAGUETTE_JUMP_REUSE" with
      | None | Some ("" | "0" | "off") -> false
      | Some ("1" | "on") -> true
      | Some v ->
          prerr_endline
            (Printf.sprintf
               "baguette: BAGUETTE_JUMP_REUSE=%S is not a setting. Use on or off." v);
          exit 2);
    trail_save =
      (match Sys.getenv_opt "BAGUETTE_TRAIL_SAVE" with
      | None | Some ("" | "0" | "off") -> Ts_off
      | Some ("1" | "on") -> Ts_on
      | Some "keep" -> Ts_keep
      | Some v ->
          prerr_endline
            (Printf.sprintf
               "baguette: BAGUETTE_TRAIL_SAVE=%S is not a setting. Use off, on or keep." v);
          exit 2);
    pb_only =
      (match Sys.getenv_opt "BAGUETTE_PB_ONLY" with
      | None | Some ("" | "0" | "off") -> false
      | Some ("1" | "on") -> true
      | Some v ->
          prerr_endline
            (Printf.sprintf
               "baguette: BAGUETTE_PB_ONLY=%S is not a setting. Use on or off." v);
          exit 2);
    test_hooks =
      {
        no_test_hooks with
        median_values =
          (* Read here, once, so that every caller building on [default_config] gets it,
             as BAGUETTE_CDCL is; anything but unset or `median` fails the same way. *)
          (match Sys.getenv_opt "BAGUETTE_TEST_VALUE_CHOICE" with
          | None | Some "" -> false
          | Some "median" -> true
          | Some v ->
              prerr_endline
                (Printf.sprintf
                   "baguette: BAGUETTE_TEST_VALUE_CHOICE=%S: the only value is `median` \
                    (D-0148)."
                   v);
              exit 2);
      };
  }

(* D-0367: THE FREE SEARCH'S PB DEFAULTS. Under the free search with the CDCL loop (bin/main.ml:
   neither --fixed-search nor --no-cdcl), every switch of `C'` the environment leaves unset takes
   C''s value: BAGUETTE_PB_ONLY=on (here), BAGUETTE_PB_WAKE=count, BAGUETTE_PB_HYBRID=on and
   BAGUETTE_PB_COUNT_OPEN=on (lib/core/prop/pb.ml), BAGUETTE_PB_CLAUSE=loop (D-0371;
   `rowclause` under D-0367, which BAGUETTE_PB_CLAUSE=rowclause gives back) and
   BAGUETTE_PB_MAX_TERMS=50 (lib/core/pb_analysis.ml), BAGUETTE_PB_PROPAGATE_MAX=50
   (lib/core/learned.ml). Campaign pbcamp3 decided it by D-0356 section 3's rule. A switch given
   in the environment wins, so the former default, the clause loop with its PB rows beside, is
   BAGUETTE_PB_ONLY=off BAGUETTE_PB_WAKE=all BAGUETTE_PB_CLAUSE=row BAGUETTE_PB_PROPAGATE_MAX=0
   BAGUETTE_PB_COUNT_OPEN=off BAGUETTE_PB_HYBRID=off BAGUETTE_PB_MAX_TERMS=0. The three modules'
   values are references set here once, before the search, because they are read at start-up
   and the flags that say which search runs are read after. *)
let free_search_pb_defaults cfg =
  Learned.free_search_default ();
  Pb_analysis.free_search_default ();
  Pb.free_search_default ();
  match Sys.getenv_opt "BAGUETTE_PB_ONLY" with
  | None | Some "" -> { cfg with pb_only = true }
  | Some _ -> cfg

let no_learning = { default_config with learn = false; pb = false }

(* Retention off: every learned constraint is held until the search ends, which is what
   this solver did before M2-L4 (the retention database). The control side of test (c). *)
let no_retention = { default_config with retention = Retention.keep_all }
let no_pb = { default_config with pb = false }

(* The control side of M2-L12's test (a): learning on, every learned constraint
   proof-only. The
   build lib/core/learn.ml's header describes, in which the backjump "would re-reach the
   same fixpoint, re-take the same decision and re-derive the same conflict". *)
let no_propagate_learned = { default_config with propagate_learned = false }

(* -------------------------------------------- nogoods: levelled, filed, combined

   The decision stack as a nogood: one literal per decision, negated, paired with the
   level that decision was taken at. [decisions] is most-recent first and each branch
   opens exactly one level, so the i-th entry sits at [top - i]. *)
let levelled_nogood decisions ~top : nogood =
  List.mapi (fun i l -> (Lit.negate l, top - i)) decisions

(* The level a nogood is FILED at: the deepest decision level it names, or 0.

   The rule (docs/ROADMAP.md M2-L3): "attach the clause at the backjump level, not the
   level being retired". The nogood is consumed by the frame owning its deepest level --
   every frame between there and the conflict skips its sibling and passes the nogood up
   untouched -- so it must survive their wipes and die with that frame's. [Writer.fresh]
   tags an id at the writer's CURRENT level, which is the conflict's, so emitting it where
   it is derived is exactly what would get it deleted on the way out (D-0045's addendum,
   which found that a line filed at the conflict's level dies on the backjump).
   [Justify.with_level] files a line at another level; it came with M2-L1 (the learned
   constraint's proof-side introduction), which introduces learned constraints at
   level 0 the same way. *)
let filed_at (ng : nogood) = List.fold_left (fun a (_, l) -> Stdlib.max a l) 0 ng

(* Emit a branch nogood at the level it is filed at. The writer is left where it was:
   [branch] owns the level marker either side of this and D-0018 point 4 depends on it. *)
let emit_nogood ctx (ng : nogood) : Writer.cid =
  Justify.with_level ctx (filed_at ng) (fun () ->
      Justify.emit ctx (Explanation.clause (List.map fst ng)))

let mentions_level (ng : nogood) lvl = List.exists (fun (_, l) -> l = lvl) ng

(* [Learn.minimise_with], with what it removed recorded. See [stats.n_min_dropped]. *)
let minimise stats policy (xs : nogood) : nogood =
  let out = Learn.minimise_with policy xs in
  stats.n_min_dropped <- stats.n_min_dropped + (List.length xs - List.length out);
  out

(* Resolve two sibling nogoods on the decision they disagree about, then minimise.

   Dropping every pair at [lvl] from the union IS the resolution step: the two clauses
   carry [l] and [~l] there and nothing else at that level, so the resolvent is the rest
   of both. It is [rup] for the checker because both parents are still live -- which is
   why the wipe comes after (D-0018 point 4). Deduplicated by literal, then ordered by
   descending level, so the result is a function of the two clauses and not of the order
   they were built in (test (f)).

   The deduplication keeps the FIRST pair of each literal, in [joined]'s order,
   as the fold over a list did ([List.exists Lit.equal] on the pairs kept so far, then
   [acc @ [pair]]); the kept literals are a [Lit_tbl] and the pairs are consed and
   reversed once, so a combine at depth [d] is O(d) and not O(d^2) string compares. The
   sort compares levels with [Int.compare], which on ints is the [Stdlib.compare] it
   replaces (D-0186). *)
let combine_nogoods stats policy (a : nogood) (b : nogood) ~lvl : nogood =
  let joined = List.filter (fun (_, l) -> l <> lvl) (a @ b) in
  let kept = Lit_tbl.create 64 in
  let deduped =
    List.rev
      (List.fold_left
         (fun acc ((l, _) as pair) ->
           if Lit_tbl.mem kept l then acc
           else (
             Lit_tbl.replace kept l ();
             pair :: acc))
         [] joined)
  in
  minimise stats policy (List.stable_sort (fun (_, i) (_, j) -> Int.compare j i) deduped)

(* ------------------------------------------------------------------------------ dfs *)

(* D-0018 point 4 (the nogood before the wipe), made loud. The nogood cites decisions that
   live at [lvl]; the [w] that retires them must come *after* it, and the writer must
   already have stepped down to the parent level, or the nogood is filed at a level its
   own [w] is about to wipe. Under the audit the id is checked to be live as well, which
   catches the same mistake made one call earlier. *)
let wipe_after_nogood ctx ~lvl ~nogood =
  if Debug.enabled then
    Debug.check
      "D-0018.4: the nogood is emitted, at the parent level, before the branch's level \
       is wiped" (fun () ->
        Writer.current_level ctx.Justify.writer < lvl
        &&
        let w = ctx.Justify.writer in
        (not (Writer.auditing w)) || Writer.is_live w nogood);
  Justify.wipe_level ctx lvl

(* ----------------------------------------- the root conflict, closed on its trace

   A conflict under NO decision is closed the way every branch is closed (D-0018), with
   an empty decision stack: the root's trace, the conflict's own reason line, and the
   empty clause `rup >= 1 ;` -- the nogood over no decisions, and the line
   `conclusion UNSAT` cites. This is the only root arm since D-0131
   (M8-bits-encoding-T5); the history is at the end of this comment.

   What makes `rup >= 1` RUP here is D-0018's argument for every nogood, with nothing
   to negate: each root pruning's line is on the page with its facts before it
   ([Trace.emit] walks the trail oldest first), the conflict's facts are stated as
   `rup ~fact ... >= 1` ([Trace.conflict_line]), and unit propagation from nothing
   reaches every root bound and then the violated row. The families whose lines are
   NOT RUP against their own rows ([Needs_derivation]: alldiff, gcc, element,
   cumulative) say so on a conflict that carries facts, [Store.conflict]'s [c_ahead],
   and [conflict_line] writes their derivation ahead of the facts line as
   [Trace.derive_ahead] writes it ahead of each of their trace lines: a counting
   argument is still a `pol`, written once, and the empty clause is one propagation
   past it.

   A conflict with NO facts is written the way the under-a-decision arm of [dfs] writes
   it -- its derivation goes on the page -- with ONE exception, [weakened_row_only]: a
   derivation that is one model row with literal axioms added and nothing else. That is
   [int_lin_le]'s factless conflict, a slack below zero on the DECLARED box: adding
   axioms to a row cannot make it contradictory if the row was not, so the row itself
   has coefficients that cannot reach its degree, and the checker's propagation sees
   that unaided. Writing the derivation there would put D-0028's Theta(w)-token `pol`
   back on every model infeasible at its declared bounds, for a line nothing needs. No
   other factless derivation has that property -- a pigeonhole that empties a domain
   (alldiff's Hall and Regin passes, gcc's capacity), element's empty index, each a
   counting row the checker cannot reach by propagation -- and each is written. The
   flag is deliberately NOT the gate for the factless case: alldiff's Regin pigeonhole
   reaches here with [c_ahead] unset (its conflict is built outside the
   [deriving_ahead] bracket its removals run in), and a gate on the flag closed that
   scene on `rup >= 1` with nothing under it, which 3.0.2 refused (measured,
   test_prop.ml's regin (c)). The shape of the derivation is the honest criterion: it
   is what the checker reads.

   The one shape that short-circuits is a conflict whose explanation is already the
   empty clause -- a disequality every one of whose variables the model declares fixed
   (D-0019) -- emitted once rather than twice.

   History. There used to be two root arms. D-0013 closed the no-decision case with "the
   propagator's own derivation IS the contradiction" -- for [int_lin_le] a `pol` that
   weakens every other variable out of the row, divides and adds down to `0 >= k` -- and
   a second arm (D-0022: a root conflict is its own contradiction only if its derivation
   is numeric) took over where that sentence was false: a [Clause] conflict (int_ne with
   everything fixed is a constraint, not a contradiction: "The constraint with ID <n> is
   not contradicting, as specified by the hint"), a [Combine] that folded a hole's
   clause in as a cited summand (M1-T44), a counting row added to an order-currency row
   (M4-T2, D-0064). Three predicates told the arms apart -- [rests_on_a_clause],
   [mixes_currencies], [root_needs_trace] -- each a structural reading of the derivation
   standing in for the question "does this `pol` close?", and each was wrong once before
   it was right (D-0064; M7-T22/D-0086 for a [Defining] nested under a [Term]). D-0127
   then measured the `pol` the first arm wrote: Theta(w) tokens per variable of declared
   width w, 29.8 MB and 12 s at w = 10^6 on a two-variable model infeasible by
   inspection (D-0028), stating the contradiction a `rup` states in 8 bytes. The
   derivation was never what made the refutation checkable; the trace was, exactly as
   under a decision. So D-0131 removed the arm that emitted it, and the predicates with
   it. *)
let weakened_row_only (e : Explanation.t) =
  match Explanation.force e with
  | Explanation.Combine _ as c ->
      let rows =
        List.filter
          (function
            | Explanation.Term (_, t) -> (
                match Explanation.force t with
                | Explanation.Model_row _ -> true
                | _ -> false)
            | Explanation.Weaken _ | Explanation.Defining _ | Explanation.Linear_term _ ->
                false
            (* D-0275: two rows or more, never the one row this asks for *)
            | Explanation.Rows _ -> true)
          (Explanation.expand_rows c)
      in
      List.length rows = 1
      && Explanation.summands_for_all
           (function
             | Explanation.Weaken _ -> true
             (* An uncited term is the declared-range weakening (D-0132 section 2.4, the
                bits encoding of a linear row). *)
             | Explanation.Linear_term r -> r.lt_cited = []
             | Explanation.Term (_, t) -> (
                 match Explanation.force t with
                 | Explanation.Model_row _ -> true
                 | _ -> false)
             | Explanation.Rows _ -> true
             | Explanation.Defining _ -> false)
           c
  | _ -> false

let close_root_conflict ctx trace store (c : Store.conflict) =
  let e = c.Store.c_why in
  Trace.emit ctx trace store;
  let line = Trace.conflict_line ctx trace c in
  (* Nothing may mint an atom once the refutation is written (D-0130 section 5.4, the
     bits encoding's on-demand atoms, M8-bits-encoding-T2; D-0053, a line over a
     contradictory database is not checked). The guard closes just before the empty
     clause, which names no literal, and AFTER a factless conflict's derivation, because
     that derivation may name atoms nothing earlier minted (D-0237, a review fix): an
     all-fixed disequality's [Resolve] over a bits row (ne.ml records no facts for it at
     the root) cites the atoms of every term's fixed value, and an ORDER variable's bridge
     is minted only where a bits derivation first cites it. Closing before it made the
     default run die in [Encoding.ensure_atom] on a model the order encoding refutes.

     Minting there is sound. Every line VeriPB accepts is sound over any database, a
     `red` included (the redundance theorem), so a mint cannot make the UNSAT verdict
     wrong. What D-0053 warns about is the CHECK: over a database unit propagation
     already refutes, the lines are accepted whatever they say. Measured on 16 models
     main 121a1ce died on (test/models/root_bits_*, and 12 fuzz seeds): in 14 the
     database is already UP-contradictory before the derivation, so its lines are
     unchecked there, as closing earlier would not have changed; in 2 it is not, and
     the derivation is load-bearing for the `rup >= 1`. Every line minted on these 16
     was an order bridge (a `rup`, no witness), never a bits `red` pair. The mint code
     is the one test_mutation's bits lanes check over satisfiable models. *)
  let close () = Encoding.close_atoms ctx.Justify.encoding in
  match Explanation.force e with
  | Explanation.Clause { lits = []; _ } ->
      close ();
      Justify.emit ctx e
  | forced ->
      (match (line, forced) with
      (* A [Resolve] -- a choice derivation over bits, e.g. a disequality all of whose
         terms are fixed -- is arithmetic too (D-0134, M8-bits-encoding-T3). *)
      | ( None,
          ( Explanation.Combine _ | Explanation.Cut _
          | Explanation.Resolve { parts = _; _ } ) )
        when not (weakened_row_only e) ->
          (* Factless: [conflict_line] wrote nothing, so the derivation is written here,
             as the under-a-decision arm of [dfs] writes it -- unless it is one row
             weakened, which the checker refutes unaided. *)
          ignore (Justify.emit ctx e : Writer.cid)
      | _ -> ());
      close ();
      Justify.emit ctx (Explanation.clause [])

(* -------------------------------------- a decision that settled at a hole: the bridge

   THE RULE. For each decision on the path whose push settled past a hole, [bridges]
   writes one line, the BRIDGE (M1-T55):

       rup 1 <the bound the trail recorded> 1 ~<the bound the decision assumed>
              1 ~<each ancestor decision> >= 1 ;

   read as a clause: "under these decisions, [x >= lo + 1] implies [x >= m]". It is
   globally valid -- every ancestor it rests on is negated into it, which is form (a) of
   this module's header. It is emitted lazily, after [Trace.emit] and before the nogood,
   because a [rup] does not inherit the solver's root fixpoint, so the trace the
   exclusion propagates along has to be on the page first (D-0021: every pruning gets a
   trace line). It changes no tree: no order, no split, no domain and no decision literal
   is touched, and a run that never splits at a hole emits byte-for-byte the proof it
   emitted before: when the bridge landed, the bytes were unchanged on every model in
   test/models/ but the one added for that task.

   WHY IT IS NEEDED. [spec_order] splits at [d_split = lo] and [explore_ge] pushes
   [set_lo v (lo + 1)]. [Domain.settle] re-establishes I-D2 by walking a bound over a
   hole, so when [lo + 1] is a hole the trail entry records [x >= m] for the next value
   [m] actually in the domain, while the literal that branch assumed -- and the one its
   nogood negates -- is [x_ge_(lo+1)]. The nogood therefore claims to have refuted
   [x >= lo + 1] on the strength of having explored only [x >= m].

   That claim is *true*. The values [lo + 1 .. m - 1] are excluded by constraints (I-P1),
   and where a propagator needed an ancestor decision to exclude them the nogood is
   conditioned on exactly those decisions. What is not automatic is that veripb can
   *find* it. A [rup] check asserts the decisions and unit propagates one constraint at a
   time; a pure hole removal moves no bound, so lib/core/trace.ml's [claims] writes no
   line for it (that function says so itself, and M1-T56 is the same sentence from the
   other end). The exclusion is on the page only as whatever the punching constraint's
   own rows happen to unit propagate. The bridge is exactly the one fact the nogood's own
   check had been deriving implicitly, made a line veripb checks at the decision that
   made it, naming the variable and both bounds: when it stops holding, the proof is
   rejected *there* rather than at a nogood several inferences away -- or, worse,
   accepted because some other route through the branch happened to close.

   For every propagator M1 had, the implicit route was enough -- which is why M2-T11
   measured 2051 hole splits out of 495723 over 108000 runs with **not one veripb
   rejection**. A hole was punched only by a disequality (lib/core/prop/ne.ml,
   [int_lin_ne]); its .opb encoding is a bounded number of rows over that constraint's
   own literals; and PB unit propagation over one such row reproduces exactly the bounds
   reasoning the propagator did, given the other terms' bounds -- which are on the page
   either as a trace line or as a decision the nogood itself asserts. So the proof rested
   on a property of *the encoding of the propagator set of the time*, stated nowhere and
   checked by nothing. M4's [all_different] prunes from a Hall set, whose reason is not
   one row, and that property ends there.

   THE ROUTES NOT TAKEN (docs/ROADMAP.md M1-T55). Guarding [spec_order] the way
   [random_order] was then guarded was rejected: the split would no longer be at [lo],
   which is docs/SPEC.md 3.4's indomain_min, so it is a normative change that moves every
   model's proof to pay for a defect that has never been observed -- and that guard was
   not total anyway, its fallback after eight misses being [lo] itself, which is where it
   refused to land. Making the decision's trail entry land exactly on the literal its
   nogood negates was rejected because **it cannot be done**: the low side lands exactly
   iff [k] is in the domain and the high side iff [k + 1] is, so demanding both is
   demanding that old guard's condition, and a complementary literal pair at a hole
   boundary always leaves one side settling. Choosing the literal from the settled bound
   instead only moves the gap to the other side, where it is worse: the two children's
   nogoods then no longer resolve on one literal.

   With the bridge on the page a hole split is harmless, so M1-T45 removed
   [random_order]'s guard and the 0.4% of tree shapes it used to give up are back;
   [random_order]'s header records the evidence, and [test_hole_split_sweep] is the
   test. *)

(* The decision pushes of the open levels, oldest first, each with the trail index it
   sits at: each is the first trail entry of its own level, which is what
   [check_decision_landed] and [Store.is_level_start] assert from their two sides. A level
   that has been opened but whose push has not landed (the [Store.Conflict] arms of
   [explore_le]/[explore_ge]) contributes no entry, which is what makes the walk below
   line up on the ancestors and drop the literal that never made it onto the trail.

   The index is carried because [Store.remover] is asked "which entry took [v] out of
   this variable's domain *before* this point", and the point is a trail position. It is
   the same ~before [Trace.settle_facts] passes for a propagator's settle; M1-T66 asks it
   for a decision's.

   Read off the LEVEL MARKS, one per open level, instead of asking
   [Store.is_level_start] at every trail position, which made every conflict pay for the
   whole trail (D-0152, row S3 of D-0140). An entry is a level start iff some open mark
   sits at its position (that is what [Store.is_level_start] counts since D-0142, the
   complexity pass's first batch over the engine and the store), the marks are
   monotone (I-T2), and an empty level shares its position with the next one, so the
   marks below the trail's end, with repeats dropped, are exactly the positions the scan
   kept, in the same ascending order (I-T2: the trail is ordered by level).
   [decision_entries_scan] is the old walk, kept as the specification: [BAGUETTE_DEBUG]
   compares the two at every call. *)
let decision_entries_scan store =
  let n = Store.trail_length store in
  let acc = ref [] in
  for i = n - 1 downto 0 do
    if Store.is_level_start store i then acc := (i, Store.trail_entry store i) :: !acc
  done;
  !acc

let decision_entries store =
  let n = Store.trail_length store in
  let rec go prev acc = function
    | [] -> List.rev acc
    | m :: rest ->
        if m >= n || m = prev then go prev acc rest
        else go m ((m, Store.trail_entry store m) :: acc) rest
  in
  let entries = go (-1) [] (Store.level_marks store) in
  if Debug.enabled then
    Debug.check "D-0152: decision_entries over the marks agrees with the trail scan"
      (fun () ->
        List.equal
          (fun (i, (e : Store.entry)) (j, e') -> i = j && e == e')
          entries (decision_entries_scan store));
  entries

(* Did this push land somewhere strictly stronger than its literal names, and if so on
   what? [Some cond] is the bound the trail actually recorded; [None] means the push
   landed exactly and there is nothing to bridge, which is the overwhelmingly common
   case -- and, before M1-T45, the only one [random_order] would produce.

   The literal's polarity says which side the branch took: [x_ge_b] is the high side, so
   the low bound moved and lands exactly on [b]; [~x_ge_b] is [x <= b - 1], so the high
   bound moved and lands exactly on [b - 1].

   M1-T66 adds the second half of the answer: *which holes* the push walked over to get
   there. They are the run of holes of the pre-push domain between the literal's own
   bound and the one the trail recorded, and they are what the bridge's [rup] silently
   depends on -- [Trace.holes_below]/[holes_above] are the same two functions
   [Trace.lines] uses for a propagator's settle, asked here for a decision's. Their run
   can reach past the literal's bound (it stops at the first value the domain still
   holds, which may be below it), so it is trimmed to the values the push actually
   crossed rather than trusted wholesale. *)
let settled_bound encoding (e : Store.entry) name (l : Lit.t) =
  let b = Lit.value l.Lit.v in
  if l.Lit.positive then
    let m = Domain.lo e.Store.now in
    if m <= b then None
    else
      let holes = List.filter (fun v -> v >= b) (Trace.holes_below e.Store.old m) in
      Some (Encoding.ge encoding name m, holes)
  else
    let h = Domain.hi e.Store.now in
    if h >= b - 1 then None
    else
      let holes = List.filter (fun v -> v <= b - 1) (Trace.holes_above e.Store.old h) in
      Some (Encoding.le encoding name h, holes)

(* Does this entry plausibly belong to this decision literal? The walk pairs two lists
   that are built independently -- the open levels' pushes from [Store], the assumed
   literals from [dfs]'s own recursion -- and a pairing that has slipped would write a
   line about the wrong variable, which is the kind of mistake that verifies anyway
   (a true clause about some other variable is still a true clause). So it is checked
   rather than assumed, and a mismatch stops the walk instead of guessing. *)
let aligned store (e : Store.entry) (l : Lit.t) =
  Lit.is_order l.Lit.v
  && String.equal (Store.name store e.Store.var) (Lit.owner l.Lit.v)
  &&
  if l.Lit.positive then Domain.lo e.Store.now > Domain.lo e.Store.old
  else Domain.hi e.Store.now < Domain.hi e.Store.old

(* ---------------------------------------- the bridge leaves a record (M1-T66)

   Why its absence is invisible, and what this record does about it.

   The bridge says "under these decisions, [x >= b] implies [x >= m]". When veripb checks
   the nogood it asserts every decision and unit-propagates, and it reaches [x >= m] on
   its own by two independent routes, either of which suffices:

     1. the hole's own trace line. Since M1-T56 an interior hole gets a line of its own,
        the clause [x <= v-1 \/ x >= v+1], and [Trace.emit] has already put every such
        line on the page by the time [bridges] runs (D-0021 fixes that order). Asserting
        [x >= b] falsifies [x <= b-1], so the hole line at [v = b] unit-propagates
        [x >= b+1], and a run of holes chains;
     2. failing that, the disequality's own [.opb] rows. I-X10: [Ne] is the only thing in
        M1 that punches a hole, and [int_lin_ne]'s two big-M rows unit-propagate the
        exclusion once the bounds on the line's own tail are assumed.

   Route 2 is in the model file and can never be retired, so within M1's constraint
   vocabulary there is no scene in which removing this function makes a checker reject.
   That is not an argument for removing it -- it is an argument that M1 cannot *observe*
   it, which is a different statement and a weaker one. M2-L3's learned clauses cite
   across levels, which is exactly the case I-S4's level argument does not cover, and the
   settle step is what those citations need to be able to name.

   So what this function now leaves behind is the derivation, as data: [record_bridge]
   files a [bridge] on [stats], and [Trace.record_citation] files one I-S4 edge per hole
   whose line the page names. Both are checkable without reading a byte of the proof, and
   the second puts the decision settle inside the invariant audit it was previously
   outside of. [test/unit/test_matrix.ml]'s [bridge_derivation] is the test that reads
   them. *)
let bridges (ctx : Justify.ctx) trace stats store (decisions : Lit.t list) : Lit.t list =
  (* The decision literals the lines emitted below rest on (M7-T6, D-0070). A bridge is
     stated as "claim \/ ~l \/ ~ancestors", and its own [rup] reaches [claim] only once
     [l] and every ancestor are asserted -- by the hole line at [v] (route 1) or by the
     disequality's .opb rows (route 2), both of which need those decisions on the trail.
     So a nogood that drops one of them stops entailing this line, and its [rup] fails
     at the nogood rather than here. The caller unions this back into the nogood; see
     [dfs]'s conflict arm.

     [protect (l :: ancestors)] used to scan every ancestor against the list, O(d^2)
     string compares per settled decision at depth [d]. Membership is [seen] now, and
     only the literals walked since the previous [protect] ([fresh], newest first) are
     offered: every older ancestor was offered then, so it is in [seen] and the scan
     skipped it. [l] itself is offered at its own call and goes into [fresh] like any
     decision, where [seen] skips it next time. So each literal is prepended at the
     same call and in the same order as before, and the list returned is the same
     (D-0186). *)
  let protected = ref [] in
  let seen = Lit_tbl.create 16 in
  let protect ls =
    List.iter
      (fun l ->
        if not (Lit_tbl.mem seen l) then (
          Lit_tbl.replace seen l ();
          protected := l :: !protected))
      ls
  in
  let fresh = ref [] in
  let rec go entries rev_decisions ancestors =
    match (entries, rev_decisions) with
    | [], _ | _, [] -> ()
    | (i, (e : Store.entry)) :: es, (l : Lit.t) :: ls ->
        if not (aligned store e l) then
          Debug.check
            "M1-T55: the open levels' pushes and the assumed decision literals line up"
            (fun () -> false)
        else
          let name = Store.name store e.Store.var in
          (match settled_bound ctx.Justify.encoding e name l with
          | None -> ()
          | Some (cond, holes) -> (
              match
                Trace.claim_of_cond ~what:"the bound a decision settled onto" ~name cond
              with
              | None ->
                  (* The settled bound is the declared one, so the claim is vacuous and
                     no literal exists to state it -- nothing to bridge. *)
                  ()
              | Some claim ->
                  (* A push that landed strictly stronger than its literal landed there
                     because [Domain.settle] walked it over something. If that run is
                     empty the two halves of this module disagree about what a settle is,
                     and the bridge below would be a line with nothing under it. *)
                  if Debug.enabled then
                    Debug.check
                      (Printf.sprintf
                         "M1-T66: %s settled onto %s, so the push crossed at least \
                          one                         hole"
                         (Lit.to_string l) (Lit.to_string claim))
                      (fun () -> holes <> []);
                  let lits = claim :: Lit.negate l :: List.map Lit.negate ancestors in
                  (* The origin is a thunk, rendered only by the writer's audit or the
                     mutation knob, as [Trace]'s are (D-0145; D-0152, D-0140's row J6). *)
                  let origin () =
                    Printf.sprintf "M1-T55: %s settled onto %s" (Lit.to_string l)
                      (Lit.to_string claim)
                  in
                  protect (l :: !fresh);
                  fresh := [];
                  let cid = Justify.emit_rup_clause_lazy ctx ~origin lits in
                  let level = Writer.current_level ctx.Justify.writer in
                  let cited, unnamed =
                    List.fold_left
                      (fun (cited, unnamed) v ->
                        match Store.remover store ~before:i ~var:e.Store.var v with
                        | None -> (cited, v :: unnamed)
                        | Some rem -> (
                            match Trace.hole_line_of trace rem v with
                            | None -> (cited, v :: unnamed)
                            | Some w ->
                                Trace.record_citation trace ctx.Justify.writer ~citing:cid
                                  ~citing_level:level ~cited:w.Trace.w_cid
                                  ~cited_level:w.Trace.w_level ~hole:v;
                                ((v, w.Trace.w_cid, w.Trace.w_level) :: cited, unnamed)))
                      ([], []) holes
                  in
                  record_bridge stats
                    {
                      br_var = name;
                      br_assumed = l;
                      br_settled = claim;
                      br_ancestors = ancestors;
                      br_holes = holes;
                      br_cited = List.rev cited;
                      br_unnamed = List.rev unnamed;
                      br_cid = cid;
                      br_level = level;
                    }));
          fresh := l :: !fresh;
          go es ls (l :: ancestors)
  in
  go (decision_entries store) (List.rev decisions) [];
  !protected

(* Give the learned PB ROW a runtime consumer (M2-L13; D-0054: a proof line and a
   propagation explanation are different objects).

   This is the row's whole point, so it is worth saying what it is NOT. It is not a
   conversion: nothing here asks [Learned.to_linear_row] whether the row can be read back
   as an integer linear row over the declared box. That predicate was a PROOF-side test
   standing in for a solving-side one (D-0050 named it "the right predicate used as the
   wrong gate"; D-0054 named why), and M2-L13 took it out of this path entirely --
   [Learned.to_linear] and [Learned.instance] are gone, and [to_linear_row] survives only
   as [n_pb_converts], which bin/main.ml already labels MEASURED ONLY.

   What replaces it is [Pb.of_terms], which instantiates the row AS A PB CONSTRAINT over
   the order literals it already names, and declines only on a literal that has no bound
   to move ([Lit.Eq]) or a name the encoding does not declare. Those are the two refusals
   [Clause.of_lits] and [global_of] already make, for the same reasons.

   AND TELL RETENTION IT HAS ONE, exactly as M2-L12's [register_learned] does: a trace
   line from a registered instance is RUP only while the learned constraint is on the
   page, so [Retention.cite] must refuse eviction of this id. The cap is SOFT since
   M2-L12, so a cited constraint is refused eviction and the refusal is counted; this row
   creates more citations and nothing else about that mechanism changes.

   THE EMPTY CONTRADICTION IS REGISTERED TOO, deliberately. A row with no terms and a
   positive degree is the constraint `0 >= b`, i.e. FALSE, derived by [pol] from model
   rows alone and stated at level 0 -- so if it is on the page at all the model is
   unsatisfiable, and a propagator for it conflicting at the next node is the correct
   reading of the object rather than a degenerate case to special-case away. Suppressing
   it would be deciding, on this side, that the proof-side derivation is not to be
   believed. [Search.n_pb_nondegenerate] is how many rows are not this. *)
(* THE CLAUSE CASE's test (D-0350): does instance [id] give the single PB analysis no row
   richer than a clause for the entry at trail position [at] (-1: the conflict)? No row
   (the analysis then takes the entry's facts as a clause) or a row with no coefficient
   below its degree. A row answered per query (all_different's, gcc's, cumulative's
   derived rows) is asked with the analysis's own query, the pivot the entry's bound,
   until it once answers a row richer than a clause: from then on the instance is taken
   as richer without asking (its derived rows are built again by the analysis that
   follows, and asking each time built them twice). A static row is read once per
   instance. Both memories are [stats.clausal]. *)
let instance_clausal engine store stats id ~at ~pivot =
  if id = Store.no_prop || id < 0 then true
  else (
    if id >= Bytes.length stats.clausal then (
      let b = Bytes.make (Int.max (id + 1) (2 * Bytes.length stats.clausal)) '\000' in
      Bytes.blit stats.clausal 0 b 0 (Bytes.length stats.clausal);
      stats.clausal <- b);
    let clause_row (r : Propagator.pb_row) =
      not (Pb_analysis.more_than_a_clause (Learned.of_pb_row r))
    in
    if Engine.row_per_query engine id then
      Bytes.get stats.clausal id <> '\002'
      &&
      match
        Engine.row_of engine store
          ~query:{ Propagator.q_at = at; q_pivot = pivot; q_pb_only = true }
          id
      with
      | None -> true
      | Some r ->
          clause_row r
          ||
          (Bytes.set stats.clausal id '\002';
           false)
    else
      match Bytes.get stats.clausal id with
      | '\001' -> true
      | '\002' -> false
      | _ ->
          let v =
            match Engine.row_of engine store id with
            | None -> true
            | Some r -> clause_row r
          in
          Bytes.set stats.clausal id (if v then '\001' else '\002');
          v)

exception Rich_entry

(* The bound entry [e] established, as the literal the PB analysis pivots on when it
   resolves the entry: the new upper bound if it moved, else the new lower bound. *)
let entry_claim store (e : Store.entry) =
  let name = Store.name store e.Store.var in
  if Domain.hi e.Store.now < Domain.hi e.Store.old then
    Lit.le name (Domain.hi e.Store.now)
  else Lit.ge name (Domain.lo e.Store.now)

(* BAGUETTE_PB_COUNT_DIAG (D-0353): the diagnosis's clock, and every
   BAGUETTE_PB_COUNT_DIAG_EVERY conflicts its dump with the learned database's size (every
   live entry and its terms, and the same for the PB rows). Decides nothing. *)
let cdiag_conflict stats engine store =
  Pb.cdiag_clock := stats.conflicts;
  if stats.conflicts mod Pb.cdiag_every = 0 then (
    let n = ref 0 and terms = ref 0 and pn = ref 0 and pt = ref 0 in
    List.iter
      (fun e ->
        incr n;
        terms := !terms + Retention.entry_size e;
        if Retention.entry_origin e = "M2-L6 learned PB row" then (
          incr pn;
          pt := !pt + Retention.entry_size e))
      (Retention.live_entries stats.db);
    Printf.eprintf "cdiag-db clock=%d live=%d terms=%d pbrows=%d pbterms=%d\n"
      stats.conflicts !n !terms !pn !pt;
    Pb.cdiag_dump store ~live:(fun id -> not (Engine.removed engine id)))

(* D-0400, BAGUETTE_ROW_MARGIN=1 (a diagnostic; it decides nothing, so the search is the
   same with or without it): THE MARGINAL STRENGTH of a learned row that says more than a
   clause. Each such row learned by the single PB analysis under BAGUETTE_PB_CLAUSE=loop
   keeps the clause loop's 1UIP clause of the same conflict as its SHADOW (the clause it
   replaced); every bound the row's instance moves is then classed by what the shadow would
   have done at that trail position, the domains read as they stood just before the entry
   ([Pb_analysis.lo_before], [hi_before]): [same] the shadow is unit there on a literal of
   the pruned variable and direction at least as strong; [weaker] unit on that variable and
   direction but weaker; [silent] otherwise (not unit, or unit elsewhere); [unread] a
   literal that is not an order literal. One `row-margin:` line at exit. *)
let margin_on = Sys.getenv_opt "BAGUETTE_ROW_MARGIN" = Some "1"
let shadow_next : Lit.t list option ref = ref None
let shadows : (int, Lit.t array) Hashtbl.t = Hashtbl.create 64
let mg = Array.make 9 0
(* rows, prunes, same, weaker, silent, unread; then the conflicts that learned such a row
   whose jump is below (closer to the root than), equal to, or above the clause's level *)

let () =
  if margin_on then
    at_exit (fun () ->
        Printf.eprintf
          "row-margin: rows=%d prunes=%d same=%d weaker=%d silent=%d unread=%d \
           jump_lower=%d jump_same=%d jump_higher=%d\n\
           %!"
          mg.(0) mg.(1) mg.(2) mg.(3) mg.(4) mg.(5) mg.(6) mg.(7) mg.(8))

(* The bound a positive or negative order literal states: [`Lo k] (x >= k) or [`Hi k]
   (x <= k); [None] for another kind. *)
let lit_bound (l : Lit.t) =
  match l.Lit.v with
  | Lit.Ge (nm, k) -> Some (nm, if l.Lit.positive then `Lo k else `Hi (k - 1))
  | Lit.Eq _ | Lit.Bit _ -> None

let classify_margin store id at =
  match Hashtbl.find_opt shadows id with
  | None -> ()
  | Some cl -> (
      mg.(1) <- mg.(1) + 1;
      let e = Store.trail_entry store at in
      match lit_bound (entry_claim store e) with
      | None -> mg.(5) <- mg.(5) + 1
      | Some (pnm, pb) -> (
          (* each clause literal: [1] true, [-1] false, [0] open, before [at]; [2] unread *)
          let status (l : Lit.t) =
            match lit_bound l with
            | None -> 2
            | Some (nm, b) -> (
                match Store.var_named store nm with
                | None -> 2
                | Some x -> (
                    let lo = Pb_analysis.lo_before store x at
                    and hi = Pb_analysis.hi_before store x at in
                    match b with
                    | `Lo k -> if lo >= k then 1 else if hi < k then -1 else 0
                    | `Hi k -> if hi <= k then 1 else if lo > k then -1 else 0))
          in
          let st = Array.map status cl in
          if Array.exists (fun v -> v = 2) st then mg.(5) <- mg.(5) + 1
          else
            let n = Array.length cl in
            let nfalse = Array.fold_left (fun a v -> if v = -1 then a + 1 else a) 0 st in
            let unit_lit =
              if nfalse = n - 1 then (
                let r = ref None in
                Array.iteri (fun i v -> if v = 0 then r := Some cl.(i)) st;
                !r)
              else None
            in
            match Option.bind unit_lit lit_bound with
            | Some (nm, b) when String.equal nm pnm -> (
                match (b, pb) with
                | `Lo k, `Lo a ->
                    if k >= a then mg.(2) <- mg.(2) + 1 else mg.(3) <- mg.(3) + 1
                | `Hi k, `Hi a ->
                    if k <= a then mg.(2) <- mg.(2) + 1 else mg.(3) <- mg.(3) + 1
                | _ -> mg.(4) <- mg.(4) + 1)
            | _ -> mg.(4) <- mg.(4) + 1))

let register_learned_pb engine store ctx stats ~bump ~cid ~(row : Learned.t) =
  let decl = Learned.decl_of_encoding ctx.Justify.encoding in
  let id = Engine.next_id engine in
  match Learned.pb_instance ~id ~row_id:cid ~bump store ~decl row with
  | None ->
      stats.n_pb_inst_declined <- stats.n_pb_inst_declined + 1;
      false
  | Some inst ->
      (* Behind [Retention.gate], so a policy that detaches can evict it (D-0139 made the
         learned database evictable). *)
      Engine.add engine (Retention.gate stats.db store ~cid inst);
      stats.n_pb_instances <- stats.n_pb_instances + 1;
      set_learned_kind stats id kind_pb;
      (match !shadow_next with
      | Some lits when margin_on ->
          shadow_next := None;
          mg.(0) <- mg.(0) + 1;
          Hashtbl.replace shadows id (Array.of_list lits)
      | Some _ | None -> ());
      Retention.cite_lazy stats.db ~cid ~by:(fun () ->
          Printf.sprintf "learned_pb instance #%d, %s (M2-L13)" id (Learned.to_string row));
      true

(* ---------------------------------------------------------------------------
   The backjump level: why the decision closure is RIGHT and not merely safe (M2-L15)
   ---------------------------------------------------------------------------

   lib/core/pb_analysis.ml's closing note handed this on by name: M2-L13 gave the learned
   PB row a runtime propagator, so the sentence "that would change the calculation" had
   stopped being hypothetical and the calculation was owed a redo. Here is the redo.

   FIRST, WHAT THE BACKJUMP IS HERE, because the CDCL word is misleading. [dfs] does not
   undo to a level and resume (the opt-in [cdcl] loop below does). [branch] is a
   recursive DFS, and the backjump is the
   arm below that says [NFail (ng1, cid1) when not (mentions_level ng1 lvl)]: the sibling
   of a decision is skipped exactly when the branch nogood does not name that decision's
   level. So THE BACKJUMP IS A FILTER ON THE NOGOOD, and the level set that filter uses is
   what [learn_at_conflict] returns.

   SECOND, WHAT THE NOGOOD IS. It is a CLAUSE OVER DECISION LITERALS, emitted as a `rup`
   and re-derived by the checker. Dropping level [j] from it is not a heuristic choice
   about where to resume; it is ASSERTING that the conflict follows from the remaining
   decisions alone. A wrong drop is not a slower search, it is a clause that is not
   entailed -- and [emit_nogood] puts it on the page, where veripb refuses it.

   THIRD, THE CURRENCY MISMATCH, which is the answer. The closure's level set answers "on
   which decisions does this conflict rest?" -- [Analysis.decision_closure] resolves every
   non-root node away at every level, so what is left is decisions, declared bounds and
   factless prunings, and [Analysis.decision_levels] says at the point it is read why that
   makes it a dependency set. [Pb_analysis.levels] answers "at which levels did this row's
   literals become falsified?", and [Pb_analysis.asserting_level] answers a third question
   again -- "how far down does this row still propagate?" -- which is the one Le Berre et
   al. (arXiv 2107.13085) show carries NO backjump guarantee over PB. None of the three is
   a rewording of another. Only the first is in the currency the nogood is stated in.

   So the decision closure is not the safe choice among candidates. It is the only
   candidate: the other two do not answer the question being asked.

   WHAT M2-L13 DID CHANGE, and it is the part worth keeping. A learned PB instance's
   pruning is an ordinary trail entry carrying reason facts ([Pb.reason_clause]), so
   [Analysis.analyse ~scope:Everywhere] resolves straight through it and the closure it
   returns already accounts for the row's antecedents -- at whatever levels those sit. The
   calculation WAS redone by M2-L13, by the closure walk, without a line of code. What did
   not change, and could not, is which set drives the filter.

   [pb_level_verdict] is that argument as a MEASUREMENT rather than as this comment. It
   puts the two sets side by side at every conflict where both exist and classifies the
   disagreement, because "they never differ" and "they differ and the PB set is narrower"
   are the two outcomes with opposite meanings and nothing here could previously tell them
   apart. [config.backjump_on_pb] is the break that takes the narrower set, and the
   checker is what says no. *)

(* [closure] and [pb] are both descending, deduplicated, level 0 dropped -- see
   [Analysis.decision_levels] and [Pb_analysis.row_levels], which agree on the shape
   deliberately so that this comparison needs no normalisation. *)
let pb_level_verdict stats ~(closure : int list) ~(pb : int list) ~asserting_level =
  let subset a b = List.for_all (fun x -> List.mem x b) a in
  stats.n_level_compared <- stats.n_level_compared + 1;
  let show ls =
    if ls = [] then "{}" else "{" ^ String.concat "," (List.map string_of_int ls) ^ "}"
  in
  if pb = [] then stats.n_level_pb_empty <- stats.n_level_pb_empty + 1;
  if closure = pb then stats.n_level_same <- stats.n_level_same + 1
  else (
    if subset pb closure then stats.n_level_narrower <- stats.n_level_narrower + 1
    else if subset closure pb then stats.n_level_wider <- stats.n_level_wider + 1
    else stats.n_level_incomparable <- stats.n_level_incomparable + 1;
    if List.length stats.level_diffs_rev < pb_reason_cap then
      stats.level_diffs_rev <-
        Printf.sprintf "closure %s vs pb %s (pb asserts at %d)" (show closure) (show pb)
          asserting_level
        :: stats.level_diffs_rev);
  (* [closure] is descending, so its last element is the lowest level it names. *)
  match List.rev closure with
  | lowest :: _ when asserting_level < lowest ->
      stats.n_level_assert_deeper <- stats.n_level_assert_deeper + 1
  | _ -> ()

(* The stop as asked INSIDE a node, by a conflict's trace and by PB conflict analysis
   (M6-T23, D-0149). [stop_poll_runs = 0] is M6-T9's contract, node entry only, and it
   holds for these two polls as it does for [Engine.propagate]'s. *)
let inner_stop cfg = if cfg.stop_poll_runs > 0 then cfg.stop else fun () -> false

(* PB conflict analysis, alongside the clause (M2-L6). [clause_converts] is whether the
   SAME conflict's M2-L3 clause would have converted, which is what makes [n_pb_stronger]
   a comparison rather than a count.

   Order: this runs AFTER [Learn.introduce] and therefore after the trace lines, the
   conflict line and the bridges. It does not have to -- the derivation cites model rows
   only, which are on the page before the first decision and are retired by nothing, so
   it is the one learned object in this solver with no ordering obligation at all. It
   runs here so that the two learned objects appear in the proof in the order a reader
   would expect, and so that [stats.learned_rev] retires them newest-first.

   The [Debug] check is lib/core/pb_analysis.ml's I-S4 discharge, made a check rather
   than left a paragraph: the derivation must cite constraint ids that are on the page at
   level 0. A [pol] citing a hole line across levels is the violation learn.ml's header
   says M2-L6's reduction steps are the first thing that could write.

   Returns the level set the learned row names, paired with its own asserting level --
   [None] when no row was learned. The return value is DATA for [pb_level_verdict]
   (M2-L15); the default build compares it and acts on none of it. *)
(* BAGUETTE_PB_ONLY (D-0328): the reason of a trail entry whose propagator exposes no PB
   row, as a PB constraint. It is the clause "the entry's facts imply [pivot]", degree 1,
   with the facts of the removers of the holes the entry settled over, as
   [Analysis.analyse] expands them, so that it is implied by the trace lines on the page.
   It is written as a `rup` at the conflict level and cited by its id: it is RUP because
   negating it asserts the facts, the entry's own trace line then gives its bound, and
   the order ladder gives [pivot]. Written at the conflict level, it is wiped by the
   backjump, after the learned row's `pol` that cites it is on the page (that row is
   filed at level 0). Under the frozen assignment of the entry's position the facts are
   all true and [pivot] unassigned, so the clause propagates [pivot] with slack 0, which
   is what [Reduce]'s postcondition asks. [None] for a value or bit literal (not built
   yet), which keeps the analysis's [No_row] fallback. *)
(* D-0397 (BAGUETTE_HINTS=reason): the hint list of a reason or conflict clause, from the
   lines of the entry ([at]) or the conflict line, and the ladder. *)
let reason_hints ?trace ?at store ctx lits =
  match trace with
  | Some trace when (Rup_hints.sites ()).reason ->
      let lines =
        match at with
        | Some at ->
            List.map
              (fun w -> w.Trace.w_cid)
              (Trace.lines_at trace (Store.trail_entry store at))
        | None -> []
      in
      let extra =
        match (at, Trace.last_conflict trace) with
        | None, Some (cid, cl) -> [ Rup_hints.Cl (cid, cl) ]
        | _ -> []
      in
      Trace.hints_for ~site:"reason" ctx trace ~clause:lits ~lines ~extra ()
  | _ -> None

let pb_entry_clause ?trace store ctx stats ~at ~(pivot : Lit.t) : Propagator.pb_row option
    =
  let row_of_clause lits cid =
    Some
      {
        Propagator.r_terms = List.map (fun l -> (1, l)) lits;
        r_degree = 1;
        r_cid = cid;
        r_base = None;
      }
  in
  match pivot.Lit.v with
  | Lit.Eq _ | Lit.Bit _ -> None
  | Lit.Ge (name, _)
    when not (Pb_analysis.is_bound_claim (Store.trail_entry store at) pivot) ->
      (* A weaker rung than the entry's bound: the ladder clause [pivot \/ ~claim], RUP
         along the order ladder (or the bits bridges, whose atoms [Justify.ensure_lit]
         mints). See [Pb_analysis.is_bound_claim]. *)
      let e = Store.trail_entry store at in
      let claim =
        if pivot.Lit.positive then Lit.ge name (Domain.lo e.Store.now)
        else Lit.le name (Domain.hi e.Store.now)
      in
      if not (Writer.is_null ctx.Justify.writer) then Justify.ensure_lit ctx claim;
      let lits = [ pivot; Lit.negate claim ] in
      let hints = reason_hints ?trace ~at store ctx lits in
      let cid =
        Justify.emit_rup_clause_lazy ?hints ctx
          ~origin:(fun () ->
            Printf.sprintf "PB analysis: a rung of trail entry %d's bound (D-0328)" at)
          lits
      in
      stats.lo_pb_ladder_reasons <- stats.lo_pb_ladder_reasons + 1;
      row_of_clause lits cid
  | Lit.Ge _ ->
      let e = Store.trail_entry store at in
      let holes =
        if pivot.Lit.positive then
          Store.settled_over_lo e.Store.old ~cur:(Domain.lo e.Store.now)
        else Store.settled_over_hi e.Store.old ~cur:(Domain.hi e.Store.now)
      in
      let hole_facts =
        List.concat_map
          (fun h ->
            match Store.remover store ~before:at ~var:e.Store.var h with
            | None -> []
            | Some (r : Store.entry) -> Reason.facts r.Store.reason)
          holes
      in
      let lits =
        pivot
        :: List.map Lit.negate
             (Reason.lits_of_facts (Reason.facts e.Store.reason @ hole_facts))
      in
      let hints = reason_hints ?trace ~at store ctx lits in
      let cid =
        Justify.emit_rup_clause_lazy ?hints ctx
          ~origin:(fun () ->
            Printf.sprintf
              "PB analysis: the reason of trail entry %d as a clause (D-0328)" at)
          lits
      in
      stats.lo_pb_clause_reasons <- stats.lo_pb_clause_reasons + 1;
      Some
        {
          Propagator.r_terms = List.map (fun l -> (1, l)) lits;
          r_degree = 1;
          r_cid = cid;
          r_base = None;
        }

(* BAGUETTE_PB_ONLY (D-0328): a conflict whose propagator exposes no PB row starts the
   analysis from the clause of its facts, "not all of these hold", written as a `rup`
   (the conflict's own line, written just before, is the same clause or its derivation).
   [None] for a conflict without facts. *)
let pb_conflict_clause ?trace store ctx stats (c : Store.conflict) () :
    Propagator.pb_row option =
  match List.map Lit.negate (Reason.lits_of_facts (Reason.facts c.Store.c_reason)) with
  | [] -> None
  | lits ->
      let hints = reason_hints ?trace store ctx lits in
      let cid =
        Justify.emit_rup_clause_lazy ?hints ctx
          ~origin:(fun () -> "PB analysis: the conflict's facts as a clause (D-0328)")
          lits
      in
      stats.lo_pb_conflict_clauses <- stats.lo_pb_conflict_clauses + 1;
      Some
        {
          Propagator.r_terms = List.map (fun l -> (1, l)) lits;
          r_degree = 1;
          r_cid = cid;
          r_base = None;
        }

(* D-0341, BAGUETTE_PB_CLAUSE=stronger: does the clause path's 1UIP clause of this conflict
   say something [row] does not? The walk writes nothing; [Pb_analysis.vs_clause] compares
   the two over the level-0 bounds. A row it cannot read is kept. *)
let uip_clause_wins engine store ctx stats cfg (c : Store.conflict) (row : Learned.t) =
  match
    Learn.at_conflict ~policy:cfg.policy ~closure:false store c
      ~scope_of:(Engine.scope engine)
      ~decl:(Learned.decl_of_encoding ctx.Justify.encoding)
  with
  | exception Baguette_proof.Deadline.Stop ->
      stats.stopped_in_analysis <- true;
      raise Limit_hit
  | None -> false
  | Some l -> (
      match Pb_analysis.vs_clause store ~row ~clause:(Learn.lits l) with
      | Pb_analysis.Vs_clause_stronger | Pb_analysis.Vs_incomparable -> true
      | Pb_analysis.Vs_equal | Pb_analysis.Vs_row_stronger | Pb_analysis.Vs_unread ->
          false)

(* D-0361: what a conflict whose PB row is learned (BAGUETTE_PB_ONLY's [sole] path) hands
   the activity heuristic and the LBD's two readers (the restarts, the retention), as
   measurement switches that change the search and are OFF by default, and one diagnostic.

   - BAGUETTE_PB_BUMP=row|uip|union: the variables bumped. [row] (the default, D-0329) the
     row's literals; [uip] the 1UIP clause the clause path learns from the SAME conflict
     ([Learn.bump_lits], the loop with clauses' bump set: the minimised clause under
     BAGUETTE_BUMP=learned), computed by a walk that writes nothing and learns nothing, as
     BAGUETTE_PB_VS_CLAUSE's; [union] both.
   - BAGUETTE_PB_LBD_FROM=row|uip: the LBD the conflict hands [Restart] and [Retention.add]:
     the row's ([Pb_analysis.clause_lbd], else its levels) or that 1UIP clause's.
   - BAGUETTE_LEARN_TRACE=1: one `lt` line on stderr per conflict of the CDCL loop (its
     number, level, the newest decision, the path that learned, the jump, the target, the
     LBD, the learned constraint and the bump set, sorted), to find the first conflict where
     two settings part company (D-0354 did it with a throwaway build). Changes nothing. *)
type pb_bump = Bump_row | Bump_uip | Bump_union

let search_switch name v ~use =
  prerr_endline (Printf.sprintf "baguette: %s=%S is not a setting. Use %s." name v use);
  exit 2

let pb_bump =
  match Sys.getenv_opt "BAGUETTE_PB_BUMP" with
  | None | Some ("" | "row") -> Bump_row
  | Some "uip" -> Bump_uip
  | Some "union" -> Bump_union
  | Some v -> search_switch "BAGUETTE_PB_BUMP" v ~use:"row, uip or union"

let pb_lbd_uip =
  match Sys.getenv_opt "BAGUETTE_PB_LBD_FROM" with
  | None | Some ("" | "row") -> false
  | Some "uip" -> true
  | Some v -> search_switch "BAGUETTE_PB_LBD_FROM" v ~use:"row or uip"

(* - BAGUETTE_PB_BESIDE=on (D-0361 section 3): under BAGUETTE_PB_ONLY, every conflict learns
     the clause loop's 1UIP clause, and the PB analysis (its reasons taken as BAGUETTE_PB_ONLY
     takes them, a clause where a propagator has no row) runs beside it as the default loop's
     M2-L6 analysis does; its row is stated and propagated only when it says more than a
     clause. The default loop's shape with BAGUETTE_PB_ONLY's reasons, a measurement arm. *)
let pb_beside =
  match Sys.getenv_opt "BAGUETTE_PB_BESIDE" with
  | None | Some ("" | "0" | "off") -> false
  | Some ("1" | "on") -> true
  | Some v -> search_switch "BAGUETTE_PB_BESIDE" v ~use:"on or off"

let beside_clause_rows = ref 0

(* - BAGUETTE_PB_IMPLIES=off|clause|both|minimise|minclause (D-0380): under
     BAGUETTE_PB_CLAUSE=loop (the free search's default, D-0371), what a conflict learns
     when the single PB analysis's row says more than a clause but does NOT imply the
     clause loop's minimised 1UIP clause of the same conflict ([Pb_analysis.vs_clause]
     over the level-0 bounds; the walk is made before the analysis on every conflict
     under [loop], so the test reads a clause already at hand). D-0379 section 6: three
     such rows in four under the default.
     [off]    the row, D-0371's default and this switch's: the search is then the
              default's byte for byte;
     [clause] the 1UIP clause in place of the row (D-0341's [stronger] for the rows that
              say more than a clause): nothing of the row is written;
     [minimise] the analysis goes on past its stop and resolves away, with their trail
              entries' reasons as clauses, the row's terms the minimisation removed from
              the cut ([Pb_analysis.analyse_int]'s [minimise_then_finish]), and the row it
              ends on is learned (D-0380 section 2: 0.86 of the rows that do not imply the
              clause imply the cut before the minimisation);
     [minclause] [minimise], then [clause] on the row it gives;
     [both]   the clause strictly stronger: the clause; the two incomparable: BOTH, each
              its own derivation (the row's `pol`, the clause's `rup`), its own retention
              entry with its own LBD, its own runtime instance and its own deletion (I-X2);
              the clause drives the jump (its asserting level), the restarts read its LBD
              and the activity heuristic bumps its literals, as the loop does for a clause.
   A row that implies the clause is learned alone under every setting. *)
type pb_implies =
  | Implies_off
  | Implies_clause
  | Implies_both
  | Implies_minimise
  | Implies_minclause

let pb_implies =
  match Sys.getenv_opt "BAGUETTE_PB_IMPLIES" with
  | None | Some ("" | "off") -> Implies_off
  | Some "clause" -> Implies_clause
  | Some "both" -> Implies_both
  | Some "minimise" -> Implies_minimise
  | Some "minclause" -> Implies_minclause
  | Some v ->
      search_switch "BAGUETTE_PB_IMPLIES" v
        ~use:"off, clause, both, minimise or minclause"

(* D-0400, BAGUETTE_PB_SWAP=off|row (off by default; a measurement arm that changes the
   search): under BAGUETTE_PB_CLAUSE=loop, a conflict whose single PB analysis learns a row
   that says more than a clause learns the clause loop's 1UIP clause in place of the row (and
   so the clause's jump, LBD and bump set), the analysis still run: what the analysis does
   besides its rows, against BAGUETTE_PB_ANALYSIS=off. The LBD alone is BAGUETTE_PB_LBD_FROM=uip,
   and the bump set is the clause's already under [loop]; the jump is compared, not swapped
   (BAGUETTE_ROW_MARGIN's `jump_*`), because jumping to the clause's level can leave the row
   conflicting there. The proof is the clause path's: the clause's own `rup`. *)
type pb_swap = Swap_off | Swap_row

let pb_swap =
  match Sys.getenv_opt "BAGUETTE_PB_SWAP" with
  | None | Some ("" | "off") -> Swap_off
  | Some "row" -> Swap_row
  | Some v -> search_switch "BAGUETTE_PB_SWAP" v ~use:"off or row"

let swapped_rows = ref 0

let () =
  if pb_swap <> Swap_off && report_learning_enabled then
    at_exit (fun () -> Printf.eprintf "pb-swap: rows=%d\n%!" !swapped_rows)

(* [minimise] and [minclause]: the groups of the 1UIP clause and of the cut before the
   minimisation's rules, for the analysis's minimisation phase
   ([Pb_analysis.analyse_int]'s [minimise_then_finish]) *)
let implies_groups store (l : Learn.t) =
  let set ls =
    let t = Hashtbl.create 16 in
    List.iter
      (fun ((lit : Lit.t), _) ->
        match lit.Lit.v with
        | Lit.Ge (n, _) -> (
            match Store.var_named store n with
            | Some v -> Hashtbl.replace t (Var.to_int v, lit.Lit.positive) ()
            | None -> ())
        | Lit.Eq _ | Lit.Bit _ -> ())
      ls;
    t
  in
  let c = set (Learn.levelled l) and r = set (Learn.raw_levelled l) in
  (Hashtbl.mem c, Hashtbl.mem r)

(* the rows replaced by the clause, learned beside it, and kept alone (they imply it) *)
let implies_clause = ref 0
let implies_both = ref 0
let implies_kept = ref 0

(* set by [pb_analyse_and_record] when [both] learned the row of an incomparable pair: the
   CDCL loop then learns the clause too, by the clause path *)
let implies_both_pending = ref false

let () =
  if
    pb_implies <> Implies_off
    && (report_learning_enabled || Sys.getenv_opt "BAGUETTE_DIAG" = Some "1")
  then
    at_exit (fun () ->
        Printf.eprintf "pb-implies: clause=%d both=%d kept=%d\n%!" !implies_clause
          !implies_both !implies_kept)

let () =
  if pb_beside && report_learning_enabled then
    at_exit (fun () -> Printf.eprintf "pb-beside: clause_rows=%d\n%!" !beside_clause_rows)

let learn_trace =
  match Sys.getenv_opt "BAGUETTE_LEARN_TRACE" with
  | None | Some ("" | "0" | "off") -> false
  | Some ("1" | "on") -> true
  | Some v -> search_switch "BAGUETTE_LEARN_TRACE" v ~use:"on or off"

let lt_lits (ls : Lit.t list) =
  String.concat " " (List.sort_uniq String.compare (List.map Lit.to_string ls))

let lt_row (row : Learned.t) =
  Printf.sprintf "%s >= %d"
    (String.concat " "
       (List.sort_uniq String.compare
          (List.map
             (fun (tm : Learned.term) ->
               Printf.sprintf "%d %s" tm.Learned.coeff (Lit.to_string tm.Learned.lit))
             (Learned.terms row))))
    (Learned.degree row)

(* D-0355: the instances whose PB row the analysis may keep on segments
   (lib/core/pb_analysis.ml, "THE REASON ROWS KEPT ON SEGMENTS"): a row that does not
   depend on the query, of an instance the retention does not evict (not a learned row). *)
let pb_row_static engine id =
  (not (Engine.row_per_query engine id))
  &&
  match Engine.name_of engine id with
  | "learned_pb" | "learned_clause" | "learned_value_clause" -> false
  | _ -> true

(* PB conflict analysis and the learned row's registration. [~sole] is BAGUETTE_PB_ONLY's
   path (D-0328): the row is the conflict's only learned constraint, so its LBD is its own
   (the decision levels of its falsified literals, [t.levels]), it gets its runtime
   instance whatever BAGUETTE_PROPAGATE_LEARNED says (the CDCL loop needs it to
   propagate), and it is HELD until the next conflict's trace is on the page (I-X11: the
   trace line of its propagation at the jump level rests on it, as a learned clause's
   does). Answers the analysis, the row's id and whether its instance is on the engine. *)
let rec pb_analyse_and_record ?trace ?register_clause ?sole_lbd ?uip ~sole engine store
    ctx stats cfg (c : Store.conflict) ~clause_converts ~lbd ~decl :
    (Pb_analysis.t * Writer.cid * bool) option =
  if not (cfg.learn && cfg.pb) then None
  else (
    stats.n_pb_attempts <- stats.n_pb_attempts + 1;
    match
      (* A row with a bits term is instantiated through its atoms' bridges (D-0153). *)
      Pb_analysis.analyse ~stop:(inner_stop cfg) ~bits:(Pb_analysis.bits_of_ctx ctx)
        ~proof:(not (Writer.is_null ctx.Justify.writer))
        ~row_static:(pb_row_static engine)
        ?entry_clause:
          (if cfg.pb_only && cfg.cdcl then Some (pb_entry_clause ?trace store ctx stats)
           else None)
        ?conflict_clause:
          (if cfg.pb_only && cfg.cdcl then
             Some (pb_conflict_clause ?trace store ctx stats c)
           else None)
        ~pb_only:(cfg.pb_only && cfg.cdcl)
        ?minimise:
          (match (pb_implies, uip) with
          | (Implies_minimise | Implies_minclause), Some l when sole ->
              Some (implies_groups store l)
          | _ -> None)
        store c ~row_of:(Engine.row_of engine store) ~name_of:(Engine.name_of engine)
        ~ladder_id:
          (if cfg.pb_ladder then Encoding.consistency_id ctx.Justify.encoding
           else fun _ _ -> None)
        ~break_ladder:cfg.test_hooks.break_ladder_mult ~reduction:cfg.reduction
        ~criterion:cfg.pb_criterion
    with
    | exception Baguette_proof.Deadline.Stop ->
        (* D-0299: a lift polled inside its fold over the row ([Ladder.lift]); the analysis
           has written nothing. *)
        stats.stopped_in_analysis <- true;
        raise Limit_hit
    | Pb_analysis.Fallback f ->
        stats.n_pb_fallback <- stats.n_pb_fallback + 1;
        if List.length stats.pb_fallback_rev < pb_reason_cap then
          stats.pb_fallback_rev <-
            Pb_analysis.fallback_to_string f :: stats.pb_fallback_rev;
        None
    | Pb_analysis.Learned_row t
      when sole
           && (match !Pb_analysis.clause_form with
              | Pb_analysis.Form_uip | Pb_analysis.Form_uiprow | Pb_analysis.Form_stronger
              | Pb_analysis.Form_walk | Pb_analysis.Form_loop ->
                  true
              | Pb_analysis.Form_row | Pb_analysis.Form_rowclause
              | Pb_analysis.Form_walkrow ->
                  false)
           && (not (Pb_analysis.more_than_a_clause t.Pb_analysis.row))
           && (!Pb_analysis.clause_form <> Pb_analysis.Form_stronger
              || uip_clause_wins engine store ctx stats cfg c t.Pb_analysis.row) ->
        (* D-0341 (BAGUETTE_PB_CLAUSE): the 1UIP clause is learned instead, by the
           caller's clause path; nothing of this row is recorded. *)
        incr Pb_analysis.uip_taken;
        None
    | Pb_analysis.Learned_row t
      when sole
           && !Learned.propagate_max_terms > 0
           && List.length (Learned.terms t.Pb_analysis.row) > !Learned.propagate_max_terms
      ->
        (* D-0352: under BAGUETTE_PB_ONLY a row longer than BAGUETTE_PB_PROPAGATE_MAX, which
           would get no instance, is not stated: the conflict learns its 1UIP clause, the
           clause loop's, as for a row that is a clause under [Form_uip]. A long row's
           counting is what makes [P]'s price grow along a run (D-0352 section 2). *)
        stats.lo_pb_capped <- stats.lo_pb_capped + 1;
        None
    | Pb_analysis.Learned_row t
      when (not sole) && pb_beside && cfg.pb_only
           && not (Pb_analysis.more_than_a_clause t.Pb_analysis.row) ->
        (* D-0361, BAGUETTE_PB_BESIDE: the conflict's 1UIP clause is learned already; a row
           that says no more than a clause is not stated beside it. *)
        incr beside_clause_rows;
        None
    | Pb_analysis.Learned_row t
      when sole && pb_swap = Swap_row && uip <> None
           && Pb_analysis.more_than_a_clause t.Pb_analysis.row ->
        (* D-0400, BAGUETTE_PB_SWAP=row: the clause path learns the 1UIP clause instead,
           nothing of this row is recorded. *)
        incr swapped_rows;
        None
    | Pb_analysis.Learned_row t
      when sole
           && (match pb_implies with
              | Implies_clause | Implies_both | Implies_minclause -> true
              | Implies_off | Implies_minimise -> false)
           &&
           match uip with
           | None -> false
           | Some l -> (
               match
                 Pb_analysis.vs_clause store ~row:t.Pb_analysis.row ~clause:(Learn.lits l)
               with
               | Pb_analysis.Vs_clause_stronger -> true
               | Pb_analysis.Vs_incomparable ->
                   if pb_implies = Implies_both then (
                     implies_both_pending := true;
                     false)
                   else true
               | Pb_analysis.Vs_equal | Pb_analysis.Vs_row_stronger
               | Pb_analysis.Vs_unread ->
                   incr implies_kept;
                   false) ->
        (* D-0380, BAGUETTE_PB_IMPLIES: the row does not imply the 1UIP clause; the caller's
           clause path learns the clause instead, nothing of this row is recorded. *)
        incr implies_clause;
        None
    | Pb_analysis.Learned_row t ->
        Debug.check
          "I-S4: a PB derivation cites only lines on the page (model rows, and under \
           BAGUETTE_PB_ONLY reason clauses written at this conflict, before the backjump \
           that retires them)" (fun () ->
            List.for_all
              (fun id -> id >= 0)
              (Pb_analysis.cited_ids t.Pb_analysis.derivation));
        let cid =
          Pb_analysis.introduce
            ~flat:(cfg.pb_only && cfg.cdcl && Pb_analysis.flat_setting)
            ctx t
        in
        stats.n_pb_learned <- stats.n_pb_learned + 1;
        stats.n_pb_steps <- stats.n_pb_steps + t.Pb_analysis.steps;
        let converts = Learned.to_linear_row t.Pb_analysis.row ~decl <> None in
        if converts then stats.n_pb_converts <- stats.n_pb_converts + 1;
        if converts && not clause_converts then
          stats.n_pb_stronger <- stats.n_pb_stronger + 1;
        (* The ladder lift's test (b) (M2-L11). [Learned.is_empty] is exactly "the empty
           contradiction": no terms left, and a degree the criterion already established
           is positive. *)
        if not (Learned.is_empty t.Pb_analysis.row) then
          stats.n_pb_nondegenerate <- stats.n_pb_nondegenerate + 1;
        if t.Pb_analysis.ladder_rungs > 0 then (
          stats.n_pb_lifted <- stats.n_pb_lifted + 1;
          stats.n_pb_rungs <- stats.n_pb_rungs + t.Pb_analysis.ladder_rungs);
        if List.length stats.pb_rows_rev < pb_reason_cap then
          stats.pb_rows_rev <- t :: stats.pb_rows_rev;
        stats.learned_rev <- cid :: stats.learned_rev;
        (* [~lbd] here is the CONFLICT's LBD -- the 1UIP clause's, from the same
           conflict -- and not the PB row's own. The row's literals come out of the
           elimination with no trail entry to read a level off, so there is no honest
           per-row figure to compute; scoring it by the conflict it came from is stated
           rather than dressed up, and a later row that gives [Pb_analysis] levelled
           literals should replace it. Registering it transfers I-X2's obligation to the
           database. *)
        let lbd =
          if not sole then lbd
          else
            match sole_lbd with
            | Some b -> b (* D-0361, BAGUETTE_PB_LBD_FROM=uip *)
            | None -> (
                match Pb_analysis.clause_lbd store t.Pb_analysis.row with
                | Some b -> b
                | None -> List.length t.Pb_analysis.levels)
        in
        ignore
          (Retention.add stats.db ~cid ~row:t.Pb_analysis.row ~lbd
             ~origin:"M2-L6 learned PB row");
        (* The runtime instance (M2-L13). In the same place, and for the same two
           ordering reasons, M2-L12 put its own registration: AFTER [Retention.add],
           because [cite] replaces an entry's freedom to be evicted and the entry has to
           exist first, and BEFORE [reduce], so that a policy cannot evict on this very
           call a constraint the next line is about to give a consumer. *)
        (* BAGUETTE_PB_COUNT_DIAG (D-0353): the row's LBD for the diagnosis *)
        Pb.cdiag_lbd := lbd;
        let registered =
          (cfg.propagate_learned || sole)
          &&
          match register_clause with
          | Some reg
            when sole
                 && (!Pb_analysis.clause_form = Pb_analysis.Form_rowclause
                    || !Pb_analysis.clause_form = Pb_analysis.Form_walkrow)
                 && not (Pb_analysis.more_than_a_clause t.Pb_analysis.row) ->
              (* D-0341, BAGUETTE_PB_CLAUSE=rowclause: the row is a clause, so its
                 instance is the learned clause's (two watched literals over the clause
                 the row is, [Pb_analysis.clause_lits], the same row and proof id); [reg]
                 answers whether an instance (or a learned unit) was made. *)
              let made = reg ~cid ~lits:(Pb_analysis.clause_lits t.Pb_analysis.row) in
              if made then incr Pb_analysis.rows_as_clauses;
              made
          | Some _ | None ->
              (if margin_on && sole && Pb_analysis.more_than_a_clause t.Pb_analysis.row
               then
                 match uip with
                 | Some l -> shadow_next := Some (Learn.lits l)
                 | None -> shadow_next := None);
              let r =
                register_learned_pb engine store ctx stats
                  ~bump:(if cfg.test_hooks.break_pb_degree then 1 else 0)
                  ~cid ~row:t.Pb_analysis.row
              in
              shadow_next := None;
              r
        in
        if registered then stats.last_pb <- Some t.Pb_analysis.row;
        if sole then Retention.hold stats.db ~cid;
        ignore (Retention.reduce stats.db ctx);
        Some (t, cid, registered))

and pb_at_conflict engine store ctx stats cfg (c : Store.conflict) ~clause_converts ~lbd
    ~decl : (int list * int) option =
  Option.map
    (fun (t, _, _) -> (t.Pb_analysis.levels, t.Pb_analysis.asserting_level))
    (pb_analyse_and_record ~sole:false engine store ctx stats cfg c ~clause_converts ~lbd
       ~decl)

(* ------------------------------------- learned constraints that propagate (M2-L12)

   Everything below is D-0052's two steps and the retention obligation they create. See
   [type global] above for step 1's argument and lib/core/prop/clause.ml's header for
   step 2's.

   Why the two steps do NOT share a mechanism, which is the question a reader will have:
   a unit is applied by [Store.set_lo] at every node and a multi-literal clause is a
   registered propagator instance. A unit could have been a width-1 [Clause] instance and
   the code would be shorter. It is not, because a global applied at [dfs] entry is in
   force BEFORE the first propagation round of the node, where an instance would have to
   be woken and queued. D-0052 says step 1 "needs no clause propagator at all"; this is
   that. (A second reason given when this was written, that [Engine.add] copied its
   array at every registration, no longer holds: the arrays now grow by doubling.) *)

(* The unit literal as a bound this search can move, or [None] when it is not one.

   [None] on a [Lit.Eq] literal: the direct encoding has no bound to move (a positive
   [Eq] fixes, which is two bounds from one literal; a negative one punches an interior
   hole, i.e. [Store.remove] (then [Store.remove_with_facts]), which D-0052 told this
   row not to reach for). [None], too, on a name the ENCODING does not declare -- the
   declared bounds have to come from there and not from the store, because a learned
   constraint is built mid-search when the store's bounds are narrow, which is the
   hazard lib/core/learned.ml's section "The declared bounds come from the ENCODING, not
   from the store" spells out. *)
let global_of store ~(decl : string -> (int * int) option) ~cid (l : Lit.t) :
    global option =
  match l.Lit.v with
  | Lit.Eq _ | Lit.Bit _ -> None
  | Lit.Ge (nm, k) -> (
      match (Store.var_named store nm, decl nm) with
      | Some x, Some (lo, hi) ->
          Some
            {
              g_lit = l;
              g_cid = cid;
              g_var = x;
              g_pos = l.Lit.positive;
              g_k = k;
              g_decl_lo = lo;
              g_decl_hi = hi;
              g_fact =
                (if l.Lit.positive then Reason.at_least ~name:nm ~decl:lo k
                 else Reason.at_most ~name:nm ~decl:hi (k - 1));
              g_expl = Explanation.clause [ l ];
            }
      | _, _ -> None)

(* How much a LEARNED constraint actually did at this node (the instrument of M2-L13).

   M2-L12 reported 0 prunings from a learned clause over the whole suite, and that zero
   is the measurement D-0054 reinterprets -- so a row that claims to make learned
   constraints propagate has to be able to produce the same number, on the same
   instrument, and have it move. This is that instrument.

   It reads the TRAIL, not the propagators. Every entry carries the id of the instance
   that pushed it (M2-T7, [Store.entry.prop]), and [Engine.add] only ever appends, so an
   id at or above [first_learned_id] belongs to an instance this search registered. Which
   KIND it is comes from [learned_kinds], one byte per learned id, indexed and never
   iterated: nothing in a solve may iterate a [Hashtbl] -- the determinism gate is
   exactly what a learned database iterated in hash order breaks.

   It is pure measurement: it returns its argument unchanged and no other code reads the
   counters. Passing a [stats] changes no byte of the emitted proof, which is the
   property [solve]'s own comment on [?stats] states. *)
let count_learned_activity stats store ~since (o : Engine.outcome) : Engine.outcome =
  (* The kind is one byte load per entry, where it was two polymorphic [List.mem] over
     every learned instance id (D-0152, D-0140's row S1). [learned_kind] answers
     [kind_none] below [first_learned_id] and for an id no learned instance has, which is
     exactly when neither list held it. *)
  let classify id i =
    let k = learned_kind stats id in
    if Char.equal k kind_pb then (
      stats.n_pb_prunes <- stats.n_pb_prunes + 1;
      mark_pruned stats id ~pb:true;
      if margin_on then classify_margin store id i)
    else if Char.equal k kind_clause then (
      stats.n_clause_prunes <- stats.n_clause_prunes + 1;
      mark_pruned stats id ~pb:false)
  in
  for i = since to Store.trail_length store - 1 do
    classify (Store.trail_entry store i).Store.prop i
  done;
  (match o with
  | Engine.Conflict c ->
      let k = learned_kind stats c.Store.c_prop in
      if Char.equal k kind_pb then
        stats.n_pb_inst_conflicts <- stats.n_pb_inst_conflicts + 1
      else if Char.equal k kind_clause then
        stats.n_clause_inst_conflicts <- stats.n_clause_inst_conflicts + 1
  | Engine.Fixpoint -> ());
  o

(* Apply every learned unit at this node. [Some c] is the first one that refuted it.

   The conflict is BUILT HERE rather than forwarded from the mutator, and that is not
   decoration. [Store.apply]'s [Failed] arm deliberately pairs the justification with
   [Reason.none] (its comment says why: the facts a conflict line needs are strictly more
   than the pruning's), so forwarding it would hand [Analysis] a conflict with no
   antecedents and the 1UIP walk would find nothing to learn. The fuller set is the one
   fact that makes it a contradiction: the OPPOSING bound the store already holds.
   lib/core/prop/linear.ml's [cross_conflict] and bool2int.ml's push arms do exactly this
   and for exactly this reason.

   [Store.conflict] stamps [Store.no_prop] as the reporting instance, because none is
   running -- which is the honest answer, and every consumer handles it: [Analysis] skips
   a [no_prop] antecedent by name (its [add_antecedent]), [Engine.scope] and [row_of]
   answer [None] out of range, and [Pb_analysis] turns that into its ordinary [No_row]
   fallback. *)
let apply_globals store stats : Store.conflict option =
  (* The forward list is kept, not rebuilt per node (D-0152, D-0140's row S6), and a bound
     already in force is skipped before its justification is built. That is exactly the
     case [Domain.set_lo]/[set_hi] answer [Unchanged] (the bound is at or past [g_k]), on
     which [Store.apply] does nothing and the loop goes on, as it does here. *)
  let rec go = function
    | [] -> None
    | g :: rest -> (
        let d = Store.get store g.g_var in
        let in_force =
          if g.g_pos then g.g_k <= Domain.lo d else g.g_k - 1 >= Domain.hi d
        in
        if in_force then go rest
        else
          let j = Reason.because ~concludes:(Some g.g_fact) Reason.none g.g_expl in
          let r =
            if g.g_pos then Store.set_lo store g.g_var g.g_k j
            else Store.set_hi store g.g_var (g.g_k - 1) j
          in
          match r with
          | Store.Unchanged -> go rest
          | Store.Changed ->
              stats.n_global_prunes <- stats.n_global_prunes + 1;
              go rest
          | Store.Conflict _ ->
              stats.n_global_conflicts <- stats.n_global_conflicts + 1;
              let d = Store.get store g.g_var in
              let nm = Store.name store g.g_var in
              let opposing =
                if g.g_pos then Reason.at_most ~name:nm ~decl:g.g_decl_hi (Domain.hi d)
                else Reason.at_least ~name:nm ~decl:g.g_decl_lo (Domain.lo d)
              in
              Some
                (Store.conflict store
                   (Reason.because ~concludes:None [ opposing ] g.g_expl)))
  in
  go stats.globals_fwd

(* File a learned unit, newest last in [globals_fwd] and newest first in [globals_rev].

   [push_global]'s append and [register_learned]'s duplicate test are O(units) per
   learned unit, O(units^2) over a run. Left so on purpose (D-0186): a unit is a learned
   clause of width one, and D-0140's instances learn 6 to 27 of them in a run. *)
let push_global stats g =
  stats.globals_rev <- g :: stats.globals_rev;
  stats.globals_fwd <- stats.globals_fwd @ [ g ]

(* Give the learned clause a runtime consumer, and TELL RETENTION IT HAS ONE.

   The second half is the part that is easy to leave out and is the whole of M2-L12's
   step 3.
   Before M2-L12 nothing propagated a learned constraint, so [Retention]'s policy and the
   propagator set were independent -- D-0051's keep-all verdict was written on exactly
   that independence, and its own "what would reverse this" section names this row as the
   thing that ends it. A trace line from a global or from a registered instance is RUP
   only while the learned constraint is on the page. [Retention.cite] makes retiring a
   cited constraint raise [Retention.Cited] on OUR side, with a message naming the
   checker's wording, instead of the checker discovering it several lines later as
   "Trying to access constraint with ID n that has already been deleted".

   A DUPLICATE unit is not cited, and that is deliberate rather than an omission: the
   bound is already in force from the first derivation, the second constraint has no
   consumer, and leaving it uncited leaves the policy free to evict it. *)
let register_learned engine store ctx stats ~rest_satisfied ~cid ~(lits : Lit.t list) =
  let decl = Learned.decl_of_encoding ctx.Justify.encoding in
  match lits with
  | [] -> ()
  | [ l ] -> (
      if List.exists (fun g -> Lit.equal g.g_lit l) stats.globals_rev then ()
      else
        match global_of store ~decl ~cid l with
        | None -> stats.n_global_declined <- stats.n_global_declined + 1
        | Some g ->
            push_global stats g;
            Retention.cite_lazy stats.db ~cid ~by:(fun () ->
                Printf.sprintf "the learned unit %s, applied at every node (M2-L12)"
                  (Lit.to_string l)))
  | _ :: _ :: _ -> (
      match Clause.of_lits store ~decl lits with
      | None when Clause.Value_clause.needed lits -> (
          (* A value or interval literal (BAGUETTE_HOLE_FACTS, D-0325): the clause is
             propagated by [Clause.Value_clause], counted and retained as a clause. *)
          match Clause.Value_clause.make store ~decl lits with
          | None -> stats.n_clause_declined <- stats.n_clause_declined + 1
          | Some vc ->
              let id = Engine.next_id engine in
              Engine.add engine
                (Retention.gate stats.db store ~cid
                   (Propagator.pack ~id
                      ~advise:(Clause.Value_clause.advise vc)
                      (module Clause.Value_clause : Propagator.S
                        with type t = Clause.Value_clause.t)
                      vc));
              stats.n_clause_instances <- stats.n_clause_instances + 1;
              set_learned_kind stats id kind_clause;
              Retention.cite_lazy stats.db ~cid ~by:(fun () ->
                  Printf.sprintf "learned_value_clause instance #%d over %s (D-0325)" id
                    (String.concat " " (List.map Lit.to_string lits))))
      | None -> stats.n_clause_declined <- stats.n_clause_declined + 1
      | Some p ->
          let id = Engine.next_id engine in
          let lc = Clause.Learned_clause.make ~rest_satisfied p in
          (* Behind [Retention.gate], so a policy that detaches can evict it (D-0139). *)
          Engine.add engine
            (Retention.gate stats.db store ~cid
               (Propagator.pack ~id
                  ~advise:(Clause.Learned_clause.advise lc)
                  (module Clause.Learned_clause : Propagator.S
                    with type t = Clause.Learned_clause.t)
                  lc));
          stats.n_clause_instances <- stats.n_clause_instances + 1;
          set_learned_kind stats id kind_clause;
          (* The citation's text is rendered only if a [Cited] message or
             [Retention.cited_by] reads it, from the same values (D-0152, D-0140's
             row S2). *)
          Retention.cite_lazy stats.db ~cid ~by:(fun () ->
              Printf.sprintf "learned_clause instance #%d over %s (M2-L12)" id
                (String.concat " " (List.map Lit.to_string (Clause.literals p)))))

(* ------------------------------ a decision as a reason's fact (M7-T12 and the CDCL loop)

   [fact_of_decision] turns an active decision literal back into the [Reason.fact] that
   states it. The assignment decision (M7-T12) needs it for its SIBLING, which is where
   that shape lives or dies, and the CDCL loop for an assertion it makes from a clause
   ([assert_directly]). It is the same conversion [global_of] does at the other end and
   for the same reason: [Reason.t] is bound facts, and [Reason.lit_of_fact] is THE one
   place a reason becomes a literal (D-0026: reasons are declarative data, justifications
   are cutting planes), so a decision that is to appear in a trace line's tail has to
   arrive as a fact and not as a literal.

   It always materialises, and that is a property of [branch] rather than luck: a
   decision strictly narrows its variable ([check_decision_landed]), so [x >= k] has
   [k > declared lo] and [x <= k] has [k < declared hi], which is exactly
   [lit_of_fact]'s test. [None] is returned rather than asserted for a literal the
   encoding has no declared bounds for, because an over-stated reason is a weaker line
   and a missing one is an unsound one -- see the caller, which refuses to punch the
   hole at all if any decision failed to convert. *)
let fact_of_decision (decl : string -> (int * int) option) (l : Lit.t) :
    Reason.fact option =
  if not (Lit.is_order l.Lit.v) then None
  else
    let nm = Lit.owner l.Lit.v in
    let k = Lit.value l.Lit.v in
    match decl nm with
    | None -> None
    | Some (lo, hi) ->
        Some
          (if l.Lit.positive then Reason.at_least ~name:nm ~decl:lo k
           else Reason.at_most ~name:nm ~decl:hi (k - 1))

(* The solution node of a branch-and-bound search (M5-T1).

   Called where a satisfaction search would have returned [NSat]. It logs the incumbent,
   yields the strictly-improving constraint, and installs the bound as a global unit --
   after which the node the solver is standing on is itself in conflict, because the
   objective variable is fixed at a value the new bound excludes. That is the whole
   trick, and it is why nothing else in [dfs] changes: the caller re-enters the node and
   [apply_globals] reports the conflict, which the ordinary conflict path then handles
   with the ordinary trace, learning, nogood and backjump.

   [`Proved] is the floor case of [type bnb]'s note (2): the improving constraint is
   already unsatisfiable, so no better solution exists and no search is needed to say so.

   THE CHECK RUNS HERE, on every improving solution, because every one of them is
   printed -- I-S1 is about solutions printed, and an optimisation run prints several. *)
let record_improving ctx store stats (b : bnb) (asn : assignment) : [ `Continue | `Proved ]
    =
  if not (b.b_check asn) then raise (Unsound_solution asn);
  let o = b.b_obj in
  let d = Store.get store o.o_var in
  (* Every variable is fixed at a solution node ([unfixed] returned nothing), so the two
     bounds agree; asserted rather than assumed because the value read here is the one the
     `soli` line and the conclusion are both built from, and a wrong one would be a wrong
     BOUNDS claim rather than a crash. *)
  if Domain.lo d <> Domain.hi d then
    invalid_arg
      (Printf.sprintf
         "Search.record_improving: objective %s is not fixed at a solution node (%d..%d)"
         o.o_name (Domain.lo d) (Domain.hi d));
  let value = Domain.lo d in
  let null = Writer.is_null ctx.Justify.writer in
  (* The solution is printed and logged in one step as far as an interruption is
     concerned (M6-T24, D-0225: an interrupted run ends its proof),
     so the last value printed is the last one the proof records. *)
  let cid =
    Writer.guarded ctx.Justify.writer @@ fun () ->
    b.b_on_solution asn;
    (* Under `--no-proof` (a null writer that writes nothing, audited by M9-no-proof-T4,
       D-0161) the writer's [improving] mints its
       id and reads nothing else, so the full literal family of every variable was built
       for no reader -- 29 % of 2014_openshop_gp10-4's instructions at 10 000 nodes, where
       every improving solution spells out each order ladder. The id is minted by the same
       call either way; nothing in the search reads [lits]. *)
    let lits =
      if null then []
      else
        let bindings = List.map (fun (v, x) -> (Store.name store v, x)) asn in
        Encoding.assignment_lits ctx.Justify.encoding bindings
    in
    (* `soli` and not `sol`: `sol` adds nothing, and the constraint this line yields is
       the entire reason the bound below is derivable. It is also the reason the solution
       is handed over in full -- the checker PROPAGATES a logged solution, which is what
       lets it fill in the encoding auxiliaries (the `_neN` selectors of PROOF-FORMAT
       section 3) that nothing in the solver knows a value for. See [Writer.verdict]'s
       note on why the inline `conclusion SAT : <assignment>` form is unusable for the
       same reason. *)
    (* AT LEVEL 0, for the reason [Learned.introduce] is at level 0 (D-0045's addendum):
       the improving constraint holds everywhere in the tree from the moment it is
       derived, and a `w` at the level the solution happened to be found at would retire
       it out from under every later bound that rests on it. Found by measurement, not by
       foresight -- emitted at the current level, the checker refused the conclusion with
       "The claimed upper bound of 2 mismatches the best recorded upper bound of 4",
       because wiping the constraint took the recorded bound with it. *)
    let cid =
      Justify.with_level ctx 0 (fun () ->
          Writer.improving ctx.Justify.writer ~origin:"M5-T1 improving solution" lits)
    in
    b.b_soli_ids <- cid :: b.b_soli_ids;
    b.b_best <- Some (asn, value);
    (match stats.strat with
    | Some { st_guide = Some g; _ } -> Guide.on_solution g asn
    | _ -> ());
    cid
  in
  let at_limit, lit =
    match o.o_dir with
    | Minimise -> (value <= o.o_decl_lo, Lit.le o.o_name (value - 1))
    | Maximise -> (value >= o.o_decl_hi, Lit.ge o.o_name (value + 1))
  in
  if at_limit then (
    (* Over a BITS objective (the binary encoding for wide domains, D-0130; this case is
       D-0132 section 2.6, M8-bits-encoding-T2) the improving
       constraint at the floor is `Σ 2^i obj_bit_i <= -1` (or `>= 2^n`-ish for a
       maximisation), which is NOT contradictory on its own -- the bound row is what
       refutes it -- and `conclusion BOUNDS` checks the cited constraint syntactically.
       Measured: opt_max_sat at W = 0 was refused at the conclusion ("Expected
       constraint is not syntactically implied by the constraint at the hint") until
       this line was written. So the floor's contradiction is DERIVED, `pol @soli @lb +`
       (a minimisation) or `pol @soli @ub +` (a maximisation), to `0 >= 1`, pinned, and
       that id is what the conclusion cites. Over the ladder the improving constraint
       is contradictory by itself (a count above the rungs), and nothing changes. *)
    let enc = ctx.Justify.encoding in
    let floor_id =
      if Encoding.n_bits_vars enc > 0 && Encoding.is_bits enc o.o_name then
        Justify.with_level ctx 0 (fun () ->
            let w = ctx.Justify.writer in
            let lb, ub = Encoding.bound_lines enc w o.o_name in
            let row = match o.o_dir with Minimise -> lb | Maximise -> ub in
            Writer.pol_concluding w ~origin:"M8-T2 objective floor over bits"
              ~claim:(Baguette_proof.Opb.clause [])
              Writer.Pol.(add (id cid) (id row)))
      else cid
    in
    b.b_floor <- Some floor_id;
    `Proved)
  else
    (* Over a bits objective (D-0130 section 9) the improving
       constraint is over the bits, and the bound literal the search installs is an
       atom that does not follow from it by unit propagation. One bridge, at level 0:
       `pol @soli @B + s` -- B1 of the atom for `~obj_ge_v` (a minimisation's `obj <=
       v - 1`), B2 for `obj_ge_(v+1)` (a maximisation's) -- pinned by `ia` to the unit,
       which is then what the global's trace line is RUP from. The `soli` id stays in
       [b_soli_ids] for the sweep; the bridge's id is the global's support.

       Not under `--no-proof` (D-0161). The bridge is a proof line and
       nothing else: minting the atom builds its `red` pair and links for the null writer
       to drop, and [Justify.state_clause] fills a claim index only rendering reads. The
       global then carries the `soli` id, which no search step reads ([g_cid]). *)
    let cid =
      let enc = ctx.Justify.encoding in
      if (not null) && Encoding.n_bits_vars enc > 0 && Encoding.is_bits enc o.o_name then
        Justify.with_level ctx 0 (fun () ->
            let w = ctx.Justify.writer in
            let b1, b2 = Encoding.ensure_atom enc w o.o_name (Lit.value lit.Lit.v) in
            let b = if lit.Lit.positive then b2 else b1 in
            let id =
              Writer.pol_concluding w ~origin:"M8-T2 objective bridge over bits"
                ~claim:(Baguette_proof.Opb.clause [ lit ])
                Writer.Pol.(saturate (add (id cid) (id b)))
            in
            Justify.state_clause ctx [ lit ] id;
            id)
      else cid
    in
    let decl = Learned.decl_of_encoding ctx.Justify.encoding in
    match global_of store ~decl ~cid lit with
    | Some g ->
        push_global stats g;
        `Continue
    | None ->
        (* [global_of] declines a literal whose variable the STORE does not know or the
           ENCODING does not declare. The objective variable is both, and [at_limit] has
           already excluded the one value for which no order literal exists, so this arm
           is unreachable -- and says so rather than silently dropping the bound, which
           would turn optimisation into enumeration of every solution. *)
        invalid_arg
          (Printf.sprintf
             "Search.record_improving: no order literal for the bound %s on objective %s \
              (declared %d..%d, incumbent %d)"
             (Lit.to_string lit) o.o_name o.o_decl_lo o.o_decl_hi value)

(* -------------------------- the restart and phase hooks (D-0137, M10-search-strategy-T2)

   Three, and with [stats.strat = None] each is one match on [None] and nothing else.

   [undo_level] is every [Store.backtrack] of [branch_split]/[branch_assign]: phase saving
   reads the level about to be popped (lib/core/phase.ml).

   [restart_after_conflict] is asked once per conflict under a decision, after learning
   and before the nogood. It feeds the policy and answers whether to restart now, and to
   which level; a conflict that learned nothing never restarts (D-0137 section 1: every
   restart is preceded by a learned constraint on the page, which is what carries the
   conflict across it). When it answers [Some t] the policy has already counted the
   restart. The activity order (M10-T3) adds its half: a conflict that learned nothing
   bumps its own reason facts' variables (the learned clause's were bumped in
   [learn_at_conflict]), and every conflict decays. Under [reuse_trail] the target is the
   trail-reuse rule's (D-0137 section 1.1): the levels, from the root up, whose decision
   variable still outscores every variable unfixed at the conflict, capped one below the
   conflict's.

   [close_restarted] is a frame's half of the unwinding: its level, closed as the backjump
   arm closes it ([close_level]) but with no nogood to keep, so the D-0018.4 check on the
   nogood's liveness has nothing to check. The lines this writes are the `% level`
   comment and the `del` of every id tagged at [lvl] or above -- no new rule kind. *)
let undo_level stats store =
  (match stats.strat with
  | Some { st_phase = Some ph; _ } -> Phase.save_level ph store
  | Some { st_phase = None; _ } | None -> ());
  Store.backtrack store

(* D-0339: a conflict, before its backjump, offers its conflict-free trail to the target
   and best phases (lib/core/phase.ml); nothing under BAGUETTE_TARGET_PHASE=off. *)
let phase_conflict stats store =
  match stats.strat with
  | Some { st_phase = Some ph; _ } ->
      Phase.on_conflict ph store ~level:(Store.level store)
  | Some { st_phase = None; _ } | None -> ()

(* D-0339 section 3: the CDCL loop's backjump from [d] to [target] undid the decisions of
   the levels [target + 1 .. d - 1]; [decisions] holds one literal per open level above
   [entry], newest first. Nothing unless BAGUETTE_REDESCENT=replay. *)
let phase_jump stats ~entry ~d ~target (decisions : Lit.t list) =
  match stats.strat with
  | Some { st_phase = Some ph; _ } when Phase.redescent ph ->
      let rec go l lvl acc =
        match l with
        | [] -> acc
        | x :: r -> go r (lvl - 1) (if lvl > target && lvl < d then x :: acc else acc)
      in
      Phase.note_jump ph (go decisions (entry + List.length decisions) [])
  | Some _ | None -> ()

let phase_restart stats =
  match stats.strat with
  | Some { st_phase = Some ph; _ } -> Phase.on_restart ph ~conflicts:stats.conflicts
  | Some { st_phase = None; _ } | None -> ()

(* [level_set ls l] is [List.mem l ls] for a list of decision
   levels, answered from a byte per level. Levels are never negative; a list that held
   one would be answered by the scan, so the function is [List.mem] on every list.
   (D-0152, D-0140's row S5.) *)
let level_set (ls : int list) : int -> bool =
  if List.exists (fun l -> l < 0) ls then fun l -> List.exists (Int.equal l) ls
  else
    let top = List.fold_left Stdlib.max (-1) ls in
    let tbl = Bytes.make (top + 1) '\000' in
    List.iter (fun l -> Bytes.set tbl l '\001') ls;
    fun l -> l >= 0 && l <= top && Char.equal (Bytes.get tbl l) '\001'

let reuse_target (a : Activity.t) store (decisions : Lit.t list) =
  let best = Activity.best_score a (unfixed store) in
  let rec keep n = function
    | [] -> n
    | l :: rest -> (
        match Activity.var_of_lit store l with
        | Some v when Activity.score a v > best -> keep (n + 1) rest
        | Some _ | None -> n)
  in
  (* [decisions] is newest first and one literal per level, so the oldest is level 1. *)
  let kept = keep 0 (List.rev decisions) in
  Stdlib.min kept (Store.level store - 1)

let restart_after_conflict stats store (c : Store.conflict) decisions =
  match stats.strat with
  | None -> None
  | Some st -> (
      let lbd = st.st_lbd in
      st.st_lbd <- None;
      (match st.st_activity with
      | Some a ->
          if lbd = None then Activity.bump_facts a store (Reason.facts c.Store.c_reason);
          Activity.decay a
      | None -> ());
      match st.st_guide with
      | Some g when Guide.active g ->
          (* Inside a neighbourhood (D-0303): its conflicts are not the Luby schedule's,
             and its end is a restart to level 0 by the path below, no new line. *)
          if Guide.on_conflict g && lbd <> None then (
            Guide.on_restart g ~luby:false;
            Phase.Descent.restart ();
            phase_restart stats;
            Some 0)
          else None
      | guide ->
          (match guide with Some g -> Guide.on_free_conflict g | None -> ());
          Restart.on_conflict st.st_restart ~lbd;
          if lbd <> None && Restart.due st.st_restart then (
            Restart.on_restart st.st_restart;
            Phase.Descent.restart ();
            phase_restart stats;
            (match guide with Some g -> Guide.on_restart g ~luby:true | None -> ());
            match st.st_activity with
            | Some a when st.st_reuse ->
                Some (Stdlib.max 0 (reuse_target a store decisions))
            | Some _ | None -> Some 0)
          else None)

let close_restarted ctx ~lvl =
  Writer.set_level ctx.Justify.writer (lvl - 1);
  Justify.wipe_level ctx lvl

(* Under the bits encoding (D-0130 section 5.4), a decision's atom is on the page before
   the level that assumes it opens -- minted at level 0, so no [w] takes it.

   Not under `--no-proof` (D-0161), where no line is written for the
   atom to be on the page for. [Encoding.ensure_atom] would still build the `red` pair,
   its links and their origin strings for the null writer to drop, at the first decision
   on every new bound of a bits variable. Nothing in the search reads an atom: PB
   analysis over a bits row asks [Encoding.ensure_atom] itself ([Pb_analysis.bits_of_ctx])
   and gets the memoised pair or a fresh one, so the ids it compares stay distinct. *)
let ensure_decision_atom ctx lit =
  if not (Writer.is_null ctx.Justify.writer) then Justify.ensure_lit ctx lit

(* The conflict's own line, the D-0018 order's second step: [dfs]'s conflict arm and the
   CDCL loop's both call it, after the trace and before the bridges. Moved here
   unchanged from [dfs] so that the two searches state a conflict by one rule. *)
let state_conflict ctx trace (c : Store.conflict) =
  match Trace.conflict_line ctx trace c with
  | Some _ -> ()
  | None -> (
      (* A factless conflict writes its derivation: the same remedy
         [Trace.derive_ahead] applies to a PRUNING, applied to a conflict (M4-T2;
         D-0040: all_different forces an explicit derivation, not the direct
         encoding).

         A conflict states itself one of two ways. With bound facts,
         [Trace.conflict_line] writes `rup ~fact ... >= 1` -- "these bounds are
         jointly impossible" -- and the nogood unit-propagates along it. With
         NO facts it writes nothing, and until M4-T2 nothing else did either: the
         nogood was left to reach the contradiction by unit propagation over the
         model rows alone. For a disequality conflicting with everything fixed
         that works, which is why it shipped; for a COUNTING conflict it does
         not, and 3.0.2 refuses the nogood.

         A factless conflict is exactly the shape [Store.apply]'s [Failed] arm
         produces -- the pigeonhole, realised as a pruning that empties a domain,
         which lib/core/prop/alldiff.ml's [pass] and [regin_pass] both use
         BECAUSE a `rup` over its facts would be a counting argument claimed as
         reverse unit propagation. So the derivation is the statement, and it is
         emitted here: under a decision it does not close to [0 >= 1] (the bounds
         a decision set are not cancelled: D-0037, a decision is an assumption,
         not a model row), and what it derives instead
         is "not all of these bounds hold" -- which is a row, derived rather than
         asserted, that the nogood's [rup] can propagate against.

         Found by the M4-T2 random sweep, on a branch whose Regin conflict left
         the nogood with nothing to propagate along. *)
      match Explanation.force c.Store.c_why with
      (* A [Resolve] states its clause by `pol` + `ia`; over bits the nogood cannot
         reach it by unit propagation (D-0134). *)
      | Explanation.Combine _ | Explanation.Cut _ | Explanation.Resolve { parts = _; _ }
        ->
          ignore (Justify.emit ctx c.Store.c_why : Writer.cid)
      | _ ->
          (* A conflict whose derivation IS a clause already states itself in the
             currency the nogood propagates in -- [int_ne] with every variable
             fixed is the case, and its nogood has always been RUP without help.
             Emitting it here would put a redundant line on the page and, worse,
             would state that clause in the claim index, which changes what a
             LATER [Explanation.Clause] resolves to and so changes proofs that
             have nothing to do with this. Measured: it made one int_lin_ne
             nogood standalone-RUP, which test_matrix.ml's own check is there to
             forbid. What needs stating is a conflict whose derivation is
             ARITHMETIC, and that is what this arm selects. *)
          ())

(* Clause learning at a conflict (M2-L3): take the cut, discharge I-S4, put the learned
   clause on the page, and report the decision levels the conflict actually rests on.

   [None] means "learn nothing here", and every route to it is a route the search already
   handled before this row existed: learning off, an [Analysis] error, a criterion whose
   postcondition did not hold, or a cut that materialises no literal. The caller then
   builds the nogood over the whole decision stack, which is M1's behaviour unchanged. A
   failure to learn is never a failure to solve.

   The ORDER of the three steps here is the invariant, not an implementation detail. The
   trace lines and the conflict line are already on the page (the caller emitted them);
   the learned clause's [rup] is checked against them; and nothing has been wiped yet. The
   [break_i_s4] arm retires the conflict level first, which is the same three steps in the
   wrong order and is exactly what test (b) asserts the checker rejects.

   It answers the learned clause as well as the levels, and takes [~closure]: the CDCL
   loop (D-0219) passes [false] (it backjumps on the clause, see [Learn.at_conflict]) and
   [dfs] [true], which is the walk it always made. With [~closure:false] the M2-L15
   comparison is not made, having nothing to compare. *)
let rec learn_at_conflict ?(closure = true) ?(pb = true) ?precomputed engine store ctx
    trace stats cfg (c : Store.conflict) : (Learn.t * int list) option =
  if not cfg.learn then None
  else
    match
      (* [precomputed] (D-0350): the walk the CDCL loop already made at this conflict, with
         the same policy, [~closure:false] and no line written since that it reads. *)
      match precomputed with
      | Some l ->
          (* D-0361: under BAGUETTE_PB_CLAUSE=loop the walk was made BEFORE the PB analysis,
             which writes only reason clauses (pb_entry_clause) and reads the trail; the
             walk reads the trail's reasons, which neither changes. Checked by walking
             again. *)
          Debug.check
            "D-0361: the 1UIP clause walked before the PB analysis is the clause walked \
             after it" (fun () ->
              match
                Learn.at_conflict ~policy:cfg.policy ~closure store c
                  ~scope_of:(Engine.scope engine)
                  ~decl:(Learned.decl_of_encoding ctx.Justify.encoding)
              with
              | Some l' -> Learn.lits l' = Learn.lits l && Learn.lbd l' = Learn.lbd l
              | None -> false);
          Some l
      | None ->
          Learn.at_conflict ~policy:cfg.policy ~closure store c
            ~scope_of:(Engine.scope engine)
            ~decl:(Learned.decl_of_encoding ctx.Justify.encoding)
    with
    | exception Baguette_proof.Deadline.Stop ->
        (* The walk polls the clock per fact (D-0278) and has written nothing: the
           trace, the conflict line and the bridges before it are whole, so this is a
           point the search can stop at as it does at a node's entry. *)
        stats.stopped_in_analysis <- true;
        raise Limit_hit
    | None -> None
    | Some l -> (
        (* The break: the `w` first, the derivation second. *)
        if cfg.test_hooks.break_i_s4 then Justify.wipe_level ctx (Store.level store);
        (* I-S4 is about lines on the page, and under
           `--no-proof` [Trace] writes none, so [Learn.supports] could only walk the cut
           and the folds to find nothing. [] is what it would have answered (D-0161). *)
        let ss =
          if Writer.is_null ctx.Justify.writer then [] else Learn.supports store trace l
        in
        let broken = Learn.support_check ctx.Justify.writer ss in
        stats.i_s4_supports <- stats.i_s4_supports + List.length ss;
        stats.i_s4_crossings <- stats.i_s4_crossings + List.length (Learn.crossings ss);
        stats.i_s4_broken_rev <- List.rev_append broken stats.i_s4_broken_rev;
        if Debug.enabled then
          Debug.check
            (match broken with
            | m :: _ -> m
            | [] -> "I-S4: the learned clause's supports are live at its derivation")
            (fun () -> broken = []);
        (* D-0397: the learned clause with the lines its `rup` rests on: the supports,
           the conflict line, and the root units they need *)
        let hints =
          if (Rup_hints.sites ()).learned && not (Writer.is_null ctx.Justify.writer) then
            Trace.hints_for ~site:"learned" ctx trace ~clause:(Learn.lits l)
              ~lines:
                (Learn.resolved_lines store trace l
                @ List.filter_map
                    (fun (s : Learn.support) ->
                      match s.Learn.s_hole with
                      | Trace.No_hole -> None
                      | Trace.Hole _ | Trace.Gap _ | Trace.Bridge _ -> Some s.Learn.s_cid)
                    ss)
              ~extra:(Trace.conflict_cands trace ctx.Justify.encoding c)
              ()
          else None
        in
        let cid = Learn.introduce ?hints ctx l in
        (match stats.strat with
        | Some st -> (
            st.st_lbd <- Some (Learn.lbd l);
            match st.st_activity with
            | Some a -> Activity.bump_lits a store (Learn.bump_lits l)
            | None -> ())
        | None -> ());
        stats.n_learned <- stats.n_learned + 1;
        let clause_converts = Learn.converts l in
        if clause_converts then stats.n_converts <- stats.n_converts + 1;
        (let b = Learn.lbd l in
         let b = if b >= lbd_buckets then lbd_buckets - 1 else b in
         stats.lbd_hist.(b) <- stats.lbd_hist.(b) + 1);
        (let w = List.length (Learn.lits l) in
         let w = if w >= lbd_buckets then lbd_buckets - 1 else w in
         stats.width_hist.(w) <- stats.width_hist.(w) + 1);
        stats.learned_rev <- cid :: stats.learned_rev;
        ignore
          (Retention.add stats.db ~cid ~row:(Learn.clause l) ~lbd:(Learn.lbd l)
             ~origin:"M2-L3 1UIP learned clause");
        (* The runtime consumer (M2-L12). AFTER [Retention.add] -- [cite] replaces an
           entry's freedom to be evicted, so the entry has to exist first -- and BEFORE
           [reduce], so that a policy cannot evict on this very call a constraint the next
           line is about to give a consumer. *)
        (* The CDCL loop needs the clause to propagate whatever the
           knob says -- an asserting backjump with no consumer re-takes the decision and
           re-derives the conflict ([Learn]'s header, the loop argument). *)
        if cfg.propagate_learned || cfg.cdcl then
          if cfg.pb_only && !Pb_analysis.clause_form = Pb_analysis.Form_uiprow then
            (* D-0341's measurement arm BAGUETTE_PB_CLAUSE=uiprow: the same clause, its
               instance a PB row. *)
            ignore
              (register_learned_pb engine store ctx stats ~bump:0 ~cid
                 ~row:(Learn.clause l)
                : bool)
          else
            register_learned engine store ctx stats ~rest_satisfied:cfg.rest_satisfied
              ~cid ~lits:(Learn.lits l);
        (* D-0257: the CDCL loop asserts this clause's UIP from the clause itself when no
           consumer did, and that line, written at the next conflict, rests on the clause.
           Held, so neither this [reduce] nor the PB row's below evicts it; [cdcl]
           releases it once the next conflict's trace is on the page. *)
        if cfg.cdcl then Retention.hold stats.db ~cid;
        ignore (Retention.reduce stats.db ctx);
        let pb_levels =
          if not pb then None
          else
            pb_at_conflict engine store ctx stats cfg c ~clause_converts
              ~lbd:(Learn.lbd l)
              ~decl:(Learned.decl_of_encoding ctx.Justify.encoding)
        in
        (* The level-set comparison (M2-L15) happens on EVERY build, including the default
           one that acts on none of it: the whole finding of this row is a pair of
           numbers, and a measurement taken only under the break knob is a measurement of
           the break. *)
        let levels = Learn.levels l in
        (match pb_levels with
        | Some (pb, asserting_level) when closure ->
            pb_level_verdict stats ~closure:levels ~pb ~asserting_level
        | Some _ | None -> ());
        match (cfg.test_hooks.backjump_on_pb, pb_levels) with
        | false, _ | _, None -> Some (l, levels)
        | true, Some (pb, _) ->
            (* THE BREAK. See [config.backjump_on_pb]: the row's levels are not a
               dependency set, so the nogood this filter produces claims the conflict
               rests on fewer decisions than it does. *)
            Some (l, pb))

(* The default search: one node, then its children through [branch]. [decisions] is the
   stack of literals actually forced true so far by branching, most-recent decision
   first -- so [List.map Lit.negate decisions] is, at every point, exactly the nogood
   clause that would state "not all of these hold". *)
and dfs engine store ctx trace stats cfg (order : order) (decisions : Lit.t list) : node =
  (* The learned units (M2-L12 step 1), applied before anything else at this node. See
     [type global] on why this is where a "level-0 bound tightening" actually lands, and
     [apply_globals] on why the conflict it can report is built rather than forwarded.
     Before [Engine.propagate] and not after: a bound in force at the start of the round
     is one every propagator sees, and [Engine.propagate] enqueues every instance on
     entry anyway, so nothing has to be woken for it. *)
  if cfg.stop () then raise Limit_hit;
  let trail_before = Store.trail_length store in
  match
    count_learned_activity stats store ~since:trail_before
      (match apply_globals store stats with
      | Some c -> Engine.Conflict c
      | None when cfg.stop_poll_runs > 0 ->
          Engine.propagate ~stop:cfg.stop ~poll_runs:cfg.stop_poll_runs engine store
      | None -> Engine.propagate engine store)
  with
  | exception Engine.Stopped ->
      (* The engine stopped between two runs (M6-T21); see [Limit_hit] for why this is
         as consistent a point as the line above. *)
      stats.stopped_in_propagation <- true;
      raise Limit_hit
  | Engine.Conflict c -> (
      stats.conflicts <- stats.conflicts + 1;
      if Pb.cdiag then cdiag_conflict stats engine store;
      Phase.Descent.conflict store ~d:(Store.level store);
      phase_conflict stats store;
      (* [c] carries the reporting instance's id ([c.Store.c_prop], since M2-T7) as well
         as its explanation and its bound facts. Clause learning's resolution (M2-L3)
         starts from exactly this constraint. *)
      match decisions with
      | [] ->
          (* No decision to negate: the root is closed like any branch, with an empty
             nogood -- see [close_root_conflict]. [dfs] reaches this arm with
             [decisions = []] only on the very first call, so the trace it writes is the
             root's own, and nothing is learned here: a conflict under no decision is
             already the strongest nogood there is. *)
          NFail ([], close_root_conflict ctx trace store c)
      | _ -> (
          (* D-0018, in the order the record gives: the branch's own propagation trace
             first, then the conflict's reason line, then the nogood. Each of the first
             two is globally valid and decision-free; only the last one mentions the
             decisions, and it is RUP precisely because the other two are there to unit
             propagate along.

             Learning inserts the learned clause between the bridges and the nogood, which
             is the one place it can go: after everything its [rup] rests on and before
             anything that retires them.

             The trace polls the stop between two trail entries (D-0149), and a
             stop that fires there leaves through [Limit_hit] like one at node entry. On
             2020_cable_tree_wiring_R046 the first conflict, 252 levels down, writes
             1.9 GB of trace and took 20 minutes with nothing asking; the lines already
             written are a valid prefix (see [Trace.Stopped]) and this node has written
             nothing else yet. *)
          (try Trace.emit ~stop:(inner_stop cfg) ctx trace store
           with Trace.Stopped | Baguette_proof.Deadline.Stop ->
             (* [Deadline.Stop]: a reason the trace forced polled the clock (D-0278),
                before any line of that entry was written. *)
             stats.stopped_in_trace <- true;
             raise Limit_hit);
          (* And then the bridge for any decision on this path that settled past a hole
             (M1-T55), which is the step the nogood's own [rup] needs and would otherwise
             be left to find for itself. It goes after the trace (D-0021) and before
             the nogood, at the nogood's own level, so the same [w] retires both. The
             conflict line and the bridges are the conflict's own lines, written through
             [Justify]: a stop between their lines (D-0299) is the trace's. *)
          let protected =
            try
              state_conflict ctx trace c;
              bridges ctx trace stats store decisions
            with Baguette_proof.Deadline.Stop ->
              stats.stopped_in_trace <- true;
              raise Limit_hit
          in
          let learned = learn_at_conflict engine store ctx trace stats cfg c in
          stats.lo_pending <-
            Some
              ( (match learned with Some (l, _) -> Learn.lits l | None -> []),
                Store.level store );
          stats.lo_skip_mark <- stats.skipped + stats.assign_backjumps;
          let keep = Option.map snd learned in
          match restart_after_conflict stats store c decisions with
          | Some t ->
              (* A restart to level [t] (D-0137 section 1), 0 unless the trail
                 is reused. The learned constraint is on the page at level 0; the nogood
                 is NOT written. Its consumer is the frame owning the deepest level it
                 names, and the restart re-enters a node instead of returning a nogood to
                 any frame, so nothing would cite it. *)
              stats.restart_targets <- stats.restart_targets + t;
              NRestart t
          | None ->
              let all = levelled_nogood decisions ~top:(Store.level store) in
              let ng =
                match keep with
                | None -> minimise stats cfg.policy all
                | Some ls ->
                    (* Why bridged decisions are kept (M7-T6, D-0070). [ls] is
                       [Learn.levels] -- the decision levels the 1UIP walk says the
                       conflict rests on -- and filtering by it is what makes the nogood
                       the cut's clause rather than the whole stack. It is right about the
                       IMPLICATION GRAPH and wrong about the PROOF whenever a decision
                       push SETTLED past a hole: the graph records the decision as the
                       literal the branch assumed ([x >= b]), everything downstream
                       propagated from the bound the trail landed on ([x >= m]), and the
                       step between them is not an edge, so no ancestor that punched the
                       hole ever enters the walk. [bridges] has just written that step
                       down as a line conditioned on exactly those ancestors, so dropping
                       their levels leaves the nogood no longer entailing its own bridge,
                       and 3.0.2 rejects the nogood -- at the nogood, several inferences
                       away from the settle. Keeping them costs a weaker clause on the
                       SETTLE PATHS ONLY; [protected] is empty on every path with no hole
                       split, which is almost all of them, and the filter is then exactly
                       what it was. *)
                    (* Membership in [ls] is one load from a table of its levels, where
                       it was a polymorphic [List.mem] per nogood literal (depth squared
                       per conflict). Same predicate (D-0152, D-0140's row S5). *)
                    let in_ls = level_set ls in
                    (* "[lit] is the negation of a protected literal" is
                       [Lit.equal (Lit.negate lit) p] for some [p] ([negate] flips the
                       polarity and nothing else), asked of a table of [protected] where
                       it was a scan of it per nogood literal (D-0186). *)
                    let negated_protected =
                      match protected with
                      | [] -> fun _ -> false
                      | ps ->
                          let tbl = Lit_tbl.create 16 in
                          List.iter (fun p -> Lit_tbl.replace tbl p ()) ps;
                          fun lit -> Lit_tbl.mem tbl (Lit.negate lit)
                    in
                    let kept (lit, l) =
                      in_ls l
                      || (not cfg.test_hooks.break_bridge_levels)
                         && negated_protected lit
                    in
                    minimise stats cfg.policy (List.filter kept all)
              in
              let cid = emit_nogood ctx ng in
              NFail (ng, cid)))
  | Engine.Fixpoint -> (
      (* A staged order ([sequence]) answers from the store when one of its phases
         has a live variable, and the O(store) candidate array is built only when it does
         not -- see [staged_of]. Every other order is asked exactly as before. *)
      let early = match staged_of order with Some st -> st store | None -> None in
      (* A restart to THIS node's level re-enters it, with the decision stack it
         was entered with (D-0137 section 1); one aimed lower is passed up. *)
      match early with
      | Some c -> (
          match branch engine store ctx trace stats cfg order decisions c with
          | NRestart t when t >= Store.level store ->
              dfs engine store ctx trace stats cfg order decisions
          | r -> r)
      | None -> (
          let cands = unfixed store in
          if Array.length cands > 0 then
            match
              branch engine store ctx trace stats cfg order decisions (order store cands)
            with
            | NRestart t when t >= Store.level store ->
                dfs engine store ctx trace stats cfg order decisions
            | r -> r
          else
            let asn = extract_assignment store in
            match cfg.bnb with
            | None -> NSat asn
            | Some b -> (
                (* Branch and bound (M5-T1). The solution is logged and the bound
                   installed; then THE SAME NODE IS RE-ENTERED. [apply_globals] runs first
                   at every node, the bound it now carries excludes the value the
                   objective variable is fixed at, and the conflict that produces goes
                   down the ordinary conflict path above -- trace, bridges, learning,
                   nogood, backjump -- with nothing in it aware that the node it is
                   refuting was a solution a moment ago.

                   This is a re-entry, NOT a restart (docs/SPEC.md 3.4 keeps restarts off
                   unless asked for, and this is not one): nothing here reopens a closed
                   level, re-takes a decision or returns to the root: the decision stack
                   is exactly as it was, the node is the one we are standing on, and the
                   tree is still traversed once, left to right. [stats.nodes] is
                   deliberately NOT incremented, because no node was dispatched --
                   M1-T36's identity counts [branch]'s children and this is not one.

                   It terminates: the bound is strictly tighter than the incumbent, so the
                   re-entry conflicts rather than reaching [Fixpoint] again, and no second
                   solution can be found at the same node. *)
                match record_improving ctx store stats b asn with
                | `Proved -> NSat asn
                | `Continue -> dfs engine store ctx trace stats cfg order decisions)))

(* Close out a level whose subtree is finished, leaving [ng] (filed below [lvl], so the
   wipe cannot touch it) as this frame's answer. D-0018 point 4's two lines, in the order
   gcs/solve.cc:296-297 has them: step the writer down, then wipe. *)
and close_level ctx ~lvl ~nogood =
  Writer.set_level ctx.Justify.writer (lvl - 1);
  wipe_after_nogood ctx ~lvl ~nogood

and branch engine store ctx trace stats cfg order decisions (c : choice) : node =
  match c with
  | Split dec -> branch_split engine store ctx trace stats cfg order decisions dec
  | Assign a -> branch_assign engine store ctx trace stats cfg order decisions a

and branch_split engine store ctx trace stats cfg order decisions (dec : decision) : node
    =
  let v = dec.d_var in
  let d = Store.get store v in
  let k = dec.d_split in
  if k < Domain.lo d || k >= Domain.hi d then
    invalid_arg
      (Printf.sprintf
         "Search.branch: the order split %s at %d, outside [%d, %d) -- a decision must \
          strictly narrow both branches"
         (Store.name store v) k (Domain.lo d) (Domain.hi d));
  let name = Store.name store v in
  let lit = Lit.ge name (k + 1) in
  ensure_decision_atom ctx lit;
  (* The two sides, in the order this decision asks for. They are the same two functions
     whichever way round they go: which side is explored first changes the tree, and
     changes nothing about what is emitted for either side. *)
  let first, second =
    if dec.d_high_first then (explore_ge, explore_le) else (explore_le, explore_ge)
  in
  (* The node count (M1-T36). One decision taken, and this decision sits one deeper than
     the ancestors it was handed. *)
  stats.decisions <- stats.decisions + 1;
  Phase.Descent.decision store
    ~level:(Store.level store + 1)
    (if dec.d_high_first then lit else Lit.negate lit);
  (* O(depth) per node, a walk of one list cell per open level, which no profile of the
     lane shows (D-0186). *)
  let depth = List.length decisions + 1 in
  if depth > stats.max_depth then stats.max_depth <- depth;
  Store.new_level store;
  let lvl = Store.level store in
  Writer.set_level ctx.Justify.writer lvl;
  stats.nodes <- stats.nodes + 1;
  let r1 = first store engine ctx trace stats cfg order decisions v k lit in
  undo_level stats store;
  match r1 with
  | NSat asn ->
      Justify.wipe_level ctx lvl;
      NSat asn
  | NRestart t ->
      (* A restart unwound this frame during the first child, so the second is never
         dispatched. *)
      stats.restart_unexplored <- stats.restart_unexplored + 1;
      close_restarted ctx ~lvl;
      NRestart t
  | NFail (ng1, cid1) when not (mentions_level ng1 lvl) ->
      (* THE BACKJUMP (M2-L3). Every literal of [ng1] is false under the decisions ABOVE
         this one, so [ng1] refutes the sibling branch as well -- it differs from this one
         only in the decision at [lvl], which [ng1] does not name. The sibling is not
         explored and [ng1] is this frame's answer unchanged.

         It is already filed below [lvl] ([filed_at]), so the wipe below retires this
         level's trace lines and leaves it standing. That is the half of D-0045's addendum
         (a line is tagged at the writer's current level) clause learning had to get
         right, and getting it wrong is not a wrong answer -- it is "Trying to access
         constraint with ID n that has already been deleted" several lines later. *)
      stats.skipped <- stats.skipped + 1;
      close_level ctx ~lvl ~nogood:cid1;
      NFail (ng1, cid1)
  | NFail (ng1, _cid1) -> (
      observe_resume stats store ~sk:(dfs_skipped stats);
      Store.new_level store;
      let lvl2 = Store.level store in
      if Debug.enabled then
        Debug.check "search: reopened level matches the one just closed" (fun () ->
            lvl2 = lvl);
      Writer.set_level ctx.Justify.writer lvl;
      stats.nodes <- stats.nodes + 1;
      let r2 = second store engine ctx trace stats cfg order decisions v k lit in
      undo_level stats store;
      match r2 with
      | NSat asn ->
          Justify.wipe_level ctx lvl;
          NSat asn
      | NRestart t ->
          (* [ng1] is filed at [lvl] (it names it), so this wipe retires it too: nothing
             after a restart cites the first child's nogood. *)
          close_restarted ctx ~lvl;
          NRestart t
      | NFail (ng2, cid2) when not (mentions_level ng2 lvl) ->
          (* The mirror of the arm above, on the second child: [ng2] alone already
             refutes this level, so there is nothing to resolve it against. *)
          close_level ctx ~lvl ~nogood:cid2;
          NFail (ng2, cid2)
      | NFail (ng2, cid2) ->
          if Debug.enabled then
            Debug.check
              "search: each child's nogood names its own decision level before they \
               resolve" (fun () -> mentions_level ng1 lvl && mentions_level ng2 lvl);
          ignore cid2;
          let combined = combine_nogoods stats cfg.policy ng1 ng2 ~lvl in
          Writer.set_level ctx.Justify.writer (lvl - 1);
          let cid = emit_nogood ctx combined in
          wipe_after_nogood ctx ~lvl ~nogood:cid;
          NFail (combined, cid))

(* ------------------------------------------- THE ASSIGNMENT DECISION (M7-T12, D-0077)

   docs/DECISIONS.md D-0077 is the record (the disjunctive sibling is discharged by
   DERIVATION, not by resolution); this is the code it describes. Read the
   record before changing anything here -- the sibling's soundness is an argument about
   which constraint is live when, and it is not visible from the control flow alone.

   THE PROBLEM. [x = m] for an interior [m] is TWO order literals, and its sibling
   [x <> m] is the DISJUNCTION [x <= m-1 \/ x >= m+1] (D-0019). A nogood is a clause of
   negated assumptions, so a disjunctive assumption cannot appear in one: its negation
   is a conjunction. [combine_nogoods] resolving two children on exactly one literal is
   therefore not merely inconvenient here, it has nothing to resolve.

   THE ANSWER, AND IT IS NOT A NEW RESOLUTION RULE. The sibling is not a sibling.

     - The [x = m] branch is TWO ordinary decisions on two stacked levels -- [x >= m] at
       [lvl_a], [x <= m] at [lvl_b]. Every invariant holds unchanged: each push is the
       first trail entry of its own level ([check_decision_landed]), each opens exactly
       one level, [bridges] pairs the decision entries with the decision literals one to
       one, and [levelled_nogood] still reads one literal per level. NOTHING in the
       nogood machinery had to change, which is the whole reason for stacking rather
       than pushing both bounds at one level.

     - When that branch fails, its nogood [ng] is WEAKENED into

           C1  =  (ng, minus its literals at lvl_a and lvl_b)  \/  x <= m-1  \/  x >= m+1

       and emitted at the node's own level [p]. [ng]'s literal at [lvl_a] is exactly
       [x <= m-1] and its literal at [lvl_b] is exactly [x >= m+1] -- the negations of
       the two decisions -- so C1 is [ng] with those two RE-LEVELLED onto [p], plus
       whichever of them [ng] did not name. **C1 is therefore a SUPERSET of [ng] as a
       set of literals, and a superset of a RUP clause is RUP**: negating it asserts
       everything negating [ng] asserts, so the same unit propagation reaches the same
       contradiction. That is the only proof obligation the weakening has, and it is
       discharged by the shape rather than by anything about this search.

     - C1 is globally valid, and under the decisions in force at this node it says
       exactly [x <> m]. So the [x <> m] "branch" is not a branch under an assumption at
       all: it is THE SAME NODE with one more DERIVED fact. The hole is punched at level
       [p], with C1 as its justification and the active decisions as its reason, and
       [dfs] is RE-ENTERED on the unchanged decision stack. Branch and bound's re-entry
       is the same move and the same argument: no level is reopened, no
       decision is re-taken, the tree is still traversed once.

   WHAT THE RESOLVENT IS. There is none, and that is the answer rather than a gap. The
   node's nogood is whatever the re-entry returns, UNRESOLVED and unmodified. It is
   valid under the outer decisions because that is what a nogood is; it names no literal
   of [lvl_a] or [lvl_b] because those levels were closed before the re-entry began and
   its decision stack is the outer one; and so the backjump test [mentions_level] the
   frame above applies to it is evaluated over exactly the assumption set it is valid
   under. The disjunctive sibling is discharged by DERIVATION, not by RESOLUTION, and
   that is why no change to [combine_nogoods] was needed.

   WHAT THE RE-ENTRY'S PROOF RESTS ON. C1 must be LIVE for as long as the re-entry runs:
   the hole's own trace line is C1 weakened by the decisions' facts, every later line
   that reads the hole cites the hole's reason (D-0075: a line that reads a hole states
   it), and the re-entry's nogood is
   RUP along that chain. C1 is filed at [p], so the frame that owns [p] wipes it on the
   way out -- after the re-entry has returned. At [p = 0] nothing wipes, so this function
   records the id and [retire_assign_clauses] deletes it at the end of the search. Those
   two sentences are the whole of C1's lifetime.

   WHY THE HOLE'S REASON IS EVERY ACTIVE DECISION. The line [Trace] writes for the hole
   entry is [claim \/ negated facts] -- here [x <= m-1 \/ x >= m+1 \/ ~d1 \/ ... ] --
   which is C1 weakened by any decision C1 had already minimised away. A weaker line is
   RUP against C1 and never unsound (D-0075's own trade). Stating NO facts would be the
   D-0075 defect exactly: a bare [x <> m] is false at any node where the assumption that
   refuted [x = m] does not hold. This is also the one place in this module where a
   trace line mentions a decision, and I-X10 (every trace line is RUP against the .opb
   plus the lines before it, decision-free) gains its first stated exception -- see
   D-0077. *)
and branch_assign engine store ctx trace stats cfg order decisions (a : assign) : node =
  let v = a.a_var in
  let m = a.a_value in
  let d = Store.get store v in
  if not (Domain.mem d m && Domain.lo d < m && m < Domain.hi d) then
    invalid_arg
      (Printf.sprintf
         "Search.branch_assign: %s = %d is not a strictly interior member of %s -- a \
          boundary assignment is an ordinary split and must be issued as one"
         (Store.name store v) m (Domain.to_string d));
  let name = Store.name store v in
  (* The assumption's two literals, and its negation's two. [Lit.le x (m-1)] is
     [~(x >= m)] and [Lit.ge x (m+1)] is [~(x <= m)] by construction of [Lit]. *)
  let dec_ge = Lit.ge name m and dec_le = Lit.le name m in
  (* Under the bits encoding, both atoms before the two levels open (see
     [ensure_decision_atom]). *)
  ensure_decision_atom ctx dec_ge;
  ensure_decision_atom ctx dec_le;
  let p = Store.level store in
  stats.decisions <- stats.decisions + 2;
  stats.assigns <- stats.assigns + 1;
  Phase.Descent.decision store ~level:(p + 1) dec_ge;
  let depth = List.length decisions + 2 in
  if depth > stats.max_depth then stats.max_depth <- depth;
  let push what outcome lvl =
    (match (outcome : Store.outcome) with
    | Store.Changed -> ()
    | Store.Unchanged | Store.Conflict _ ->
        invalid_arg
          (Printf.sprintf "Search.branch_assign: the %s push of %s = %d did not narrow"
             what (Store.name store v) m));
    check_decision_landed store lvl outcome
  in
  Store.new_level store;
  let lvl_a = Store.level store in
  Writer.set_level ctx.Justify.writer lvl_a;
  push "lower"
    (Store.set_lo store v m
       (Reason.because ~concludes:None Reason.none (Explanation.decision dec_ge)))
    lvl_a;
  Store.new_level store;
  let lvl_b = Store.level store in
  Writer.set_level ctx.Justify.writer lvl_b;
  (* One child dispatched, for two decisions taken. [stats_expected_nodes] carries the
     correction; see [stats.assigns]. *)
  stats.nodes <- stats.nodes + 1;
  push "upper"
    (Store.set_hi store v m
       (Reason.because ~concludes:None Reason.none (Explanation.decision dec_le)))
    lvl_b;
  let r = dfs engine store ctx trace stats cfg order (dec_le :: dec_ge :: decisions) in
  undo_level stats store;
  undo_level stats store;
  match r with
  | NSat asn ->
      Justify.wipe_level ctx lvl_a;
      NSat asn
  | NRestart t ->
      (* A restart: both assignment levels go, [lvl_b] with [lvl_a] (the wipe is >=). The
         assignment dispatched its one child, so the M1-T36 identity needs no correction
         here: [3 * assigns] already stands for the nodes it never dispatches. *)
      close_restarted ctx ~lvl:lvl_a;
      NRestart t
  | NFail (ng, cid) when not (mentions_level ng lvl_a || mentions_level ng lvl_b) ->
      (* THE BACKJUMP THROUGH THE ASSIGNMENT. [ng] names neither assignment level, so it
         refutes this node whatever the variable takes: no clause is written about the
         assignment, no value is removed and the node does NOT re-enter.

         [stats.skipped] is deliberately NOT bumped, and that is the identity rather than
         an omission. [skipped] counts a SIBLING a backjump did not dispatch, and an
         assignment has no sibling to dispatch -- it dispatches one child on both arms,
         and the three nodes the equation expects and never sees are already subtracted
         by [3 * assigns]. Counting a skip here as well would subtract them twice.
         [assign_backjumps] is the counter for this arm, because it is worth measuring
         and is not the same quantity. *)
      stats.assign_backjumps <- stats.assign_backjumps + 1;
      close_level ctx ~lvl:lvl_a ~nogood:cid;
      NFail (ng, cid)
  | NFail (ng, _cid) ->
      observe_resume stats store ~sk:(dfs_skipped stats);
      let neg_ge = Lit.negate dec_ge and neg_le = Lit.negate dec_le in
      (* THE WEAKENING'S ONE PRECONDITION, ASSERTED RATHER THAN ARGUED.
         C1 is sound because it is a SUPERSET of [ng], and it is a superset only if the
         literals dropped here are exactly the two the assignment put at [lvl_a] and
         [lvl_b]. That holds because a nogood is, everywhere in this module, a set of
         NEGATED DECISIONS tagged with the level each decision was taken at --
         [levelled_nogood] builds it that way, and [minimise], the [kept] filter and
         [combine_nogoods] only ever REMOVE from it. If some future nogood carried a
         non-decision literal at a decision's level, dropping it would STRENGTHEN C1
         instead of weakening it, the hole would be punched on a clause the node does not
         entail, and on an UNSAT instance nothing would say so (D-0066). Hence a check
         and not a comment. *)
      Debug.check
        "M7-T12: the child nogood's literals at the assignment's own levels are exactly \
         the two negated assignment decisions" (fun () ->
          List.for_all
            (fun (l, lv) ->
              if lv = lvl_a then Lit.equal l neg_ge
              else if lv = lvl_b then Lit.equal l neg_le
              else lv <= p)
            ng);
      let c1 =
        let base = List.filter (fun (_, l) -> l <> lvl_a && l <> lvl_b) ng in
        (* Deduplicated keeping the DEEPEST level, so [filed_at] is [p] whatever the
           child handed over. Neither half can actually collide with [base] -- an
           ancestor decision [x >= m] would have made [m] the domain's lower bound and
           an ancestor [x <= m] its upper, and the interiority check above rules both
           out -- but a clause whose filing level depended on that argument would be a
           clause one refactor away from outliving its own wipe. *)
        let add acc (lit, lv) =
          match List.partition (fun (o, _) -> Lit.equal o lit) acc with
          | [], _ -> acc @ [ (lit, lv) ]
          | (_, lv') :: _, rest -> rest @ [ (lit, Stdlib.max lv lv') ]
        in
        let halves =
          if cfg.test_hooks.break_assign_clause then [ (neg_ge, p) ]
          else [ (neg_ge, p); (neg_le, p) ]
        in
        let joined = List.fold_left add [] (base @ halves) in
        List.stable_sort (fun (_, i) (_, j) -> Stdlib.compare j i) joined
      in
      Debug.check "M7-T12: the assignment clause is filed at the node's own level"
        (fun () -> filed_at c1 = p);
      Writer.set_level ctx.Justify.writer p;
      let cid1 = emit_nogood ctx c1 in
      if p = 0 then stats.assign_clauses_rev <- cid1 :: stats.assign_clauses_rev;
      wipe_after_nogood ctx ~lvl:lvl_a ~nogood:cid1;
      (* The hole, as an ordinary logged pruning of the node it is punched at. *)
      let decl = Learned.decl_of_encoding ctx.Justify.encoding in
      let facts =
        if cfg.test_hooks.break_assign_facts then Reason.none
        else List.filter_map (fact_of_decision decl) decisions
      in
      if
        (not cfg.test_hooks.break_assign_facts)
        && List.length facts <> List.length decisions
      then
        failwith
          "Search.branch_assign: an active decision literal does not convert to a reason \
           fact, so the hole's trace line would understate what it rests on (D-0075). \
           Refusing to punch it.";
      (match
         Store.remove store v m
           (Reason.because ~concludes:None facts (Explanation.clause (List.map fst c1)))
       with
      | Store.Changed -> ()
      | Store.Unchanged | Store.Conflict _ ->
          invalid_arg "Search.branch_assign: removing the assigned value did not narrow");
      Debug.check
        "M7-T12/I-X2: the assignment clause is live while its sibling is explored"
        (fun () ->
          let w = ctx.Justify.writer in
          (not (Writer.auditing w)) || Writer.is_live w cid1);
      (* THE RE-ENTRY. Same node, same decisions, same level -- one value fewer. *)
      dfs engine store ctx trace stats cfg order decisions

(* The decision push itself. It is the first entry of the level just opened, which is
   what [Trace] relies on to tell a decision (no line -- nothing implies it) from a
   pruning (a line). [Store] asserts the same thing from its side via
   [is_level_start]; this check is the search's half, because the only way the two can
   disagree is a push here that did not actually change the domain. *)
and check_decision_landed store lvl outcome =
  if Debug.enabled then
    Debug.check "D-0018: a decision is the first trail entry of its own level" (fun () ->
        (match (outcome : Store.outcome) with
        | Store.Changed -> true
        | Store.Unchanged | Store.Conflict _ -> false)
        && Store.level store = lvl
        && Store.is_level_start store (Store.trail_length store - 1))

(* The low side, [x <= k] -- the decision literal is [~lit]. With [k = lo] (docs/SPEC.md
   3.4's indomain_min) this fixes [x = lo], which is what it has always done.

   The push is justified by [Explanation.decision ~lit], with [Reason.none] as its facts
   and [~concludes:None], each stated out loud rather than got by default, because the
   bound is ASSUMED, not derived. A decision is an assumption, not an instance of the
   model constraint (D-0037). History: it used to be [Explanation.trivial], which let a
   propagator citing this entry render it as the ambient model row (see explanation.ml's
   header); M1-T31 and M1-T50 removed that. The [Reason.none] beside it is M2-T8's
   (reasons as declarative data, D-0026) and the [~concludes] M2-L0's (a reason's
   conclusion as a fact, D-0043). *)
and explore_le store engine ctx trace stats cfg order decisions v k lit =
  let lvl = Store.level store in
  let outcome =
    Store.set_hi store v k
      (Reason.because ~concludes:None Reason.none (Explanation.decision (Lit.negate lit)))
  in
  match outcome with
  | Store.Conflict _ ->
      (* [k >= lo] and [lo] is in [v]'s domain (I-D2), so [set_hi _ k] cannot empty it;
         kept only so this function is total against [Store.outcome] without assuming
         it. Nothing is learned here: the push never landed, so there is no trail entry
         to walk back from and [Analysis] would have nothing to resolve. *)
      Trace.emit ctx trace store;
      (* The ancestors only -- this push did not land, so it has no trail entry
         and nothing to bridge, and [bridges] drops it for exactly that reason. *)
      ignore (bridges ctx trace stats store decisions : Lit.t list);
      let ng =
        minimise stats cfg.policy (levelled_nogood (Lit.negate lit :: decisions) ~top:lvl)
      in
      let cid = emit_nogood ctx ng in
      NFail (ng, cid)
  | Store.Changed | Store.Unchanged ->
      check_decision_landed store lvl outcome;
      dfs engine store ctx trace stats cfg order (Lit.negate lit :: decisions)

(* The high side, [x >= k + 1] -- the decision literal is [lit]. Symmetrically,
   [k + 1 <= hi] and [hi] is in the domain, so this push cannot empty it either. *)
and explore_ge store engine ctx trace stats cfg order decisions v k lit =
  let lvl = Store.level store in
  let outcome =
    Store.set_lo store v (k + 1)
      (Reason.because ~concludes:None Reason.none (Explanation.decision lit))
  in
  match outcome with
  | Store.Conflict _ ->
      Trace.emit ctx trace store;
      (* As in [explore_le] -- the ancestors only. *)
      ignore (bridges ctx trace stats store decisions : Lit.t list);
      let ng = minimise stats cfg.policy (levelled_nogood (lit :: decisions) ~top:lvl) in
      let cid = emit_nogood ctx ng in
      NFail (ng, cid)
  | Store.Changed | Store.Unchanged ->
      check_decision_landed store lvl outcome;
      dfs engine store ctx trace stats cfg order (lit :: decisions)

(* ------------------------------------------------ THE CDCL LOOP (D-0219, opt-in)

   Opt-in ([config.cdcl]: --cdcl or BAGUETTE_CDCL=1); the default search is [dfs] above,
   untouched. docs/DECISIONS.md D-0219 is the record (M19-config-T10, learning that drives
   the search: the CDCL loop of lazy clause generation).

   WHAT [dfs] DOES AT A CONFLICT, AND WHY IT RARELY JUMPS. It learns the 1UIP clause and
   lets it propagate, but the search itself is a binary tree walked once: the conflict's
   NOGOOD is the decisions filtered by the decision closure, the frame owning the deepest
   level it names explores its sibling, and the sibling is the negated DECISION, pushed
   as an assumption at the same level. When the 1UIP is the last decision, which is the
   common case, the sibling decision satisfies the learned clause and the clause never
   propagates; when the closure names the last level, which is almost always, nothing is
   skipped (D-0207 section 2, a profile of where the time per node goes: no skip on four
   families of five).

   WHAT THIS LOOP DOES INSTEAD, the loop of MiniSat's [search] and of Chuffed:

     propagate;
     conflict at the entry level   -> the empty clause, UNSAT ([close_root_conflict]);
     conflict above it             -> trace, conflict line, bridges, the 1UIP clause on
                                      the page at level 0 (as [dfs] writes it), then
                                      BACKJUMP to the clause's asserting level (its
                                      second-highest level) and go round: the clause is
                                      unit there and its instance, newborn and therefore
                                      seeded by the next [propagate], asserts the UIP's
                                      negation;
     fixpoint, something unfixed   -> the order's choice, ONE side, as a decision on a
                                      new level ([Split]'s first side, or [Assign]'s two
                                      levels); the other side is never pushed as a
                                      decision, it is what a learned clause asserts;
     fixpoint, all fixed           -> a solution; under branch and bound the bound
                                      is installed and the loop goes round, as [dfs]
                                      re-enters.

   THE PROOF. Per conflict: the trace lines not yet written, the conflict's line, the
   bridges and the learned clause, in [dfs]'s order, and no nogood: the learned clauses
   are what refute the tree, and the last conflict, at the entry level, closes with the
   `rup >= 1` the root conflict has always written. A backjump is one writer step and one
   wipe of every level above the target ([Justify.wipe_level] retires the levels >= its
   argument). The learned clause is filed at level 0, so no wipe takes it; the lines of
   the levels at or below the target stay, and [Trace.resync] finds them still written.
   Nothing here is a new proof rule or a new [Explanation] constructor.

   THE LEARNED CLAUSE IS HELD UNTIL ITS ASSERTION'S LINE IS WRITTEN (I-X11, D-0257). The
   learning path calls [Retention.hold] on it before its [reduce], and [conflict] calls
   [Retention.release_held] once the next conflict's trace is on the page. Without the
   hold, the reduction its own [add] triggers could evict it: its instance has not
   propagated yet, so no trail entry locks it. The instance then left the engine, nothing
   asserted the UIP at the fixpoint, [assert_directly] pushed it from the clause, and that
   entry's trace line, RUP only against the deleted clause, was refused (costas14, D-0256
   section 5). Held, the instance stays and asserts the literal itself, as it does when
   no eviction falls on it; [assert_directly] remains for a clause [Clause.of_lits]
   declined, which has no instance, and BAGUETTE_DEBUG checks there that the clause is
   still held.

   When the 1UIP walk gives nothing ([Learn.at_conflict] answers [None], or learning is
   off, or the conflict is factless at its level, as a pigeonhole emptying a domain is),
   the clause is the branch nogood over every decision, minimised -- the line [dfs] writes
   there, RUP for the same reason. It is NOT made a learned clause: on a 450-level
   rotating-workforce search that put 16 000 clauses of 450 literals on the engine in a
   minute and exhausted the 8 GB heap (D-0219 section 6). It is filed at its asserting
   level, the second-deepest decision's, and the negation of the last decision is pushed
   there from it, its other literals' negations as the facts: chronological backtracking
   in this loop's terms, with the line living exactly as long as the assertion on it.

   COMPLETENESS is MiniSat's argument: each learned clause is false under the trail at the
   conflict and asserting at its target, so the assignment sequence grows strictly in the
   lexicographic order and no state repeats; learned clauses are kept by [Retention], a
   clause with a consumer is cited, so none that a trail entry rests on is evicted, and the
   clause just learned is held until its assertion is on the page (above).
   A clause that is NOT asserting (its two deepest literals share a level, possible only
   when the conflict is below the current level, e.g. the branch-and-bound bound) sends
   the search to that level, where its instance reports the conflict again and the walk
   produces an asserting clause. [expect] checks the assertion at the next fixpoint and,
   if no consumer made it, pushes it here from the clause itself, so a declined
   registration costs a weaker propagation, never a loop.

   CHRONOLOGICAL BACKTRACKING FOR LONG JUMPS, [config.chrono] (D-0224, M19-config-T11,
   after Nadel and Ryvchin, SAT 2018). With [Some t], a conflict whose asserting backjump
   (to level [b]) would skip more than [t] levels goes back to [top - 1] instead ([top]
   the clause's highest level), where the clause is unit too, and its literal is asserted
   THERE, recorded at that level. Why it pays: a fixed order re-takes every decision a
   long jump undid (D-0219 section 6).

   Why it is sound: the trail stays ordered by level (I-T2) and every level read
   afterwards is the recorded one, which is sound because nothing that makes a learned
   clause implied reads a level; a recorded level above the true one only makes later
   jumps shorter. What it could miss is a later backtrack to a level [t'] in
   [b, top - 1) that pops the literal while its clause stays unit. The engine does not
   miss it: the clause's instance was born after every fixpoint of those levels, so
   [Engine.propagate]'s rule (b) seeds it again after any such backtrack and it asserts
   the literal at [t'] (otherwise BAGUETTE_DEBUG's I-P2 check, "a fixpoint is a
   fixpoint", would see it). The fallback assertion has no instance, so [repush] does the
   same for it from its nogood, which is filed at [b] and so still live. A clause that
   does not assert, a restart target below, or a jump of at most [t] levels: as above,
   unchanged. *)

(* Undo every level above [b] and retire their lines. *)
let backjump ctx stats store b =
  if Store.level store > b then (
    while Store.level store > b do
      undo_level stats store
    done;
    Writer.set_level ctx.Justify.writer b;
    Justify.wipe_level ctx (b + 1))

(* The level a learned clause asserts at, and whether it is asserting there: the
   second-highest level of its literals (the entry level for a unit), asserting iff the
   highest level is held by one literal only. A clause whose two highest levels tie
   sends the search to that level and is not asserting. Never below [entry]. *)
let asserting_level ~entry (levelled : (Lit.t * int) list) =
  let top, second =
    List.fold_left
      (fun (a, b) (_, l) -> if l > a then (l, a) else if l > b then (a, l) else (a, b))
      (-1, -1) levelled
  in
  if top < 0 then (entry, false)
  else if second = top then (Stdlib.max entry top, false)
  else (Stdlib.max entry second, top > entry)

(* The level a learned PB row asserts at (D-0328, M19-config-T23), RoundingSat's backjump
   target (Elffers and Nordstrom, IJCAI 2018): the lowest level [lvl] in [entry, top) at
   which, under the trail cut at [lvl], the row conflicts (negative slack) or propagates
   (a literal still unassigned at [lvl] has a coefficient above the slack). The slack
   counts every literal not FALSIFIED by [lvl], true or unassigned. That is what
   [Pb_analysis.asserting_level] leaves out under its default setting (a literal nothing
   falsifies is read at level 0 there, D-0315 section 7), so the level is computed here,
   from the live store at the conflict, and the analysis's number is not read. [None]
   when a literal is not an order literal (its status is not read off the bounds), when
   an integer would overflow, or when the row asserts at no level below [top].

   Why the loop may jump there: a backjump claims nothing is explored. The row is implied
   (it is on the page at level 0) and its instance, newborn, is seeded by the next
   [Engine.propagate] (rule (b), D-0224), which makes the deduction at [lvl] with its own
   trace line. Progress is MiniSat's argument again: the literal propagated is unassigned
   at [lvl], so the assignment at [lvl] grows; a conflict there is analysed at [lvl] as
   a non-asserting clause's is. One pass over the terms and one over the levels, as
   [Pb_analysis.asserting_level] does it. *)
let pb_row_jump store ~entry ~top (row : Learned.t) : int option =
  let terms = Learned.terms row in
  let order_only =
    List.for_all
      (fun (tm : Learned.term) ->
        match tm.Learned.lit.Lit.v with Lit.Ge _ -> true | Lit.Eq _ | Lit.Bit _ -> false)
      terms
  in
  if top <= entry || not order_only then None
  else
    let level_at at =
      if at = Store.no_support then max_int else Store.level_of_index store at
    in
    (* Levels are bucketed on [entry, top]: [fals.(k)] sums the coefficients falsified at
       level [entry + k], and [umax.(k)] is the largest coefficient of a literal assigned
       (true or false) at level [entry + k]; a level at or above [top], or none, is
       bucket [top]. A literal falsified at or below [entry] is never in the slack. *)
    let n = top - entry + 1 in
    let fals = Array.make n 0 and umax = Array.make n 0 in
    let bucket l = if l >= top then n - 1 else l - entry in
    (* D-0341: read through the ladder (BAGUETTE_PB_STOP, [ladder] by default), the
       amount a level can force on one (variable, polarity) group is the sum of its rungs
       unassigned there, as lib/core/prop/pb.ml propagates; [groups] gathers each group's
       (bucket, coefficient) pairs, and [umax.(k)] becomes the largest group sum of the
       rungs assigned at bucket k or later. The literal reading is a group per term. *)
    let ladder = !Pb_analysis.ladder_stop_setting in
    let groups = Hashtbl.create 16 in
    (* each group's running sum, latest bucket first: at bucket [k] it is the mass of the
       group's rungs assigned at [k] or later; [false] on an overflow *)
    let group_sums () =
      match
        Hashtbl.iter
          (fun _ kcs ->
            ignore
              (List.fold_left
                 (fun acc (k, c) ->
                   let acc = Checked.add acc c in
                   if acc > umax.(k) then umax.(k) <- acc;
                   acc)
                 0
                 (List.sort (fun (a, _) (b, _) -> Int.compare b a) kcs)
                : int))
          groups
      with
      | exception Checked.Overflow _ -> false
      | () -> true
    in
    match
      List.fold_left
        (fun sum (tm : Learned.term) ->
          let l = tm.Learned.lit and c = tm.Learned.coeff in
          let f = level_at (Pb_analysis.falsified_at store l) in
          let t = level_at (Pb_analysis.falsified_at store (Lit.negate l)) in
          let u = Stdlib.min f t in
          (if u > entry then
             let k = bucket u in
             if ladder then
               let key = (Lit.owner l.Lit.v, l.Lit.positive) in
               Hashtbl.replace groups key
                 ((k, c) :: Option.value (Hashtbl.find_opt groups key) ~default:[])
             else if c > umax.(k) then umax.(k) <- c);
          if f <= entry then sum
          else (
            fals.(bucket f) <- fals.(bucket f) + c;
            Checked.add sum c))
        0 terms
    with
    | exception Checked.Overflow _ -> None
    | _ when not (group_sums ()) -> None
    | s0 ->
        (* umax.(k) becomes the largest coefficient of a literal assigned at bucket k or
           later, i.e. unassigned at every level below it *)
        for k = n - 2 downto 0 do
          if umax.(k + 1) > umax.(k) then umax.(k) <- umax.(k + 1)
        done;
        let degree = Learned.degree row in
        let rec scan k sum =
          if k >= n - 1 then None
          else
            let s = sum - degree in
            (* unassigned at level [entry + k]: assigned at bucket k + 1 or later *)
            if s < 0 || umax.(k + 1) > s then Some (entry + k)
            else scan (k + 1) (sum - fals.(k + 1))
        in
        scan 0 s0

(* The clause's literal at its highest level: the one the backjump leaves unassigned. *)
let top_literal (levelled : (Lit.t * int) list) =
  match levelled with
  | [] -> None
  | (l0, v0) :: rest ->
      Some
        (fst
           (List.fold_left
              (fun (l, v) (l', v') -> if v' > v then (l', v') else (l, v))
              (l0, v0) rest))

(* The assertion a consumer did not make, made from the clause: [lit] with the negation of
   every other literal as its facts. Its trace line is the clause itself, which is on the
   page at level 0. *)
let assert_directly ctx store (lit : Lit.t) (lits : Lit.t list) =
  let decl = Learned.decl_of_encoding ctx.Justify.encoding in
  let others = List.filter (fun l -> not (Lit.equal l lit)) lits in
  let facts = List.filter_map (fun l -> fact_of_decision decl (Lit.negate l)) others in
  let fact = fact_of_decision decl lit in
  match (lit.Lit.v, fact, Store.var_named store (Lit.owner lit.Lit.v)) with
  | Lit.Ge (_, k), Some f, Some x when List.length facts = List.length others ->
      let j = Reason.because ~concludes:(Some f) facts (Explanation.clause lits) in
      ignore
        (if lit.Lit.positive then Store.set_lo store x k j
         else Store.set_hi store x (k - 1) j
          : Store.outcome)
  | _
    when Clause.Value_clause.needed lits
         && Clause.Value_clause.assert_once store ~decl lit lits ->
      (* a value or interval literal in the clause (D-0325): one run of its propagator *)
      ()
  | _ ->
      failwith
        (Printf.sprintf
           "Search.cdcl: the clause asserting %s cannot be asserted from its facts; \
            going on would re-take the decision and loop"
           (Lit.to_string lit))

(* The order's next choice, exactly as [dfs] asks it, or [None] when everything is
   fixed. *)
let next_choice (order : order) store =
  match match staged_of order with Some st -> st store | None -> None with
  | Some c -> Some c
  | None ->
      let cands = unfixed store in
      if Array.length cands > 0 then Some (order store cands) else None

(* BAGUETTE_JUMP_REUSE (D-0328): where the loop goes back when the learned clause asserts
   at [jump] and its highest level is [top]: to [jump], except over the levels the order
   would take again as they are, which are kept (the clause is unit at every level in
   [jump, top), so its literal is asserted at the level kept, recorded there, as D-0224's
   chronological step does). Under the annotation's order (the fixed search's, and the
   even runs of the free search's alternation, [alternate]) every level is taken again:
   go back one level, the user's "with a fixed order one does not backjump". Under the
   activity order, the levels from [jump + 1] up whose decision variable still outscores
   every unfixed variable, as D-0137's trail reuse keeps them at a restart (van der Tak,
   Ramos and Heule 2011). No threshold: what is kept is what the order would redo. *)
let reuse_back stats store ~entry ~jump ~top (decisions : Lit.t list) =
  let annotation_now, act =
    match stats.strat with
    | None -> (true, None)
    | Some st -> (
        match st.st_activity with
        | None -> (true, None)
        | Some a -> (st.st_alternate && Restart.run st.st_restart land 1 = 0, Some a))
  in
  if annotation_now then Stdlib.max jump (top - 1)
  else
    match act with
    | None -> jump
    | Some a ->
        let best = Activity.best_score a (unfixed store) in
        (* [decisions] is newest first, one literal per level above [entry]: the
           decision of level [l] is the [(l - entry)]-th from the oldest. *)
        let oldest_first = Array.of_list (List.rev decisions) in
        let rec keep l =
          if l >= top - 1 then l
          else
            let i = l + 1 - entry - 1 in
            if i < 0 || i >= Array.length oldest_first then l
            else
              match Activity.var_of_lit store oldest_first.(i) with
              | Some v when Activity.score a v > best -> keep (l + 1)
              | Some _ | None -> l
        in
        keep jump

(* ------------------------------------- trail saving (D-0336, M19-config-T25) *)

(* BAGUETTE_TRAIL_SAVE (D-0336, Hickey and Bacchus, SAT 2020): what a backjump of the CDCL
   loop undoes is kept, and the re-descent pushes it again instead of propagating it again.

   THE SAVED SEGMENT. At a backjump from the conflict level [d] to [t], the entries of the
   levels [t+1 .. d-1] become items, oldest first (the conflict level is not saved: it is
   the contradiction). A decision becomes [Dec], the bound its push left. An implied entry
   of a replayable shape becomes [Imp]: its variable, its moves read off [old] and [now]
   as integers (a [Domain.t] of an undone level is a stale version, D-0222), its reason's
   facts MATERIALISED now (a [Later] or [Rebuilt] reason reads a history that
   [Store.check_history] refuses once the trail is cut below it, D-0124), the instance
   that made it (when it is alive and the entry was not made under [deriving_ahead], else
   [no_prop]) and the ids of the trace lines [Trace.emit] wrote for it at this conflict.
   Replayable: not a bulk entry, at most one interior hole, and a bound move whose line
   carries no settle facts ([Trace.lines]'s run of holes next to the new bound is empty).
   Anything else is [Skip]. Those line ids are moved to level 0 ([Writer.retag]) before
   [backjump] wipes the levels, so the segment owns them from then on.

   THE REPLAY, at the top of every iteration and at every fixpoint before a decision:
   from the cursor, a [Dec] that holds is stepped over and one that does not stops the
   walk; an [Imp] whose facts all hold is pushed through the ordinary mutators with those
   facts as its reason and the clause "facts imply claim" as its justification, and its
   line ids move to the store's current level, where the wipe of that level deletes them
   with the new entry; one whose claim already holds is stepped over; one whose claim
   empties a domain stops the walk unpushed (the engine meets that conflict itself); one
   with a fact that does not hold stops the walk before the fixpoint and is stepped over
   (dead) at it. Never at a level at or below the loop's entry level. The segment's ids
   still owned when it is replaced, or at the end, are deleted.

   WHY THE PROOF STAYS SOUND (D-0336 section 2). The kept line of an entry is the clause
   "its facts imply its claim", decision-free and a consequence of the model (D-0018),
   with no other literal (the settle exclusion above). A replayed entry is pushed only
   when every one of those facts holds, so its claim is implied by the trail; it has the
   same facts as its reason, so analysis reads it as the original. Its own trace line,
   written at the next conflict by [Trace.emit], is its claim and the negated facts, plus
   the facts of the holes a settle in the NEW domain walked over: negate it and the kept
   line propagates the old claim, each hole's line (earlier on the trail, so written
   first) carries it to the new one. RUP in sequence, as D-0018 requires. The kept line
   is retagged to the replayed entry's level, the level that entry's line is written at,
   so the two are wiped together; every kept id has exactly one owner (its level, then
   the segment, then a level again, or a deletion), so I-X2 holds. The search does not
   read the writer, so it is the same with and without the proof.

   What it costs: one domain read per fact at the replay, one materialisation per saved
   entry at the save, and the engine still runs every instance watching a replayed
   variable once (I-P2 by the engine's own argument; dropping those runs is an engine
   rule, D-0336 section 3). *)
module Saved = struct
  type move = Lo of int | Hi of int | Hole of int

  type imp = {
    i_var : Var.t;
    i_name : string;
    i_moves : move list;
    i_names : string array;
    i_vals : int array;
        (* The reason's facts, in its order: the owner's name, and three ints, the kind
           (0 [At_least], 1 [At_most], 2 [Differs]), the value and the declared bound
           ([decl], 0 for a [Differs]). Arrays and not [Reason.fact] records: the segment
           lives until the next backjump, and a Linear reason of a long row holds
           hundreds of facts (387 on average on network_50), which as records and list
           cells were a fifth of the run in the major GC's marking and promotion; the
           names are the facts' own strings, so the save looks none up (a lookup per
           fact was 12 % of the instructions there). *)
    i_prop : int;
    mutable i_kept : Writer.cid list;
        (* The line ids the segment owns: emptied when they move to a level. *)
  }

  type item =
    | Dec of { d_var : Var.t; d_lower : bool; d_value : int }
    | Imp of imp
    | Skip

  (* [taint]: the first index whose facts the walk must check. Before it, every item was
     pushed or already held when the walk passed it, so the store is at least as strong
     on every variable as the old trail was at the same item, and an item's facts, which
     held there, hold now (Hickey and Bacchus's theorem 1 read over domains, D-0336
     section 2); BAGUETTE_DEBUG checks them anyway. An item stepped over unapplied ([Skip],
     dead) moves it to the next index; the carried rest of an older segment ([Ts_keep])
     starts at it. *)
  type t = {
    mutable items : item array;
    mutable len : int;
    mutable cur : int;
    mutable taint : int;
  }

  let create () = { items = [||]; len = 0; cur = 0; taint = 0 }
end

(* A reason's facts as [Saved.imp]'s two arrays: the owners' names (shared with the
   facts, so no name is looked up at the save) and three ints a fact. *)
let compact_facts (fs : Reason.fact list) : string array * int array =
  let n = List.length fs in
  let names = Array.make n "" and vals = Array.make (3 * n) 0 in
  List.iteri
    (fun i (f : Reason.fact) ->
      let o = 3 * i in
      match f with
      | Reason.At_least { name; value; decl } ->
          names.(i) <- name;
          vals.(o + 1) <- value;
          vals.(o + 2) <- decl
      | Reason.At_most { name; value; decl } ->
          names.(i) <- name;
          vals.(o) <- 1;
          vals.(o + 1) <- value;
          vals.(o + 2) <- decl
      | Reason.Differs { name; value } ->
          names.(i) <- name;
          vals.(o) <- 2;
          vals.(o + 1) <- value)
    fs;
  (names, vals)

(* The facts back as [Reason.fact]s, in their order: read from the item's own arrays
   only, the discipline of a [Rebuilt] reason (D-0275). *)
let facts_of_compact (names : string array) (vals : int array) : Reason.fact list =
  let rec go i acc =
    if i < 0 then acc
    else
      let o = 3 * i in
      let name = names.(i) and value = vals.(o + 1) and decl = vals.(o + 2) in
      let f =
        match vals.(o) with
        | 0 -> Reason.At_least { name; value; decl }
        | 1 -> Reason.At_most { name; value; decl }
        | _ -> Reason.Differs { name; value }
      in
      go (i - 1) (f :: acc)
  in
  go (Array.length names - 1) []

(* The item a saved trail entry becomes (see [Saved]); read while the entry is still on
   the trail, its levels not yet undone. *)
let saved_item ~(reuse : int -> Store.entry -> (string array * int array) option) engine
    store trace stats i : Saved.item =
  let e = Store.trail_entry store i in
  let old = e.Store.old and now = e.Store.now in
  if Store.is_level_start store i then
    let lower = Domain.lo now > Domain.lo old in
    Saved.Dec
      {
        d_var = e.Store.var;
        d_lower = lower;
        d_value = (if lower then Domain.lo now else Domain.hi now);
      }
  else
    let moves =
      if Option.is_some e.Store.per_value then None
      else
        match Domain.classify ~old ~now with
        | Domain.NoChange -> None
        | Domain.Bound { lo; hi } ->
            let lo_ok =
              match lo with None -> true | Some b -> Trace.holes_below old b = []
            in
            let hi_ok =
              match hi with None -> true | Some b -> Trace.holes_above old b = []
            in
            if lo_ok && hi_ok then
              Some
                (List.filter_map Fun.id
                   [
                     Option.map (fun b -> Saved.Lo b) lo;
                     Option.map (fun b -> Saved.Hi b) hi;
                   ])
            else None
        | Domain.Holes [ v ] -> Some [ Saved.Hole v ]
        | Domain.Holes _ -> None
    in
    match moves with
    | None | Some [] ->
        stats.ts_shape <- stats.ts_shape + 1;
        Saved.Skip
    | Some mv ->
        let p = e.Store.prop in
        let prop =
          if e.Store.ahead || p = Store.no_prop || Engine.removed engine p then
            Store.no_prop
          else p
        in
        let names, vals =
          match reuse i e with
          | Some nv ->
              stats.ts_reused <- stats.ts_reused + 1;
              nv
          | None -> compact_facts (Reason.facts e.Store.reason)
        in
        let lines = Trace.lines_at trace e in
        Saved.Imp
          {
            i_var = e.Store.var;
            i_name = Store.name store e.Store.var;
            i_moves = mv;
            i_names = names;
            i_vals = vals;
            i_prop = prop;
            i_kept = List.map (fun w -> w.Trace.w_cid) lines;
          }

(* Does every fact of an item hold in the store as it stands. A name the store does not
   know answers [false]: the item is then never pushed. *)
let facts_hold store (it : Saved.imp) =
  let names = it.Saved.i_names and vals = it.Saved.i_vals in
  let n = Array.length names in
  let rec go i =
    i >= n
    ||
    let x = Store.var_index_named store names.(i) in
    x >= 0
    &&
    let d = Store.get store x and o = 3 * i in
    let value = vals.(o + 1) in
    (match vals.(o) with
    | 0 -> Domain.lo d >= value
    | 1 -> Domain.hi d <= value
    | _ -> not (Domain.mem d value))
    && go (i + 1)
  in
  go 0

(* Push one [Imp] item's moves (its facts hold: the caller checked). Returns whether some
   move changed the store and whether one emptied a domain (the walk stops there); a hole
   now on a bound is not pushed and answers [`Dead] when nothing else moved. *)
let replay_push ctx store (it : Saved.imp) =
  let decl = Learned.decl_of_encoding ctx.Justify.encoding in
  let name = it.Saved.i_name and x = it.Saved.i_var in
  let names = it.Saved.i_names and vals = it.Saved.i_vals in
  (* The reason: the item's facts, rebuilt when asked (a [Rebuilt] reason over the item's
     own arrays, D-0275's discipline). The justification: the
     clause "facts imply claim", which is the kept line; a thunk over the same data (no
     store, I-X6), forced only by a reader that renders an entry's derivation (element's
     frames; the bits arm, which declines a clause). *)
  let justified concludes claim =
    Reason.because_rebuilt ~concludes
      ~empty:(Array.length names = 0)
      (fun () -> facts_of_compact names vals)
      (Explanation.deferred (fun () ->
           Explanation.clause
             (claim
             @ List.map Lit.negate (Reason.lits_of_facts (facts_of_compact names vals)))))
  in
  let one (mv : Saved.move) =
    let d = Store.get store x in
    match mv with
    | Saved.Lo b ->
        if Domain.lo d >= b then `Held
        else
          let lit = Lit.ge name b in
          `Out (Store.set_lo store x b (justified (fact_of_decision decl lit) [ lit ]))
    | Saved.Hi b ->
        if Domain.hi d <= b then `Held
        else
          let lit = Lit.negate (Lit.ge name (b + 1)) in
          `Out (Store.set_hi store x b (justified (fact_of_decision decl lit) [ lit ]))
    | Saved.Hole v ->
        if not (Domain.mem d v) then `Held
        else if v <= Domain.lo d || v >= Domain.hi d then `Dead
        else
          `Out
            (Store.remove store x v
               (justified None [ Lit.negate (Lit.ge name v); Lit.ge name (v + 1) ]))
  in
  let run () =
    let rec go changed dead = function
      | [] -> (changed, dead, false)
      | mv :: rest -> (
          match one mv with
          | `Held -> go changed dead rest
          | `Dead -> go changed true rest
          | `Out Store.Changed -> go true dead rest
          | `Out Store.Unchanged -> go changed dead rest
          | `Out (Store.Conflict _) -> (changed, dead, true))
    in
    go false false it.Saved.i_moves
  in
  if it.Saved.i_prop = Store.no_prop then run ()
  else Store.with_running store it.Saved.i_prop run

let cdcl engine store ctx trace stats cfg (order : order) : node =
  let entry = Store.level store in
  stats.cdcl_run <- true;
  (* The decision literals of the open levels above [entry], newest first, one per level:
     [dfs]'s [decisions], kept here because there is no recursion to carry it. *)
  let decisions = ref [] in
  let drop_to b =
    let rec go n l =
      if n <= 0 then l else match l with [] -> [] | _ :: r -> go (n - 1) r
    in
    decisions := go (List.length !decisions - (b - entry)) !decisions
  in
  (* The literal the last backjump left to be asserted, with its clause. *)
  let expect = ref None in
  (* The fallback assertions made chronologically (D-0224), above their true level
     [b]: (literal, nogood, b, recorded level). See [repush]. *)
  let chrono_fallbacks = ref [] in
  (* After a backjump to [t]: a fallback assertion recorded above [t] whose nogood is
     still unit ([b <= t]) is pushed again at [t] from the same line, which is filed at
     [b] and so still on the page; one whose [b] was popped is dropped, its nogood's other
     literals with it; one pushed at its true level needs no more care. *)
  let repush t =
    if !chrono_fallbacks <> [] then
      chrono_fallbacks :=
        List.filter_map
          (fun ((lit, lits, b, at) as e) ->
            if t < b then None
            else if at <= t then Some e
            else (
              if lit_status store lit = 0 then (
                stats.lo_repushed <- stats.lo_repushed + 1;
                assert_directly ctx store lit lits);
              if t = b then None else Some (lit, lits, b, t)))
          !chrono_fallbacks
  in
  (* D-0336: the saved segment ([Saved]), under BAGUETTE_TRAIL_SAVE only. *)
  let ts_on = cfg.trail_save <> Ts_off in
  let seg = Saved.create () in
  let writer = ctx.Justify.writer in
  (* Per trail position, the entry a replay pushed there and the arrays its reason is
     rebuilt from: a later save of that entry takes them as they are instead of
     materialising the reason again ([saved_item]'s [reuse]). Physical identity of the
     entry is the key, as [Trace.resync]'s: a slot refilled since answers nothing. *)
  let origin = ref [||] in
  let reuse i (e : Store.entry) =
    if i < Array.length !origin then
      match !origin.(i) with
      | Some (e', names, vals) when e' == e -> Some (names, vals)
      | Some _ | None -> None
    else None
  in
  let remember_origin from upto (it : Saved.imp) =
    if upto > Array.length !origin then (
      let a = Array.make (Stdlib.max upto (2 * Array.length !origin)) None in
      Array.blit !origin 0 a 0 (Array.length !origin);
      origin := a);
    for p = from to upto - 1 do
      !origin.(p) <- Some (Store.trail_entry store p, it.Saved.i_names, it.Saved.i_vals)
    done
  in
  (* Set by a replay that pushed, read by the next [Engine.propagate] for the
     confirmation counters. *)
  let ts_pending = ref false in
  (* Delete the line ids the items [from, upto) still own (level 0, the segment's). *)
  let ts_release from upto =
    let ids = ref [] in
    for k = from to upto - 1 do
      match seg.Saved.items.(k) with
      | Saved.Imp it when it.Saved.i_kept <> [] ->
          ids := List.rev_append it.Saved.i_kept !ids;
          it.Saved.i_kept <- []
      | Saved.Imp _ | Saved.Dec _ | Saved.Skip -> ()
    done;
    match !ids with
    | [] -> ()
    | ids ->
        Debug.check "D-0336: a discarded kept line is the saved segment's (tagged 0)"
          (fun () -> List.for_all (fun c -> Writer.tag_level writer c = Some 0) ids);
        Writer.delete_many writer (List.sort Int.compare ids)
  in
  (* Drop the whole segment: its unreached items counted, its ids deleted. *)
  let ts_discard () =
    if seg.Saved.len > 0 then (
      for k = seg.Saved.cur to seg.Saved.len - 1 do
        match seg.Saved.items.(k) with
        | Saved.Imp _ -> stats.ts_unreached <- stats.ts_unreached + 1
        | Saved.Dec _ | Saved.Skip -> ()
      done;
      ts_release 0 seg.Saved.len;
      seg.Saved.items <- [||];
      seg.Saved.len <- 0;
      seg.Saved.cur <- 0;
      seg.Saved.taint <- 0)
  in
  (* At a backjump from [d] to [target], BEFORE [backjump]: the levels [target+1 .. d-1]
     become the segment, and their kept line ids move to level 0 so the wipe leaves them.
     Under [Ts_keep] the unreached rest of the previous segment follows the new one, unless
     the two would hold more items than the store has variables. *)
  let ts_save ~target ~d =
    if ts_on then (
      let p0 = Store.trail_mark_at store target in
      let p1 = if d - 1 > target then Store.trail_mark_at store (d - 1) else p0 in
      let fresh =
        Array.init (p1 - p0) (fun k ->
            saved_item ~reuse engine store trace stats (p0 + k))
      in
      stats.ts_saved <- stats.ts_saved + (p1 - p0);
      (* The positions the backjump undoes were read: their slots would only keep arrays
         alive, up to a trail's worth of reasons. *)
      for p = p0 to Stdlib.min (Array.length !origin) (Store.trail_length store) - 1 do
        !origin.(p) <- None
      done;
      Array.iteri
        (fun k item ->
          match item with
          | Saved.Imp it ->
              Debug.check "D-0336: a kept line is live, tagged at its entry's level"
                (fun () ->
                  Writer.is_null writer
                  ||
                  let lvl = Store.level_of_index store (p0 + k) in
                  List.for_all
                    (fun c ->
                      Writer.tag_level writer c = Some lvl
                      && ((not (Writer.auditing writer)) || Writer.is_live writer c))
                    it.Saved.i_kept);
              List.iter (fun c -> Writer.retag writer c 0) it.Saved.i_kept;
              stats.ts_facts <- stats.ts_facts + Array.length it.Saved.i_names;
              stats.ts_kept <- stats.ts_kept + List.length it.Saved.i_kept
          | Saved.Dec _ | Saved.Skip -> ())
        fresh;
      let rest = seg.Saved.len - seg.Saved.cur in
      let carried =
        if
          cfg.trail_save = Ts_keep && rest > 0
          && Array.length fresh + rest <= Store.n_vars store
        then (
          ts_release 0 seg.Saved.cur;
          Array.sub seg.Saved.items seg.Saved.cur rest)
        else (
          ts_discard ();
          [||])
      in
      seg.Saved.items <- Array.append fresh carried;
      seg.Saved.len <- Array.length seg.Saved.items;
      seg.Saved.cur <- 0;
      seg.Saved.taint <- Array.length fresh)
  in
  (* The walk of [Saved]'s header from the cursor; the number of items pushed. Before the
     engine's fixpoint ([at_fixpoint = false]) an item with a fact that does not hold stops
     the walk, at the fixpoint it is dead and stepped over. *)
  let ts_replay ~at_fixpoint =
    if (not ts_on) || seg.Saved.len = 0 then 0
    else
      let pushed = ref 0 and go_on = ref true in
      let before = Store.trail_length store in
      (* Step over the item at the cursor without applying it: the items after it are
         checked from now on. *)
      let pass () =
        seg.Saved.cur <- seg.Saved.cur + 1;
        if seg.Saved.cur < seg.Saved.taint then seg.Saved.taint <- seg.Saved.cur
      in
      while !go_on && seg.Saved.cur < seg.Saved.len do
        match seg.Saved.items.(seg.Saved.cur) with
        | Saved.Skip -> pass ()
        | Saved.Dec { d_var; d_lower; d_value } ->
            let dm = Store.get store d_var in
            if if d_lower then Domain.lo dm >= d_value else Domain.hi dm <= d_value then
              seg.Saved.cur <- seg.Saved.cur + 1
            else go_on := false
        | Saved.Imp it ->
            let check = seg.Saved.cur >= seg.Saved.taint in
            if (not check) && Debug.enabled then
              Debug.check
                "D-0336: an item before the taint has every fact holding (the saved \
                 trail's reason-soundness over domains)" (fun () -> facts_hold store it);
            if Store.level store <= entry then go_on := false
            else if (not check) || facts_hold store it then (
              let at = Store.trail_length store in
              let changed, dead, conflict = replay_push ctx store it in
              remember_origin at (Store.trail_length store) it;
              if changed then (
                let lvl = Store.level store in
                Debug.check
                  "D-0336: a replayed entry's kept lines are the segment's, above entry"
                  (fun () ->
                    lvl > entry
                    && List.for_all
                         (fun c -> Writer.tag_level writer c = Some 0)
                         it.Saved.i_kept);
                List.iter (fun c -> Writer.retag writer c lvl) it.Saved.i_kept;
                it.Saved.i_kept <- [];
                stats.ts_pushed <- stats.ts_pushed + 1;
                incr pushed)
              else if (not conflict) && not dead then stats.ts_held <- stats.ts_held + 1;
              if conflict then (
                stats.ts_conflicts <- stats.ts_conflicts + 1;
                go_on := false)
              else if dead && not changed then (
                stats.ts_dead <- stats.ts_dead + 1;
                pass ())
              else seg.Saved.cur <- seg.Saved.cur + 1)
            else if at_fixpoint then (
              stats.ts_dead <- stats.ts_dead + 1;
              pass ())
            else go_on := false
      done;
      stats.ts_entries <- stats.ts_entries + (Store.trail_length store - before);
      if !pushed > 0 then ts_pending := true;
      if seg.Saved.cur >= seg.Saved.len then ts_discard ();
      !pushed
  in
  let decide (c : choice) =
    let push lit outcome lvl =
      (match (outcome : Store.outcome) with
      | Store.Changed -> ()
      | Store.Unchanged | Store.Conflict _ ->
          invalid_arg
            (Printf.sprintf "Search.cdcl: the decision %s did not narrow"
               (Lit.to_string lit)));
      check_decision_landed store lvl outcome;
      decisions := lit :: !decisions
    in
    let open_level () =
      Store.new_level store;
      let lvl = Store.level store in
      Writer.set_level ctx.Justify.writer lvl;
      lvl
    in
    let assume x lit ~lower k =
      let lvl = open_level () in
      let j = Reason.because ~concludes:None Reason.none (Explanation.decision lit) in
      push lit (if lower then Store.set_lo store x k j else Store.set_hi store x k j) lvl
    in
    stats.nodes <- stats.nodes + 1;
    (match c with
    | Split dec ->
        let v = dec.d_var in
        let d = Store.get store v in
        let k = dec.d_split in
        if k < Domain.lo d || k >= Domain.hi d then
          invalid_arg
            (Printf.sprintf "Search.cdcl: the order split %s at %d, outside [%d, %d)"
               (Store.name store v) k (Domain.lo d) (Domain.hi d));
        let lit = Lit.ge (Store.name store v) (k + 1) in
        ensure_decision_atom ctx lit;
        stats.decisions <- stats.decisions + 1;
        Phase.Descent.decision store
          ~level:(Store.level store + 1)
          (if dec.d_high_first then lit else Lit.negate lit);
        if dec.d_high_first then assume v lit ~lower:true (k + 1)
        else assume v (Lit.negate lit) ~lower:false k
    | Assign a ->
        let v = a.a_var and m = a.a_value in
        let d = Store.get store v in
        if not (Domain.mem d m && Domain.lo d < m && m < Domain.hi d) then
          invalid_arg
            (Printf.sprintf "Search.cdcl: %s = %d is not a strictly interior member of %s"
               (Store.name store v) m (Domain.to_string d));
        let name = Store.name store v in
        let dec_ge = Lit.ge name m and dec_le = Lit.le name m in
        ensure_decision_atom ctx dec_ge;
        ensure_decision_atom ctx dec_le;
        stats.decisions <- stats.decisions + 2;
        stats.assigns <- stats.assigns + 1;
        Phase.Descent.decision store ~level:(Store.level store + 1) dec_ge;
        assume v dec_ge ~lower:true m;
        assume v dec_le ~lower:false m);
    let depth = Store.level store - entry in
    if depth > stats.max_depth then stats.max_depth <- depth
  in
  let conflict (c : Store.conflict) =
    let d = Store.level store in
    (try Trace.emit ~stop:(inner_stop cfg) ctx trace store
     with Trace.Stopped | Baguette_proof.Deadline.Stop ->
       stats.stopped_in_trace <- true;
       raise Limit_hit);
    (* D-0257: every line the trail owes is on the page, the last assertion's included
       (or it was dropped by this conflict before the fixpoint), so the clause it rested
       on may be evicted from here on. *)
    Retention.release_held stats.db;
    (try
       state_conflict ctx trace c;
       ignore (bridges ctx trace stats store !decisions : Lit.t list)
     with Baguette_proof.Deadline.Stop ->
       (* D-0299: a stop between the conflict's own lines is the trace's. *)
       stats.stopped_in_trace <- true;
       raise Limit_hit);
    stats.last_pb <- None;
    (* D-0361, BAGUETTE_LEARN_TRACE: the counters that say which path learned. *)
    let lt0 =
      (stats.n_pb_fallback, stats.lo_pb_capped, stats.lo_pb_nojump, !Pb_analysis.uip_taken)
    in
    (* THE CLAUSE CASE (D-0350, BAGUETTE_PB_CLAUSE=walk). The 1UIP walk first, as the clause
       loop makes it (its minimisation included); when the conflict's propagator and every
       entry the walk resolved give the PB analysis no row richer than a clause, the
       analysis would resolve clauses only, and the conflict is learned as the loop learns
       it, without the analysis ([clause_case]). Otherwise the walk is kept for the clause
       a clause row gives way to. A conflict whose own row is richer is not walked. *)
    let loop_form = !Pb_analysis.clause_form = Pb_analysis.Form_loop in
    let walk, clause_case =
      if cfg.pb_only && cfg.learn && cfg.pb && loop_form && not pb_beside then (
        (* D-0361, BAGUETTE_PB_CLAUSE=loop: the whole walk on every conflict; a richer
           entry (or a richer conflict) is noted, not a stop. The walk writes nothing, so
           the analysis that may follow sees the page it would have seen without it. *)
        let rich =
          ref
            (not
               (instance_clausal engine store stats c.Store.c_prop ~at:(-1) ~pivot:None))
        in
        let check at =
          (let k = learned_kind stats (Store.trail_entry store at).Store.prop in
           stats.lu_walk_entries <- stats.lu_walk_entries + 1;
           if Char.equal k kind_pb then stats.lu_pb_reason <- stats.lu_pb_reason + 1
           else if Char.equal k kind_clause then
             stats.lu_cls_reason <- stats.lu_cls_reason + 1);
          if not !rich then
            let e = Store.trail_entry store at in
            if
              not
                (instance_clausal engine store stats e.Store.prop ~at
                   ~pivot:(Some (entry_claim store e)))
            then rich := true
        in
        match
          Learn.at_conflict ~policy:cfg.policy ~closure:false ~on_resolve:check store c
            ~scope_of:(Engine.scope engine)
            ~decl:(Learned.decl_of_encoding ctx.Justify.encoding)
        with
        | exception Baguette_proof.Deadline.Stop ->
            stats.stopped_in_analysis <- true;
            raise Limit_hit
        | None -> (None, false)
        | Some l when !rich ->
            stats.lo_pb_walk_rich <- stats.lo_pb_walk_rich + 1;
            (Some l, false)
        | Some l ->
            stats.lo_pb_walked <- stats.lo_pb_walked + 1;
            (Some l, true))
      else if
        cfg.pb_only && cfg.learn && cfg.pb
        && (!Pb_analysis.clause_form = Pb_analysis.Form_walk
           || !Pb_analysis.clause_form = Pb_analysis.Form_walkrow)
        && instance_clausal engine store stats c.Store.c_prop ~at:(-1) ~pivot:None
      then (
        (* The walk stops at the first entry whose row is richer than a clause
           ([Rich_entry], raised by the hook before the entry is resolved): what it had
           done is dropped and the conflict goes to the PB analysis. *)
        let check at =
          let e = Store.trail_entry store at in
          if
            not
              (instance_clausal engine store stats e.Store.prop ~at
                 ~pivot:(Some (entry_claim store e)))
          then raise Rich_entry
        in
        match
          Learn.at_conflict ~policy:cfg.policy ~closure:false ~on_resolve:check store c
            ~scope_of:(Engine.scope engine)
            ~decl:(Learned.decl_of_encoding ctx.Justify.encoding)
        with
        | exception Baguette_proof.Deadline.Stop ->
            stats.stopped_in_analysis <- true;
            raise Limit_hit
        | exception Rich_entry ->
            stats.lo_pb_walk_rich <- stats.lo_pb_walk_rich + 1;
            (None, false)
        | None -> (None, false)
        | Some l ->
            stats.lo_pb_walked <- stats.lo_pb_walked + 1;
            (Some l, true))
      else (None, false)
    in
    (* BAGUETTE_PB_ONLY (D-0328, the user's direction of 2026-12-04): one conflict
       analysis, the PB one, whose row is the only constraint learned, and the search
       goes back to the highest level where that row propagates ([pb_row_jump]). The
       clause walk below runs only when the analysis gives no row, when the row's
       instance is declined, or when its jump level cannot be computed (counted). *)
    let sole =
      if clause_case then None
      else if cfg.pb_only && cfg.learn && cfg.pb && not pb_beside then
        (* D-0341's diagnostic (BAGUETTE_PB_VS_CLAUSE): the clause path's 1UIP clause of
           the same conflict, computed before the analysis writes anything, learned
           nowhere. *)
        (* D-0361: the same walk feeds BAGUETTE_PB_BUMP=uip|union and BAGUETTE_PB_LBD_FROM=uip. *)
        let uip =
          if loop_form then walk
          else if
            Pb_analysis.vs_clause_setting < 0 && pb_bump = Bump_row && not pb_lbd_uip
          then None
          else
            match
              Learn.at_conflict ~policy:cfg.policy ~closure:false store c
                ~scope_of:(Engine.scope engine)
                ~decl:(Learned.decl_of_encoding ctx.Justify.encoding)
            with
            | Some l -> Some l
            | None -> None
            | exception Baguette_proof.Deadline.Stop ->
                stats.stopped_in_analysis <- true;
                raise Limit_hit
        in
        let vs = if Pb_analysis.vs_clause_setting < 0 then None else uip in
        let vs_record t row_jump =
          match vs with
          | None -> ()
          | Some l ->
              let levelled = Learn.levelled l in
              Pb_analysis.record_vs_clause store ~t ~clause:levelled
                ~raw:(Learn.raw_levelled l)
                ~clause_jump:(fst (asserting_level ~entry levelled))
                ~row_jump
        in
        let register_clause ~cid ~lits =
          let made () = stats.n_clause_instances + List.length stats.globals_rev in
          let n0 = made () in
          register_learned engine store ctx stats ~rest_satisfied:cfg.rest_satisfied ~cid
            ~lits;
          made () > n0
        in
        let sole_lbd = if pb_lbd_uip then Option.map Learn.lbd uip else None in
        match
          implies_both_pending := false;
          pb_analyse_and_record ~trace ~register_clause ?sole_lbd
            ?uip:(if loop_form then uip else None)
            ~sole:true engine store ctx stats cfg c ~clause_converts:false ~lbd:0
            ~decl:(Learned.decl_of_encoding ctx.Justify.encoding)
        with
        | Some (t, _, true) when !implies_both_pending ->
            (* D-0380, BAGUETTE_PB_IMPLIES=both: the row is learned (stated, registered,
               held) and the clause loop learns the 1UIP clause beside it, by the clause
               path below with the walk already made; the clause drives the jump, so the
               row is not offered as a lower one ([stats.last_pb]). *)
            implies_both_pending := false;
            incr implies_both;
            vs_record t (pb_row_jump store ~entry ~top:d t.Pb_analysis.row);
            stats.last_pb <- None;
            None
        | Some (t, _, true) -> (
            let j = pb_row_jump store ~entry ~top:d t.Pb_analysis.row in
            vs_record t j;
            match j with
            | Some l -> Some (t, l, uip)
            | None ->
                stats.lo_pb_nojump <- stats.lo_pb_nojump + 1;
                if
                  List.exists
                    (fun (tm : Learned.term) ->
                      match tm.Learned.lit.Lit.v with
                      | Lit.Ge _ -> false
                      | Lit.Eq _ | Lit.Bit _ -> true)
                    (Learned.terms t.Pb_analysis.row)
                then stats.lo_pb_nojump_lits <- stats.lo_pb_nojump_lits + 1;
                None)
        | Some (_, _, false) ->
            stats.lo_pb_declined <- stats.lo_pb_declined + 1;
            None
        | None -> None
      else None
    in
    match sole with
    | Some (t, jump, uip) ->
        (match uip with
        | Some l when margin_on ->
            (* D-0400, BAGUETTE_ROW_MARGIN: the row's jump against the clause's level *)
            let c = fst (asserting_level ~entry (Learn.levelled l)) in
            let k = if jump < c then 6 else if jump = c then 7 else 8 in
            mg.(k) <- mg.(k) + 1
        | Some _ | None -> ());
        stats.lo_pb_sole <- stats.lo_pb_sole + 1;
        stats.last_pb <- None;
        (* The row's own LBD and its literals' activity, as the clause path does for the
           clause (D-0329); the 1UIP clause's under D-0361's switches. *)
        let row_lits =
          List.map
            (fun (tm : Learned.term) -> tm.Learned.lit)
            (Learned.terms t.Pb_analysis.row)
        in
        let row_lbd =
          match Pb_analysis.clause_lbd store t.Pb_analysis.row with
          | Some b -> b
          | None -> List.length t.Pb_analysis.levels
        in
        let lbd =
          match uip with
          | Some l when pb_lbd_uip -> Learn.lbd l
          | Some _ | None -> row_lbd
        in
        let bumped =
          match ((if loop_form then Bump_uip else pb_bump), uip) with
          | Bump_row, _ | _, None -> row_lits
          | Bump_uip, Some l -> Learn.bump_lits l
          | Bump_union, Some l -> row_lits @ Learn.bump_lits l
        in
        (match stats.strat with
        | Some st -> (
            st.st_lbd <- Some lbd;
            match st.st_activity with
            | Some a -> Activity.bump_lits a store bumped
            | None -> ())
        | None -> ());
        stats.lo_pending <- Some ([], d);
        let target =
          match restart_after_conflict stats store c !decisions with
          | Some r ->
              let r = Stdlib.max entry r in
              stats.restart_targets <- stats.restart_targets + r;
              Stdlib.min jump r
          | None -> jump
        in
        if learn_trace then
          Printf.eprintf "lt %d d=%d dec=%s row j=%d t=%d lbd=%d [%s] bump [%s]\n"
            stats.conflicts d
            (match !decisions with l :: _ -> Lit.to_string l | [] -> "-")
            jump target lbd (lt_row t.Pb_analysis.row) (lt_lits bumped);
        if target < d - 1 then
          stats.lo_undone <-
            stats.lo_undone
            + (Store.trail_mark_at store (d - 1) - Store.trail_mark_at store target);
        ts_save ~target ~d;
        Phase.Descent.jump ~entry ~d ~target !decisions;
        phase_jump stats ~entry ~d ~target !decisions;
        backjump ctx stats store target;
        drop_to target;
        repush target;
        observe_resume stats store ~sk:(Stdlib.max 0 (d - 1 - target));
        expect := None
    | None ->
        stats.last_pb <- None;
        let learned =
          learn_at_conflict ~closure:false
            ~pb:((not cfg.pb_only) || pb_beside)
            ?precomputed:walk engine store ctx trace stats cfg c
        in
        let levelled =
          match learned with
          | Some (l, _) -> Learn.levelled l
          | None -> minimise stats cfg.policy (levelled_nogood !decisions ~top:d)
        in
        stats.lo_pending <- Some (List.map fst levelled, d);
        let b, asserting = asserting_level ~entry levelled in
        (* D-0328: the PB row learned beside the clause, when it asserts strictly lower
           ([pb_row_jump]); only under [config.pb_jump]. *)
        let pb_b =
          match stats.last_pb with
          | None -> None
          | Some row -> (
              stats.last_pb <- None;
              stats.lo_pb_rows <- stats.lo_pb_rows + 1;
              match pb_row_jump store ~entry ~top:d row with
              | Some l when l < b ->
                  stats.lo_pb_lower <- stats.lo_pb_lower + 1;
                  if cfg.pb_jump then (
                    stats.lo_pb_jumps <- stats.lo_pb_jumps + 1;
                    Some l)
                  else None
              | Some l when l = b ->
                  stats.lo_pb_same <- stats.lo_pb_same + 1;
                  None
              | Some _ | None ->
                  stats.lo_pb_higher <- stats.lo_pb_higher + 1;
                  None)
        in
        let jump = match pb_b with Some l -> l | None -> b in
        let fallback = Option.is_none learned in
        if fallback then (
          (* The branch nogood, [dfs]'s line, filed at the level it asserts at: it lives
             exactly as long as the assertion resting on it. Level 0 is never wiped, so a
             nogood filed there is deleted at the end with the assignment clauses. *)
          stats.lo_fallback <- stats.lo_fallback + 1;
          let cid =
            Justify.with_level ctx b (fun () ->
                Justify.emit ctx (Explanation.clause (List.map fst levelled)))
          in
          if b = 0 then stats.assign_clauses_rev <- cid :: stats.assign_clauses_rev);
        if b >= d && not asserting then
          failwith
            "Search.cdcl: a learned clause neither asserts nor sends the search lower";
        (* Where the search goes back to: [jump] ([b], where the clause is unit, or the PB
           row's lower level) or, for a jump over more than [cfg.chrono] levels, the level
           below the clause's top, where the clause is unit too. *)
        let back =
          match cfg.chrono with
          | Some thr when asserting ->
              let top = List.fold_left (fun a (_, l) -> Stdlib.max a l) entry levelled in
              if top - 1 - jump > thr then top - 1 else jump
          | (Some _ | None) when cfg.jump_reuse && asserting && pb_b = None ->
              let top = List.fold_left (fun a (_, l) -> Stdlib.max a l) entry levelled in
              reuse_back stats store ~entry ~jump ~top !decisions
          | Some _ | None -> jump
        in
        let target =
          match restart_after_conflict stats store c !decisions with
          | Some t ->
              let t = Stdlib.max entry t in
              stats.restart_targets <- stats.restart_targets + t;
              Stdlib.min back t
          | None -> back
        in
        (if learn_trace then
           let fb0, cap0, nj0, uip0 = lt0 in
           let kind =
             if stats.n_pb_fallback > fb0 then "gaveup"
             else if stats.lo_pb_capped > cap0 then "capped"
             else if stats.lo_pb_nojump > nj0 then "nojump"
             else if !Pb_analysis.uip_taken > uip0 then "uip"
             else if clause_case then "walk"
             else "clause"
           in
           match learned with
           | Some (l, _) ->
               Printf.eprintf "lt %d d=%d dec=%s %s j=%d t=%d lbd=%d [%s]%s bump [%s]\n"
                 stats.conflicts d
                 (match !decisions with l :: _ -> Lit.to_string l | [] -> "-")
                 kind jump target (Learn.lbd l)
                 (lt_lits (Learn.lits l))
                 (match pb_b with
                 | Some pl -> Printf.sprintf " pbjump=%d" pl
                 | None -> "")
                 (lt_lits (Learn.bump_lits l))
           | None ->
               Printf.eprintf "lt %d d=%d %s-fallback j=%d t=%d\n" stats.conflicts d kind
                 jump target);
        (* The entries of the levels [target + 1 .. d - 1], which the chronological step
           would have kept (D-0328's re-descent measure). *)
        if target < d - 1 then
          stats.lo_undone <-
            stats.lo_undone
            + (Store.trail_mark_at store (d - 1) - Store.trail_mark_at store target);
        ts_save ~target ~d;
        Phase.Descent.jump ~entry ~d ~target !decisions;
        phase_jump stats ~entry ~d ~target !decisions;
        backjump ctx stats store target;
        drop_to target;
        repush target;
        if target <> jump && target = back then stats.lo_chrono <- stats.lo_chrono + 1;
        (* A restart below the asserting level, or the PB row's jump below it, is not a resume
           the clause is unit at: its assertion is not checked, only the levels skipped are
           counted. *)
        if target <> back || back < b then stats.lo_pending <- Some ([], d);
        observe_resume stats store ~sk:(Stdlib.max 0 (d - 1 - target));
        let assertion =
          if asserting && target = back && back >= b then
            Option.map (fun l -> (l, List.map fst levelled)) (top_literal levelled)
          else None
        in
        if fallback then (
          (* No instance carries the nogood, so its assertion is pushed here, now. *)
          expect := None;
          Option.iter
            (fun (l, lits) ->
              assert_directly ctx store l lits;
              if target > b then
                chrono_fallbacks := (l, lits, b, target) :: !chrono_fallbacks)
            assertion)
        else expect := assertion
  in
  let result = ref None in
  while Option.is_none !result do
    if cfg.stop () then raise Limit_hit;
    ignore (ts_replay ~at_fixpoint:false : int);
    let trail_before = Store.trail_length store in
    let runs_before = !Engine.runs in
    let confirming = !ts_pending in
    ts_pending := false;
    let propagated () =
      let outcome =
        match apply_globals store stats with
        | Some c -> Engine.Conflict c
        | None when cfg.stop_poll_runs > 0 ->
            Engine.propagate ~stop:cfg.stop ~poll_runs:cfg.stop_poll_runs engine store
        | None -> Engine.propagate engine store
      in
      if confirming then (
        stats.ts_conf_runs <- stats.ts_conf_runs + (!Engine.runs - runs_before);
        stats.ts_conf_new <- stats.ts_conf_new + (Store.trail_length store - trail_before));
      outcome
    in
    match count_learned_activity stats store ~since:trail_before (propagated ()) with
    | exception Engine.Stopped ->
        stats.stopped_in_propagation <- true;
        raise Limit_hit
    | Engine.Conflict c ->
        expect := None;
        stats.conflicts <- stats.conflicts + 1;
        if Pb.cdiag then cdiag_conflict stats engine store;
        Phase.Descent.conflict store ~d:(Store.level store);
        phase_conflict stats store;
        if Store.level store <= entry then (
          result := Some (NFail ([], close_root_conflict ctx trace store c));
          ts_discard ())
        else conflict c
    | Engine.Fixpoint -> (
        match !expect with
        | Some (lit, lits) when lit_status store lit <> 1 ->
            expect := None;
            stats.lo_direct <- stats.lo_direct + 1;
            (* D-0257: the line this assertion owes rests on the learned clause, so the
               clause must still be on the page, held since its conflict. *)
            Debug.check
              "D-0257/I-X11: the CDCL loop asserts from a learned clause no longer held"
              (fun () ->
                let h = Retention.held stats.db in
                h <> [] && List.for_all (Retention.holds stats.db) h);
            assert_directly ctx store lit lits
        | Some _ | None -> (
            expect := None;
            (* D-0336: saved entries the fixpoint let through are propagated before the
               next decision. *)
            if ts_replay ~at_fixpoint:true > 0 then ()
            else
              match next_choice order store with
              | Some ch -> decide ch
              | None -> (
                  let asn = extract_assignment store in
                  let finish () =
                    backjump ctx stats store entry;
                    ts_discard ();
                    origin := [||];
                    decisions := [];
                    chrono_fallbacks := [];
                    result := Some (NSat asn)
                  in
                  match cfg.bnb with
                  | None -> finish ()
                  | Some b -> (
                      match record_improving ctx store stats b asn with
                      | `Proved -> finish ()
                      | `Continue -> ()))))
  done;
  match !result with Some r -> r | None -> assert false

(* ------------------------------------------------------------------------------ API *)

(* Probing at the root, under BAGUETTE_PROBE=root only (D-0250, M19-config-T8, off by
   default): before the first decision, each bound literal of a small domain is tried as
   a one-decision node, and one that fails is asserted negated at level 0, with the unit
   clause the failed node proves as its justification. The rule, its proof and its
   budget are lib/core/probe.ml's; this lends it the steps a failed node writes
   ([state_conflict], [bridges], [close_root_conflict]) so the two stay one rule, and
   the list the assignment decision's level-0 clauses (D-0077) are retired from, where
   each probe's unit clause is filed. [None]: search as usual; [Some]: the
   root was refuted while probing. Under [off] nothing here runs and no byte changes. *)
let probe_root engine store ctx trace stats cfg : node option =
  match Probe.mode () with
  | Probe.Off -> None
  | Probe.Root -> (
      let hooks =
        {
          Probe.state_conflict = state_conflict ctx trace;
          bridges = (fun ds -> ignore (bridges ctx trace stats store ds : Lit.t list));
          close_root = close_root_conflict ctx trace store;
          root_clause =
            (fun cid -> stats.assign_clauses_rev <- cid :: stats.assign_clauses_rev);
        }
      in
      match
        Probe.root ~engine ~store ~ctx ~trace ~stop:cfg.stop ~poll_runs:cfg.stop_poll_runs
          ~hooks
      with
      | Probe.Fixpoint -> None
      | Probe.Refuted cid -> Some (NFail ([], cid))
      | exception Probe.Stopped -> raise Limit_hit)

(* The tree walk itself, shared by [solve] and [optimise] (since branch and bound,
   M5-T1): the root probe, then [cdcl] or [dfs].

   It stops where the two part company: it runs the search, checks the invariants and
   reports the oracle, and hands back the root node together with the [trace] and [stats]
   it may have had to create. It writes NO conclusion and retires NOTHING -- which of the
   live ids the conclusion is allowed to keep is exactly what differs between a
   satisfaction answer and a bounds answer, so it belongs to the caller that writes the
   conclusion. It takes no [check] for the same reason: a satisfaction search checks one
   solution at the end, a branch-and-bound search checks every improving one as it is
   found ([record_improving]), and neither is this function's business. *)
(* [Limit_hit] with what [conclude_stopped] needs and [search_core] alone holds --
   the trace it may have created privately, and the stats with the retention database. *)
exception Interrupted of Trace.t * stats

let search_core ~(engine : Engine.t) ~(store : Store.t) ~(ctx : Justify.ctx) ?trace ?stats
    ?(order = spec_order) ?(config = default_config) () : node * Trace.t * stats =
  Engine.install_names engine;
  let entry_level = Store.level store in
  (* [?trace] exists so a caller can read back *which* rules in the emitted proof were
     D-0018 trace lines (test/unit/test_trace.ml checks each of them standalone against
     the .opb -- the one check that distinguishes a real trace from a decorative one).
     It is state this function would otherwise own privately; passing one in changes
     nothing about what is emitted. *)
  let trace = match trace with Some t -> t | None -> Trace.create () in
  if (Rup_hints.sites ()).trace then
    Trace.set_rows_of trace (fun id -> Engine.row_of engine store id);
  (* [?stats] is read back the same way [?trace] is: state this function would
     otherwise own privately, passed in so a caller can see it. Passing one changes no
     byte of what is emitted -- the counters are read by nothing inside the search. The
     root is counted HERE and nowhere else: [branch] counts the children it dispatches,
     so the one node no [branch] dispatches is this one. *)
  let stats = match stats with Some s -> s | None -> stats_create () in
  (* One retention database per solve, built from the configured policy. Installed here
     and not in [stats_create] because the policy lives on [config] and a [stats] is
     allowed to outlive a [solve]. *)
  stats.db <- Retention.create ~policy:config.retention ();
  (* And the learned units (the globals), for the same reason -- a [stats] may outlive a
     [solve], and a global from a previous search cites a constraint this one's writer
     knows nothing about.

     THE ENGINE IS NOT RESET AND CANNOT BE, and that is a stated limit rather than an
     oversight. A learned clause or PB row is registered with [Engine.add], which
     appends; there
     is no [Engine.remove], and adding one would mean rebuilding the watcher table that
     [Engine.check_attribution]'s second arm reads. So **a second [solve] on an engine a
     first [solve] has learned on is not supported**: the instances from the first search
     would still be there, propagating, and their `rup` lines would rest on constraints
     the first search's end-of-sweep already retired -- which the checker would find, a
     long way from here.

     Nothing does it. [Compile.compile] builds one engine per model and every caller in
     lib/, bin/ and test/ solves once on it; the whole suite is green with the audit on,
     which is what says so rather than this comment. If a caller ever needs to re-solve,
     it compiles again -- or [Engine] grows a truncate-to-a-mark and this comment becomes
     that function's reason for existing. *)
  stats.globals_rev <- [];
  stats.globals_fwd <- [];
  (* The id boundary [count_learned_activity] tests against. Recorded here rather
     than in [stats_create] for the same reason the database is: a [stats] may outlive a
     [solve], and the engine it is about to be pointed at is not the one it last saw. *)
  stats.first_learned_id <- Engine.next_id engine;
  stats.learned_kinds <- Bytes.empty;
  stats.lo_pruned <- Bytes.empty;
  stats.nodes <- stats.nodes + 1;
  (* The opt-in strategies' state (D-0137), per solve, and the order
     they wrap. With every one of them off this is [None] and [order] is the caller's,
     physically, so the default search is the pre-M10 code path. *)
  stats.strat <-
    (match (config.restarts, config.phase_saving, config.search) with
    | Restart.No_restarts, false, Annotated -> None
    | policy, ps, mode ->
        let n = Store.n_vars store in
        Some
          {
            st_restart = Restart.create policy;
            st_phase =
              (if ps then
                 Some
                   (Phase.create ~vars:config.phase_vars ~target:config.phase_target
                      ~redescent:config.redescent n)
               else None);
            st_activity =
              (match mode with
              | Annotated -> None
              | Activity_order | Alternate ->
                  Some (Activity.create ~vars:config.activity_vars n));
            st_guide =
              (match (config.opt, config.bnb) with
              | Guide.Off, _ | _, None -> None
              | m, Some b -> Some (Guide.create ~obj:b.b_obj.o_var m n));
            st_reuse = config.reuse_trail && mode = Activity_order;
            st_alternate = mode = Alternate;
            st_lbd = None;
          });
  (* lns2 and lns3 (D-0307, D-0320): the prefix is drawn from the annotation's variables when
     there is one. *)
  (match stats.strat with
  | Some { st_guide = Some g; _ } when Guide.structured (Guide.mode g) ->
      Guide.set_structure g
        ~cands:
          (match Ephemeron.K1.Bucket.find sequence_phases order with
          | None -> [||]
          | Some phases ->
              Array.of_list
                (List.sort_uniq Int.compare
                   (List.concat_map
                      (fun p -> Array.to_list (Array.map Var.to_int p.p_vars))
                      phases)))
  | _ -> ());
  (* D-0339's descent diagnosis (BAGUETTE_DESCENT_DIAG=1 only): fixed counts over the
     annotation's variables, every variable when there is none. *)
  if Phase.Descent.on then
    Phase.Descent.start
      ~cands:
        (match Ephemeron.K1.Bucket.find sequence_phases order with
        | None -> [||]
        | Some phases ->
            Array.of_list
              (List.sort_uniq Int.compare
                 (List.concat_map
                    (fun p -> Array.to_list (Array.map Var.to_int p.p_vars))
                    phases)));
  (* D-0309: the annotation's variables, for BAGUETTE_ACTIVITY_VARS=search and
     BAGUETTE_PHASE_VARS=unannotated (both no-ops under their default, all). *)
  (match (stats.strat, Ephemeron.K1.Bucket.find sequence_phases order) with
  | Some st, Some phases ->
      let vs =
        List.concat_map (fun p -> Array.to_list (Array.map Var.to_int p.p_vars)) phases
      in
      Option.iter (fun a -> Activity.set_search_vars a vs) st.st_activity;
      Option.iter (fun ph -> Phase.set_annotated ph vs) st.st_phase
  | _ -> ());
  let order =
    match stats.strat with
    | None -> order
    | Some st -> (
        let order =
          match (config.search, st.st_activity) with
          | Annotated, _ | _, None -> order
          | Activity_order, Some a -> activity_order a ~value:(annotated_value order)
          | Alternate, Some a ->
              let activity = activity_order a ~value:(annotated_value order) in
              alternate
                ~run:(fun () -> Restart.run st.st_restart)
                ~annotation:order
                ~activity:
                  (match st.st_phase with
                  | Some ph when Phase.activity_runs_only ph -> phased ph activity
                  | _ -> activity)
        in
        let order =
          match st.st_phase with
          | Some ph when not (config.search = Alternate && Phase.activity_runs_only ph) ->
              phased ph order
          | _ -> order
        in
        let order =
          match st.st_phase with
          | Some ph when Phase.redescent ph -> replayed ph order
          | _ -> order
        in
        match st.st_guide with
        | Some g -> guided ~node:(fun () -> stats.nodes) g order
        | None -> order)
  in
  let order = if config.test_hooks.median_values then median_values order else order in
  let result =
    try
      match probe_root engine store ctx trace stats config with
      | Some refuted -> refuted
      | None ->
          if config.cdcl then cdcl engine store ctx trace stats config order
          else dfs engine store ctx trace stats config order []
    with
    | Limit_hit ->
        report_learning stats;
        raise (Interrupted (trace, stats))
    | Baguette_proof.Deadline.Stop ->
        (* A propagator's own loop asked the clock (D-0278) and [Engine.propagate] let
           the exception through after clearing its queue: the same point as its stop
           between two runs, so the same report. *)
        stats.stopped_in_propagation <- true;
        report_learning stats;
        raise (Interrupted (trace, stats))
  in
  report_learning stats;
  Debug.check "I-S3: decision level on return equals level on entry" (fun () ->
      Store.level store = entry_level);
  (* The node-count identity (M1-T36), stated above [type stats]. A CDCL run is exempt
     ([stats_consistent]). [Unsat] means the tree was
     exhausted, so the equality must hold exactly; [Sat] means it was not, so only the
     bound does. *)
  Debug.check "M1-T36: nodes = 2 * decisions + 1 on an exhausted tree, <= it otherwise"
    (fun () ->
      stats_consistent stats
        ~exhausted:(match result with NFail _ -> true | NSat _ | NRestart _ -> false));
  (* The search-side half of the consistency oracle -- its TRACE (M2-T10, per-node
     consistency checking against a brute-force oracle under BAGUETTE_CONSISTENCY).

     [Engine.propagate] does the checking, at every fixpoint, which is every node of this
     search. What it cannot do is say how much of the tree that came to, because the
     engine does not know it is inside a search. This does, so it says so once per
     [solve], on stderr, behind the same gate.

     It matters that this line exists and is read. The whole failure mode of a brute-force
     audit is a silent skip: a scope too wide for [Debug.consistency_cap] is passed over,
     and a run that checked nothing looks exactly like a run that checked everything and
     found nothing. So the line reports SKIPS next to checks, and a reader who sees
     skipped>0 knows the verdict is partial. Nothing here fails on a skip -- a skip is a
     budget, not a bug -- but it is not allowed to be invisible.

     stderr and not the proof, not stdout: a model test compares stdout against
     test/expected/, and an audit that changed the answer would be an audit that could
     not be run over the suite it is meant to audit.

     And behind BAGUETTE_CONSISTENCY_TRACE rather than BAGUETTE_CONSISTENCY, because
     M1-T49 keeps stderr silent without --time and run_model_tests.sh enforces it per
     model: printing this whenever the oracle was on failed all 57 models for printing it.
     The oracle checks silently; this says how much it checked. See lib/core/debug.ml. *)
  if Debug.consistency_enabled && Debug.consistency_trace then (
    let nodes, checks, tuples, skipped = Oracle.oracle_stats () in
    Printf.eprintf
      "M2-T10 consistency oracle: %d fixpoints audited, %d instance-checks, %d oracle \
       tuples, %d instance-checks SKIPPED over the %d-tuple cap%s\n\
       %!"
      nodes checks tuples skipped Debug.consistency_cap
      (if skipped > 0 then
         " -- a SKIP IS NOT A PASS: raise BAGUETTE_CONSISTENCY_CAP to cover them"
       else "");
    (* And the breakdown, because the totals cannot distinguish "every declared level was
       met" from "nothing carrying an obligation was ever reached". A run whose CHECKED
       list is empty has audited nothing however many fixpoints it visited, and the second
       list is what says which families that was and at which level -- [Value] and
       [Checking] owe no support, deliberately (see lib/core/oracle.ml's header),
       so they belong on a line of their own and not in a failure. *)
    let show label rows =
      if rows = [] then Printf.eprintf "M2-T10   %s: (none)\n%!" label
      else
        Printf.eprintf "M2-T10   %s: %s\n%!" label
          (String.concat ", " (List.map (fun (n, c) -> Printf.sprintf "%s x%d" n c) rows))
    in
    show "CHECKED" (Oracle.oracle_checked_families ());
    show "no obligation at its level" (Oracle.oracle_unobliged_families ()));
  (result, trace, stats)

(* ------------------------------------------------- the end-of-search sweeps (I-X2)

   Every id the proof hands out is deleted exactly once (I-X2), and a line filed at
   level 0 is never wiped, so whoever ends the proof deletes what level 0 still holds:
   the assignment clauses (and the probe's unit clauses), the trace's level-0 lines, the
   learned constraints the retention database still holds. [solve], [optimise] and
   [conclude_stopped] each run the three sweeps, then delete what else is live except
   the one id their conclusion cites. *)

(* The assignment clauses filed at level 0 (M7-T12), and the root probe's unit clauses
   filed beside them. Every other one dies with
   the level of the node that took the decision; nothing wipes level 0, so these are
   this function's, and it is the only owner they have. Recorded newest first and
   deleted in one [del], like the trace's permanent lines below. *)
let retire_assign_clauses ctx stats =
  match stats.assign_clauses_rev with
  | [] -> ()
  | ids ->
      Writer.delete_many ctx.Justify.writer (List.rev ids);
      stats.assign_clauses_rev <- []

(* I-X2: the trace lines for prunings made at level 0 are the one class of rule this
   search emits that no [w] retires -- they are deliberately outside every branch's
   level, because a level-0 pruning outlives every branch and the checker needs it on
   both sides of a backtrack (see [Trace]'s header). Retire them once, on every path,
   before the conclusion. Doing it here rather than inside [Trace] keeps the rule "an id
   you receive is an id you delete" with the caller that owns the proof's shape. *)
let retire_trace ctx trace =
  match Trace.permanent_ids trace with
  | [] -> ()
  | ids -> Writer.delete_many ctx.Justify.writer ids

(* The learned constraints. A learned constraint is introduced at level 0
   (D-0045's addendum, [Learned.introduce]) precisely so that no backjump retires it,
   which leaves exactly one party who can. Since M2-L4 (the retention database) that
   party is [stats.db] and not this function: the sweep deletes what the database still
   HOLDS, so a constraint the policy already evicted mid-search is not deleted a second
   time here.

   Reading it off [stats_learned] -- every id ever introduced -- is the double delete,
   and it is a double delete from ONE owner, which is the shape D-0045's warning about
   two owners does not cover (D-0045 raised the restart question and found the learned
   constraints' lifetime problem). lib/core/retention.ml section 1 is the record.

   Note what is still NOT done: they are not retired at the backjump. A learned clause
   whose lifetime were a level's would be a learned clause that learned nothing.

   The citations (M2-L12) are released first. They are a statement about the SEARCH -- a
   global or a registered instance will write a [rup] resting on this constraint at the
   next node -- and there is no next node. [Retention.release_all] says this at length;
   the double-delete and not-owned guards stay on. *)
let retire_learned ctx stats =
  Retention.release_all stats.db;
  ignore (Retention.retire_all stats.db ctx)

(* The proof's end when [config.stop] fired (M6-T9): the same three I-X2 sweeps as the
   other two endings, then every id still live -- the prunings and nogoods of the levels
   the interrupted branch had open, which no [w] will now retire -- and then
   the conclusion, which cites nothing and so discharges nothing.

   The store is left at whatever level the search had reached. Nothing reads it again:
   the caller's next act is to report and exit, and [Search] already does not support a
   second solve on the same engine (see [search_core]).

   The three lines, the finish, the flush and the I-X2 audit are all
   [Writer.conclusion] (M6-T12 made that one call), so a stopped run is audited exactly
   as a finished one is.
   What it claims is [Writer.interrupted_verdict], shared with the proof that is ended
   where it stands (M6-T24). *)
let conclude_stopped ctx trace stats =
  let w = ctx.Justify.writer in
  retire_learned ctx stats;
  retire_assign_clauses ctx stats;
  retire_trace ctx trace;
  (match Writer.live_ids w with [] -> () | ids -> Writer.delete_many w ids);
  Writer.conclusion w (Writer.interrupted_verdict w)

(* Depth-first search from the store's current decision level (I-S3: the level on
   return equals the level on entry -- true here by construction, since every
   [Store.new_level] this module calls is paired with exactly one [Store.backtrack]
   before returning).

   [?order] is the branching order and defaults to [spec_order], docs/SPEC.md 3.4's
   normative first-fail/indomain_min: nothing outside the tests passes it, and the
   default is byte-for-byte the tree this module has always built. [random_order] is
   the fuzzer's (M2-T11); see the branching-order section above for what an order is
   allowed to vary.

   [engine] is shared, reusable state (its watcher table does not depend on the
   store's contents); [store] and [ctx] carry the search's actual state. [check] is
   the independent re-verification invariant I-S1 requires -- "every solution printed
   satisfies every constraint, re-checked independently ... not by trusting the
   propagators". There is deliberately no way to skip it: a caller without a real
   model-level checker at hand (M1-T10 lands before the FlatZinc [Model.t] is wired to
   the solver) still has to pass one, even if it is a small hand-written one, as the
   tests below do.

   On [Sat], the assignment is logged with `sol` and the conclusion is the bare
   `conclusion SAT` ([Writer.Sat]; the inline `conclusion SAT : <assignment>` form is
   not used, because veripb does not propagate it and the encoding's auxiliaries would
   read as false -- M1-T18's finding, see [Writer.verdict]). On [Unsat], it cites the id
   of the final, decision-free nogood. Both leave [Writer]'s audit-mode live set exactly
   as it was before the call plus that one id, which [Writer.conclusion] itself retires
   (invariant I-X2 -- see docs/PROOF-FORMAT.md section 5, "discharged by the
   conclusion"). *)
let solve ~(engine : Engine.t) ~(store : Store.t) ~(ctx : Justify.ctx)
    ~(check : assignment -> bool) ?trace ?stats ?(order = spec_order)
    ?(config = default_config) () : outcome =
  let result, trace, stats =
    try search_core ~engine ~store ~ctx ?trace ?stats ~order ~config ()
    with Interrupted (trace, stats) ->
      conclude_stopped ctx trace stats;
      raise (Stopped { best = None })
  in
  match result with
  | NSat assignment ->
      if not (check assignment) then raise (Unsound_solution assignment);
      retire_learned ctx stats;
      retire_assign_clauses ctx stats;
      retire_trace ctx trace;
      (* I-X2, and the SAT path needs it for the same reason the NFail arm below does
         (M4-T4b, int_times and its family, found this; the arithmetic family is simply
         the first thing in the tree
         to nest this deeply at level 0 on a SAT path). A level-0 pruning whose D-0013
         explanation NESTS -- a [Combine] citing a trail entry whose own explanation is a
         [Combine] -- mints intermediate [pol] ids at level 0, and no [w] retires a
         level-0 id. The audit then refuses the run with "constraint id(s) never
         deleted". Unlike the refutation arm there is no cited contradiction to spare:
         the conclusion is [Sat lits], which cites no constraint, so every live id
         goes. *)
      (match Writer.live_ids ctx.Justify.writer with
      | [] -> ()
      | ids -> Writer.delete_many ctx.Justify.writer ids);
      (* Under `--no-proof` the null writer's conclusion reads nothing (D-0161); see
         [record_improving]. *)
      let lits =
        if Writer.is_null ctx.Justify.writer then []
        else
          let bindings = List.map (fun (v, x) -> (Store.name store v, x)) assignment in
          Encoding.assignment_lits ctx.Justify.encoding bindings
      in
      Writer.conclusion ctx.Justify.writer (Writer.Sat lits);
      Sat assignment
  | NRestart _ ->
      (* The root re-enters for every restart target (D-0137 section 1). *)
      invalid_arg "Search.solve: a restart escaped the root (M10-T2)"
  | NFail (lits, cid) ->
      (match lits with
      | [] -> ()
      | _ ->
          invalid_arg
            "Search.solve: the root nogood must be decision-free -- solve must be called \
             with no ambient decisions active");
      retire_learned ctx stats;
      (* I-X2: the live set must be empty at [conclusion], and the contradiction cited
         by the conclusion is the one id that counts as discharged by it
         (docs/PROOF-FORMAT.md section 5). A root refutation's derivation leaves its
         intermediate steps behind -- they are at level 0, so no [w] retires them --
         so retire them explicitly here. Nothing references them again: the proof ends
         on the next line. *)
      retire_assign_clauses ctx stats;
      retire_trace ctx trace;
      let leftovers =
        List.filter (fun id -> id <> cid) (Writer.live_ids ctx.Justify.writer)
      in
      if leftovers <> [] then Writer.delete_many ctx.Justify.writer leftovers;
      Writer.conclusion ctx.Justify.writer (Writer.Unsat (Some cid));
      Unsat

(* --------------------------------------- optimisation: branch and bound (M5-T1/M5-T2) *)

(* What an optimisation run answers. The value is in MODEL units -- the objective
   variable's own value, which is what SPEC 2.2's output prints -- and never the
   checker's negated units, which exist only inside [optimise]. *)
type opt_outcome =
  | Opt of assignment * int (* proved optimal: the incumbent and its objective value *)
  | Opt_unsat (* the model has no solution at all *)

(* Branch and bound, and the `conclusion BOUNDS` that proves the answer optimal
   (M5-T1, and M5-T2 for the conclusion). Read [type bnb] first: the proof argument is
   there.

   The relation to [solve] is that there is almost none -- the tree, the propagation, the
   learning, the backjumping and every rule they emit are identical, and the whole of the
   difference is [config.bnb], which turns the solution node from a stopping point into a
   conflict. What is different HERE is only the conclusion, and it is different in one
   way that matters: which live id survives the I-X2 sweep.

   THE SWEEP, AND WHAT THE CONCLUSION IS ALLOWED TO KEEP. Every `soli` hands back an id
   and every one of them is this function's to delete (ARCHITECTURE section 6, I-X2), so
   they are swept here with everything else. Exactly one id is spared, and
   docs/PROOF-FORMAT.md section 5 is the rule: "A contradiction consumed by
   `conclusion UNSAT : <cid>`, and the lower-bound id in `BOUNDS`, count as discharged by
   the conclusion, since they cannot be deleted before being referenced." That is asserted
   rather than assumed -- [Writer.conclusion] forgets the id it cites, and the audit runs
   at the end of it with the live set expected empty.

   THE UPPER BOUND CARRIES NO ASSIGNMENT, deliberately. `conclusion BOUNDS <lo> : <id>
   <hi> : <assignment>` is legal and 3.0.2 accepts it, but it is the same trap M1-T18
   (the move to the Rust checker) found on `conclusion SAT : <assignment>`: the assignment
   we hold is over the MODEL variables, the .opb also carries encoding auxiliaries that
   nothing in the solver knows a value for, and an inline assignment is not propagated --
   every unmentioned variable reads as false and an honest proof is REJECTED. A solution
   logged with `soli` IS propagated, and [record_improving] has already logged this one,
   so the number alone is both sufficient and safe. *)
let optimise ~(engine : Engine.t) ~(store : Store.t) ~(ctx : Justify.ctx)
    ~(check : assignment -> bool) ~(objective : objective)
    ~(on_solution : assignment -> unit) ?trace ?stats ?(order = spec_order)
    ?(config = default_config) () : opt_outcome =
  let b =
    {
      b_obj = objective;
      b_check = check;
      b_on_solution = on_solution;
      b_best = None;
      b_soli_ids = [];
      b_floor = None;
    }
  in
  (* What a stop concludes from here on (D-0225). The floor is the DECLARED bound,
     which the .opb implies on its own. *)
  Writer.set_stop_verdict ctx.Justify.writer (fun () ->
      let page v = match objective.o_dir with Minimise -> v | Maximise -> -v in
      Writer.Floor_and_incumbent
        {
          floor =
            (match objective.o_dir with
            | Minimise -> objective.o_decl_lo
            | Maximise -> -objective.o_decl_hi);
          incumbent = Option.map (fun (_, v) -> page v) b.b_best;
        });
  let result, trace, stats =
    try
      search_core ~engine ~store ~ctx ?trace ?stats ~order
        ~config:{ config with bnb = Some b } ()
    with Interrupted (trace, stats) ->
      (* The `soli` ids are live and [conclude_stopped]'s last sweep takes them with
         everything else: nothing cites them, since NONE concludes nothing. *)
      conclude_stopped ctx trace stats;
      raise (Stopped { best = b.b_best })
  in
  retire_learned ctx stats;
  retire_assign_clauses ctx stats;
  retire_trace ctx trace;
  let sweep_all_but keep =
    match
      List.filter (fun id -> Some id <> keep) (Writer.live_ids ctx.Justify.writer)
    with
    | [] -> ()
    | ids -> Writer.delete_many ctx.Justify.writer ids
  in
  (* The root's answer, and the two shapes it can take. A nogood that still names a
     decision cannot reach here -- [solve] refuses the same thing for the same reason --
     and an [NSat] that did not come from the floor case would mean [dfs] stopped at a
     solution while optimising, which is the one thing [config.bnb] exists to prevent. *)
  let root_contradiction =
    match result with
    | NFail ([], cid) -> Some cid
    | NFail (_ :: _, _) ->
        invalid_arg
          "Search.optimise: the root nogood must be decision-free -- optimise must be \
           called with no ambient decisions active"
    | NSat _ -> None
    | NRestart _ -> invalid_arg "Search.optimise: a restart escaped the root (M10-T2)"
  in
  match (b.b_best, root_contradiction) with
  | None, Some cid ->
      (* No solution at all. `conclusion UNSAT` is NOT available here and the reason is
         not a matter of taste: 3.0.2 refuses it over a formula carrying a `min:` line --
         "'conclusion UNSAT' can only be used without an objective. Use 'conclusion
         BOUNDS INF INF' for infeasible optimization problems." -- and an optimisation
         model always carries one. So both bounds are INF, which is the honest reading
         anyway: the minimum over an empty set of solutions is +INF from either side. The
         contradiction is still cited, so I-X2 discharges exactly as it does on [solve]'s
         refutation arm. *)
      sweep_all_but (Some cid);
      Writer.conclusion ctx.Justify.writer
        (Writer.Bounds
           { lower = None; lower_id = Some cid; upper = None; upper_assignment = [] });
      Opt_unsat
  | None, None ->
      invalid_arg
        "Search.optimise: the search returned a solution but recorded no incumbent -- \
         record_improving did not run"
  | Some (asn, value), _ ->
      let lower_id =
        match (root_contradiction, b.b_floor) with
        | Some cid, _ ->
            (* Case (1) of [type bnb]: the tree was exhausted under the last improving
               constraint, so nothing better than the incumbent exists and the root
               contradiction says so. A contradiction syntactically implies every bound,
               which is what `conclusion BOUNDS <lo> : <cid>` needs of it. *)
            Some cid
        | None, (Some _ as floor) ->
            (* Case (2): the incumbent sits on the objective's declared floor, the
               improving constraint is itself unsatisfiable, and it is what implies the
               bound. No search was needed and none was done. *)
            floor
        | None, None ->
            invalid_arg
              "Search.optimise: an incumbent with neither a root contradiction nor a \
               floor constraint to establish its lower bound"
      in
      (* The checker minimises (docs: "An objective is minimised; FlatZinc maximisation
         is negated by the caller"), so a maximisation's objective value on the page is
         the negation of the model's. This is the single place that conversion happens
         and the only place [Maximise] is read outside [record_improving]. *)
      let page_value =
        match objective.o_dir with Minimise -> value | Maximise -> -value
      in
      sweep_all_but lower_id;
      Writer.conclusion ctx.Justify.writer
        (Writer.Bounds
           {
             lower = Some page_value;
             lower_id;
             upper = Some page_value;
             upper_assignment = [];
           });
      Opt (asn, value)
