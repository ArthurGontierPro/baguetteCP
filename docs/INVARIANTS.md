# Invariants

Properties that must hold after every change. If you break one, the bug is usually not
where the symptom appears — these are the things worth asserting and testing directly.

Assertions guarded by `BAGUETTE_DEBUG=1` should check as many of these as is affordable.

---

## Domains

- **I-D1** `lo <= hi` for every unfixed variable; a domain with `lo > hi` is failure and
  must have been reported as such, never stored.
- **I-D2** `lo` and `hi` are themselves in the domain — holes are never at the bounds.
  After removing a value equal to a bound, the bound must be tightened past it.
- **I-D3** A domain only ever shrinks within a decision level.

## Trail

- **I-T1** `backtrack_to l` restores every domain to exactly its state when level `l` was
  opened. Testable directly: snapshot, descend, backtrack, compare.

  **Since D-0222 ([AUTONOME], M21-memory-T3) a domain's holes are a VERSION of a log its
  successors share**, so the second half is now part of the invariant: a `Domain.t` read
  back answers exactly the set it had when it was made for as long as no trail entry older
  than it has been undone, and once one has, reading it raises `Domain.Stale_version`
  instead of answering. Before D-0222 the same sentence was "a `Domain.t` never shares
  mutable state with its successors", bought by copying the bitset per removal (98 % of
  wordpress's heap at its refusal, D-0218). Every reader of a past domain reads below a live
  cut by its own rule (a trail entry while it is on the trail, a history while
  `check_history` accepts it, a pass's snapshot within the pass, an `Element` frame through
  its history), so the refusal is never hit by a correct reader. `test_core.ml`'s
  `test_d0222_hole_log_random` drives a store beside the copying representation and checks
  every live domain, every live entry's `old`/`now`, every earlier photograph and every
  stale one (exact or refused, never wrong), and that a store never forks a log.
- **I-T2** Trail entries are strictly ordered by level; the level marks are monotone.
- **I-T3** Every trail entry has an explanation index that resolves. No orphan reasons.

## Propagation

- **I-P1** Soundness: a propagator removes only values that cannot extend to a solution of
  *its own constraint* under the current domains. Tested by brute force on small domains —
  see `test/unit/test_prop.ml`, and add every new propagator to it.
- **I-P2** Fixpoint: when `engine.propagate` returns without failure, running any
  propagator again changes nothing.
- **I-P3** Checking: with all variables fixed, a propagator reports failure iff the
  assignment violates its constraint.
- **I-P4** Every change carries an explanation. Enforced by the type — the function that
  writes a domain takes an `Explanation.t`, not an optional one. Do not add a `?reason`
  optional argument to work around this. The bulk mutator `Store.remove_interior` (D-0268:
  several interior values in one trail entry) takes one reason and a derivation PER VALUE,
  both mandatory, and `Store.removal_explanation` answers which derivation removed a value.
- **I-P6** One snapshot, every deduction (M6-T19). A pass photographs the store once (its
  snapshot) and may then apply *every* deduction that snapshot justifies before it reads
  anything again. Sound because a reason's facts are frozen at the values they had in the
  snapshot (D-0026) and a domain only shrinks within a level (I-D3): each premise still
  holds at the moment of each push, whatever earlier pushes of the same pass did.
  Staleness costs strength, never soundness — a deduction computed from older, wider
  bounds is at worst weaker than one from current bounds, already in place (`Unchanged`),
  or a conflict the live store detects on the push — and the next pass, which `propagate`
  runs until a pass changes nothing, recovers whatever was missed. The fixpoint is the
  same; only the order of trail entries, hence of proof lines, depends on it. What a pass
  MUST still read live is whatever decides the *shape* of an entry rather than its
  premises: whether a removal is interior (a hole clause) or lands on a bound
  (`removal_conclusion`). Before M6-T19 `alldiff`, `cumulative`, `gcc` and `element` restarted the
  pass after one deduction, so a Hall set confining 30 variables cost 31 snapshots and 31
  enumerations; the restart bought a one-line argument ("everything examined is current")
  that this invariant replaces with a stated one.
- **I-P7** An advisor answers for a wake it drops (M6-T20, D-0104). An instance's
  `inst_advise store v` may answer `false` -- "do not queue me for this change of `v`" -- only
  if, given that every change since its last run on a variable it names was answered `false`,
  a run now would change nothing and not fail. The engine asks it after the trigger mask and
  the veto, for wakes and for the incremental seed alike, and under `BAGUETTE_DEBUG` runs every
  dropped wake anyway and raises if it pruned or failed (`Engine.check_advise`). The default
  answers `true`. Two watched non-false literals satisfy it for a clause, and survive
  backtracking without an undo because a domain that widens cannot falsify a literal; a cached
  number (a slack) does not, which is why `pb.ml`'s survey stays.

  **The counting rows (D-0346, BAGUETTE_PB_WAKE=count) hold it through their keys** (D-0357):
  the engine declines without asking an entry that fails no key, so no key may sit below the
  truth, every term non-false over the current domains counted. A count left low by a pop
  (sound for an ask's answer, never for this decline) was the hole D-0357 closed: a seed's
  walk spans two levels after `Search.branch_assign`, and a backjump between them kept the
  walk's counts low because their undo was tagged with the walk's start. The undo is tagged
  with the last trail position a count read since then (`pb.ml` "THE UNDO", (iv)), and
  `test_pb.ml`'s `test_count_two_levels` and the two-level draw of `test_count_random` fail
  without it.

  **Since D-0360 every counting row's records are in ONE log**, and the undo starts at the lowest
  tag whose trail position was popped since it was logged, which its MARK tells (the entry at that
  position when the tag was first logged): the low water alone does not, since every position the
  previous call pushed lies at or above it, popped or not, and undoing the records of positions
  still on the trail left counts above the truth (the first version did; `test_count_random` failed
  at once). Each row's records are
  undone newest first, within its epoch, so the keys are those of the per-row logs.
  `test_count_shared` drives three rows over one store and fails without the marks.

  **Since D-0363 the engine declines a unit cell's ask itself** (`Propagator.unit_decline`, a
  counting row's cell of one term, its cut and count read off its key): from the counting table
  by slot and the key array, exactly when the row's own ask would have declined without turning
  the row to a watch, writing the same count, key and record, so each such decline is one the
  argument above already covers. `test_pb.ml`'s `test_unit_ask` replays the random draws with
  and without it and fails on any difference of answers, numbers or keys (a dropped `cmx` test
  or a dropped hybrid test is caught), and `test_unit_slot_reuse` fails if a record of a removed
  row reaches the next row of its slot.

## Proof

- **I-X1** Every emitted rule is accepted by VeriPB. Non-negotiable; it is the product.
- **I-X2** Constraint ids are deleted exactly once. Checked at `conclusion` time under
  `BAGUETTE_PROOF_AUDIT=1`: the live set must be empty. A proof ended where it stands
  (`Writer.conclude_interrupted`, M6-T24) is exempt: the ids of the interrupted branch stay
  live, which the checker accepts. A clean stop is not exempt.
  **The audit cannot witness a double delete** — a second `forget` is a no-op, so the live
  set is empty either way, and the checker is the first thing that complains, a long way
  from the mistake. The guard that *can* see it is `Retention.retire` plus
  `Writer.wipe_level`'s refusal of level 0 (M2-L4, D-0051): single ownership is enforced
  rather than audited.
- **I-X3** Proof state mirrors solver state: a reason that has been deleted from the proof
  is not referenced by any live trail entry.
- **I-X4** The proof is append-only and never rewound. Backtracking in the solver becomes
  *deletion* rules in the proof, not truncation of the file.
- **I-X5** The `.opb` is written before any `.pbp` rule references it, and its constraint
  count matches the `f` line.

- **I-X6** A `Deferred` explanation's thunk closes over a **snapshot** and never reads live
  store state. Forcing it later must render the derivation as of the moment the pruning
  was made, not as of now. This is what makes D-0018's lazy trace sound: the trace is
  written when a branch fails, by which time the store has moved on.

  **The two halves now have different standing (M2-T8).** On the *reason* half it is
  discharged **by the type**: `Reason.t` is a list of frozen facts and `Reason.lits` takes
  no store, so a reason cannot read live state even by mistake. On the *justification*
  half it is still discipline, not type — a thunk can still close over the wrong thing,
  and M2-T8 measured what that costs: moving a per-term snapshot inside the justification
  thunk kills four binaries with a **stack overflow** rather than a wrong answer, because
  at force time the pruning's own entry supports the bound and the derivation cites
  itself. A crash is not a check; two tests now catch it and they are the only ones that do.

  **`explain_cross_conflict` is settled, and the sentence that used to stand here was
  wrong.** I wrote on 2026-09-17 that it "violated I-X6 until M1-T13 and still does", and
  that the blind spot was open. It does not: M1-T13 hoisted the `lo_rests_on`/`hi_rests_on`
  lookup out of the thunk and it never went back, so the thunk closed over nothing live.
  What *was* true is narrower and was worth fixing — `store` remained in scope one line
  above a thunk that must not read it, so the discipline was one careless edit from being
  undone. It is structural now: the lookup is a separate `opposite_rests_on` at the push
  site and the function takes `~opposite` and **no store at all**, so re-breaking it
  requires changing a signature. Same move `Reason.lits` makes on the reason half.

  Two facts to keep attached, because together they explain why nothing could see the
  original break. **The cross-row path is unreachable from any `.fzn`**:
  `compile.ml`'s `normalise_terms` merges duplicate coefficients before both the `.opb`
  row and `Linear.make`, so `int_lin_le([2,-1],[d,d],-4)` arrives as `d <= -4` and is
  solved with zero `pol` and zero `rup` lines (measured). The path is reachable only by
  calling `Linear.make` directly, as `test_matrix.ml` does — which is why no test *model*
  can cover it, and why one was deliberately not added. And **search forces a conflict
  explanation immediately**, so even on that route the store has not moved. One test now
  fires on a wrong *answer* rather than a crash (`test_prop.ml`), and it is the only thing
  in the suite that does.

  So the remaining I-X6 exposure is the **general** one, not this function: any future
  thunk can still close over the store, and on the justification half nothing but
  discipline stops it. That is what M2-T3 should be careful of.

  **The reason half is deferred again since M7-T27 (a), D-0124 -- through a HISTORY, not
  the store.** `Reason.t` has a `Later` arm whose function reads a `Store.history`: the
  trail cut at the pruning's own position, and nothing at or past it. That is a snapshot
  by I-T1 rather than by copying (every position below a live entry holds the same
  physical record it held at the push), and `Store.check_history` refuses, by a physical
  witness, to answer once the trail has been unwound below the cut. So "a reason cannot
  read live state even by mistake" now reads: a reason cannot read anything the history
  does not hold, and the history holds the past only. What is still discipline is the
  producer: `Linear.justified_at` takes a `Store.history` and no store, the same
  signature move `explain_cross_conflict ~opposite` makes. Three tests in `test_prop.ml`
  (`test_d0124_*`) catch a reason citing a later bound, a reason read after its history
  is gone, and a wrong emptiness flag. D-0124 says why the memory made this worth it.

  **Element is the second producer, since M20-pernode-T2 (D-0214), and for time, not
  memory.** A pruning records a FRAME -- the domains it read (versions that read as they were while the history is live, I-T1 since D-0222),
  and the history -- and builds both halves from it when asked. The readers a frame
  needs beyond D-0124's (`remover` before the cut, the level of a position below it, an
  entry's arena explanation) take the history and no store. `test_d0214_*` checks that
  the reason and the derivation read later are the ones read at once, after the bounds
  moved, and that the reason refuses once unwound.

- **I-X7** What `conclusion UNSAT` cites is a line the checker has itself established is a
  contradiction. Since D-0131 (M8-bits-encoding-T5) that line is always an explicitly
  derived empty clause, `rup >= 1` over the root's trace (D-0022's shape); the `pol` chain
  closing at `0 >= k` (D-0013) and `Search.rests_on_a_clause`, which told the two apart,
  are gone. A propagator's reason is never cited as a contradiction on the propagator's
  word.

- **I-X8** No row is committed to the `.opb` whose arithmetic wrapped.
  `Encoding.add_int_lin_le` and `add_int_lin_ne` check, in overflow-checked arithmetic,
  that every integer they and `Opb` will derive from the row is representable, and
  **raise** rather than wrap or decline — D-0029: there is no "decline" available for an
  artefact that must exist. `lib/flatzinc/compile.ml`'s cap keeps this unreachable for any
  model the CLI accepts; the guard is what makes "Compile is the only door" a property of
  the code rather than of who happens to call it. It does **not** cover a hand-built
  `Opb.constr` passed to `add_constraint`, nor the pure `expand_*` forms, which stay
  unguarded **deliberately** so that `test_prop.ml` can go on demonstrating the D-0029
  defect on the expansion itself. Inspecting an expansion is not writing a file.

- **I-X9** An explanation justifies the bound as **recorded on the trail**, not the bound
  the propagator asked for. `Domain.set_lo`/`set_hi` settle past holes to re-establish
  I-D2, so a recorded bound can be strictly stronger than what the reason derives; the
  reasons of the holes the settle walked over are part of the justification and are cited
  with it. Violating this produced M1-T44: a correct UNSAT whose chain fell exactly one
  unit short. See D-0035.

  **Scope, narrowed 2026-09-16 (M1-T50).** This holds where an explanation is *emitted as
  a `pol`* at all. A bound resting on a **decision** is a deliberate exception: a decision
  has no constraint id and structurally cannot have one (D-0009), so `Snap_assume` weakens
  the term out of the row and derives something strictly weaker than the trail records.
  Such a bound is justified by its **trace line**, not by a `pol`. Harmless today because a
  `Combine` is emitted only at a root conflict, where no decision is in force — but
  D-0018 point 2's per-push `pol` path and M2-T3 both reach it. See D-0037.

- **I-P5** *(merged into I-P4 by M2-T8 — kept for its history, which is the reason the
  merge was worth doing.)* Every bound move carries the **facts** its trace line negates,
  as I-P4 makes every change carry an *explanation*. A propagator that pruned through a
  factless mutator wrote a D-0018 trace line with an empty reason — an unconditional claim
  — and on a satisfiable model such a line is not merely unprovable, it is **false**.
  `int_ne` violated this from M1-T9 until M1-T17 by pruning through `Store.remove`, and
  M1-T57 was the same shape again in a different guise.

  Since M2-T8 there is **one** obligation, not two that can drift apart: every mutator
  takes a single `Reason.justified`, which pairs the reason with the justification, and
  `set_lo_with_facts` / `set_hi_with_facts` / `remove_with_facts` / `no_facts` are gone.
  A caller with genuinely no facts writes `Reason.none` and is **seen** doing it, which is
  the property the separate `~facts` argument could never enforce.

## Search

- **I-S1** Every solution printed satisfies every constraint — re-checked independently by
  `Model.check_assignment`, not by trusting the propagators.
- **I-S2** The search is complete: `=====UNSATISFIABLE=====` is only printed after the
  space is exhausted, and the proof must independently establish it.
- **I-S3** Decision level on return from search equals the level on entry.

- **I-T4** Every trail entry names the propagator instance that made it, in `entry.prop`,
  or `no_prop` where no propagator did (a decision, or a root-level declaration). The
  naming instance must also **watch** the variable the entry changed. `Store.apply` stamps
  the field from a slot the engine sets around each `run`, so no mutator takes an id and a
  propagator has nothing to get wrong; `Engine.check_attribution` reads it back and raises
  `Mis_attributed` on a mismatch. **It is on always, not under `BAGUETTE_DEBUG`** — M2-T3
  resolves an entry's reason constraint through this field, so a wrong id is a wrong
  learned clause, and an id that is threaded but never read is decoration. The cost is one
  hashtable lookup per new entry, the same one `watchers_of_new_entries` already makes.

  The "watches the variable it changed" half is the part that catches a *plausible* wrong
  id rather than an obviously wrong one, and it is checked rather than sealed: the mutators
  make a wrong id unreachable, but `Store.with_running` is public and must stay so, so that
  route is guarded by the check. Two tests perform the break — `Steals_credit` re-enters
  `with_running` with another instance's id, and `Under_declared` has `vars` under-report
  so the propagator prunes a variable it never declared. Measured: stamping
  `current_prop + 1` reddens 121 unit checks, kills 7 binaries and fails 30 of 34 models;
  dropping the bracket reddens 123 and fails all 34.

- **I-X10** Every trace line a propagator emits is RUP against the `.opb` plus the lines
  already on the page, and the reason is a property of **this propagator set**, not of the
  order encoding: every M1 pruning follows from a **single model constraint**, whose rows
  unit-propagate the claim once the facts on the line's own tail are assumed. Holds by
  enumeration over the whole set — `Linear`, `Lin_eq`, `Int_le`, `Int_lt`, `Int_eq` (one
  `int_lin_le` row each), `Ne` (`int_lin_ne`'s two big-M rows, the `_neN` selector filled
  in by the checker's own unit propagation), `Bool2int` and `Bool_clause` (channelling and
  clause rows). Within that set `Ne` is also the **only** family that punches a hole
  (`Store.remove`; `remove_with_facts` was folded into it by M2-T8). The families added
  since that punch holes (`alldiff`, `gcc`, `element` through its view, `reif_lin_eq`,
  `regular`, `table`, `member`, `inverse`, `circuit`) are classified one by one in
  `test/unit/test_trace.ml`'s I-X10 table. `Domain.settle` only walks bounds past holes
  that already exist; and no
  function in `lib/` builds a declared domain with gaps: `compile.ml` gives the store a set
  domain's hull and one `Ne` per hole (D-0072), and `Domain.of_list`, which had no `lib`
  caller, moved to the test helper `test/unit/domain_helper.ml` (M22-review-T5).

  A propagator that counts **several** constraints (Hall intervals over n disequalities),
  or rests on a structure the `.opb` does not carry (Régin's matching, `element`'s value
  set, a product), breaks this. **It breaks it by a bound move as readily as by a hole**,
  so an invariant phrased about holes would not see the first violator coming — that
  phrasing was the orchestrator's, and it was wrong. Measured against 3.0.2 on a
  satisfiable four-variable Hall scene (`x, y, w ∈ 2..4` saturate `{2,3,4}`, `z ∈ 2..5`):
  the Hall **bound move** `rup +1 z_ge_5 >= 1` is **refused**, and so is Régin's hole
  `rup +1 ~z_ge_3 +1 z_ge_4 >= 1`, while an `int_ne` line on the same `.opb` is accepted.
  Both pruned values are genuinely entailed — restricting `z` to `2..4`, and pinning
  `z = 3`, each make the model UNSAT — so these are true claims the checker will not take.
  Such a propagator must derive its pruning explicitly (`pol`/`ia`) **before** its trace
  line, so the line is RUP in sequence (D-0039's move, one step further), or else force
  the direct encoding (D-0019 point 3). **Adding a propagator family without classifying
  it against this invariant is the event I-X10 exists to make visible** — see D-0040 and
  the closure gate in `test/unit/test_trace.ml`.

  **The bits arm (M8-bits-encoding-T2, D-0132) is a second stated exception**, by row
  rather than by family: a `Linear` pruning or conflict whose row has a term on the bits
  encoding is not RUP at any width (D-0127, measured), so `Trace` writes its derivation
  ahead as one `pol` deriving exactly the trace clause, pinned by `ia`, and the `rup` of
  that clause is not written separately (the `ia` is the line) unless the claim settled
  past a hole. A row with no bits term is untouched. The rule is decided per entry from the
  reason's scope (`Trace.bits_arm`), never by the propagator. **Since D-0270** a row that
  also holds an order term wider than a Boolean keeps a declared order term's rungs in the
  `pol` (no bound line) and cites one bridge half per order fact, written at its first
  citation, never the pair; the pin is still the `ia`, except for a [Resolve], whose parts
  are pinned together by the `rup` of the clause.

  *Status, in I-S4's register*: the enumeration and both Hall measurements are **measured**.
  That the enumeration stays complete as propagators are added is **argued**, and the
  closure gate is what converts it into a check.

- **I-X11** A learned constraint stays on the page while a line not yet written may rest on
  it (D-0257). Its `del` is written only when no such line remains: the trace line of a trail
  entry its instance pushed (lazy, written at the next conflict), the conflict being analysed
  (whose row the PB path resolves), or a line the search will write from it itself, such as
  the CDCL loop's assertion of the UIP from the clause just learned. A line already written
  needs nothing: VeriPB keeps a derived constraint whatever happens to its premises.
  `Retention.reduce` enforces it with three locks (`locked_instances`' two, and `hold` for
  the third), and BAGUETTE_DEBUG rechecks it twice: at the `del`, without the shortcuts the
  locks take (`Retention.check_no_consumer`), and at the CDCL loop's direct assertion, which
  raises if the clause it rests on is no longer held. It is I-X3 seen from the deletion
  rather than from the trail: I-X3 says a deleted reason is cited by no live entry, I-X11
  says the deletion waits for entries that do not exist yet. **Measured**: before D-0257 the
  CDCL loop evicted the clause it had just learned (its instance had not propagated, so no
  lock saw it), asserted from the clause directly, and VeriPB refused that line on costas14
  and on 7 of the 268 test models under an eviction at every learned constraint.
  **Argued** for the default search: [dfs] pushes nothing from a learned constraint except
  through its own instance, so locks 1 and 2 cover it; D-0257 also measured it.

- **I-X12** A replayed trail entry (D-0336, `BAGUETTE_TRAIL_SAVE`, off by default) is pushed only
  when every fact of its reason holds in the store, and its trace line rests on the line the
  entry's FIRST push wrote, which the backjump kept instead of deleting. That kept line has
  exactly one owner at every moment: its level until the backjump, the saved segment from
  there (`Writer.retag` to level 0, which no wipe reaches) until the entry is replayed, then
  the level it is replayed at (retagged there, wiped with the new entry), or a deletion by
  the segment when it is discarded unreplayed. It is I-X3 for a line the solver keeps across
  a backjump: no line a live entry rests on is deleted, and none is deleted twice (I-X2).
  BAGUETTE_DEBUG checks it at the save (each kept id live, tagged at its entry's level), at
  the replay (each kept id still the segment's; the facts of an item the walk does not check
  hold all the same) and at the discard (each id the segment's); the I-X2 audit at the
  conclusion sees a kept line deleted twice or never. **Measured** on the unit lane
  `test_trail_save` (50 runs, every proof VERIFIED, every id deleted) and the free-search
  model tests with the switch on, under BAGUETTE_DEBUG too.

- **I-S4** A trace line that cites a hole is supported only while that hole's own line is
  live, so **the cited line must outlive the citing line**. Since M1-T57 a settle line is
  RUP against the `.opb` *plus* earlier trace lines rather than standalone (D-0039,
  PROOF-FORMAT §4), which makes deletion order load-bearing where it previously was not.
  It holds today by the level discipline rather than by a check: a settle at level `l` can
  only cite holes punched at levels `<= l`, because a deeper hole does not exist yet when
  it runs; and `w l` retires levels `>= l`, so the cited line is never retired before the
  citing one. **Argued from the level discipline, not exhaustively measured** — and worth
  re-checking when M2-T3's learned clauses start citing lines across levels, which is
  exactly the case the argument above does not cover.

## The meta-invariant

**I-M1** A failing test is information. The expected outputs in `test/expected/` and the
model files in `test/models/` are ground truth; they are changed only when the *spec*
changes, and that change goes through `docs/DECISIONS.md`.
