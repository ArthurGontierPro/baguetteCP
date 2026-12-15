(* pb_analysis.ml: PSEUDO-BOOLEAN conflict analysis -- eliminate the pivot by linear
   combination and reduction, with 1UIP clause learning (lib/core/learn.ml, M2-L3) as the
   fallback (M2-L6).

   Consistency level: none -- this is not a propagator. Governing records:
   docs/DECISIONS.md D-0044 (the learned object is a PB inequality with the clause as
   its degree-1 case, and the reduction rule is a swappable component) and its 2026-09-18
   amendment (the cut is a second swappable axis, and a guarantee of one rule is not a
   property of the type); docs/INVARIANTS.md I-X6 (an explanation reads a frozen
   snapshot, never live domains), I-X8 / D-0029 (coefficient growth past the cap raises
   [Checked.Overflow], never wraps), I-S4 (a cited line must outlive the line citing
   it).

   ---------------------------------------------------------------------------
   What this does that lib/core/learn.ml cannot
   ---------------------------------------------------------------------------

   Clause learning resolves the IMPLICATION GRAPH: nodes are bound facts, and what comes
   out is a clause, the negation of a conjunction. That is sound and it is what a SAT
   solver does, but it throws away the arithmetic. A row like [3x + 3y + z >= 5] enters
   conflict analysis as "these bounds are inconsistent" and leaves as a disjunction of
   negated bounds, which is a much weaker statement than the row itself.

   This module resolves the ROWS. The conflicting constraint and every reason are taken as
   the pseudo-Boolean inequalities the .opb literally contains ([Propagator.pb_row], which
   exists for this and nothing else), and the pivot is eliminated by

       C' = 1 * C  +  a * reduce(R)

   where [a] is the pivot's coefficient in [C] and [reduce] is the reduction component of
   lib/core/reduce.ml (M2-L5), which weakens and divides [R] so that the pivot's
   coefficient in it is 1 and the addition cancels the pivot exactly. What comes out is
   a general PB inequality, and that is the whole justification for this module: it can
   be STRICTLY STRONGER than the clause the same conflict yields -- see "Where the PB row
   has a linear reading and the clause has none" below.

   ---------------------------------------------------------------------------
   Koops et al. (CP 2025), sections 5 and 6 -- what was taken from them
   ---------------------------------------------------------------------------

   READ, at https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CP.2025.21 (LIPIcs
   vol. 340, "Practically Feasible Proof Logging for Pseudo-Boolean Optimization"). Three
   things from it bear on the emission path here, and one of them turned out to be a
   checker-side fact rather than an emitter-side obligation:

     - MERGING ADJACENT WEAKENING STEPS is section 5.4 point 2, and it is CakePB's
       optimisation, not ours: "CakePB now makes a syntactic simplification pass on pol
       lines, where adjacent literal weakening steps are merged into a single simultaneous
       step internally, and adjacent additions of literal axioms (possibly multiplied by
       constants) are also merged." The consequence for an emitter is that the weakening
       axioms of one reduction should be written ADJACENTLY on one [pol] line, which is
       exactly the shape [Explanation.Weaken] already has -- one summand carrying the
       whole list -- so M2-L5's [derivation] needed no change. Recorded because the
       obvious alternative (one [pol] per weakened literal) is the shape that would defeat
       the checker's pass, and nothing else in the tree says not to write it.
     - PARTIAL WEAKENING BEFORE A NON-NORMALISED DIVISION is section 3's MIR machinery:
       the paper weakens on a set [P] by "add[ing] literal axioms to reduce the
       coefficients to the largest multiple of the divisor d" rather than removing the
       literal outright, and its worked [pol] is `pol 29 ~x1 + 3 d` -- literal axioms,
       then a division, on one line. Our [Reduce] rules both weaken a literal AWAY
       entirely. Partial weakening is strictly stronger and would be a THIRD reduction in
       lib/core/reduce.ml's [reductions] rather than a change here: it is the same
       [Combine ([Term (1, e); Weaken ws], d)] shape with a smaller [ws] coefficient. Not
       taken in this row -- M2-L5 owns that list and a new rule owes its own
       postcondition and its own tests -- and left written down here because it is the
       cheapest strength still on the table. See "What is left" at the foot of this file.
     - ANNOTATED RUP for constraints simplified by units (section 5.2) is why the fallback
       path's single [rup] is not a compromise: RoundingSat does the same thing for the
       same reason, having measured that the explicit cutting-planes alternative "causes
       performance issues during proof checking" and "would require ... a quadratic number
       of steps overall".

   ---------------------------------------------------------------------------
   The stopping criterion is SLACK-BASED, and that is not a detail
   ---------------------------------------------------------------------------

   Learning the first ASSERTIVE constraint gives the highest backjump in a SAT solver.
   Le Berre et al. (arXiv 2107.13085) show there is NO SUCH GUARANTEE for PB constraints,
   because a PB constraint propagates by slack rather than by "all but one literal
   falsified". So an assertive constraint is not a sufficient stop condition, and -- the
   part that bites -- a derived row carrying SEVERAL conflict-level literals can still be
   perfectly good and must be ACCEPTED rather than resolved away.

   [assertive_slack] below is therefore stated in slack and counts nothing. It stops when
   the row conflicts or propagates under the assignment WITH THE CONFLICT LEVEL UNDONE,
   which is a question about coefficients and degrees; the number of conflict-level
   literals never enters it. The implication-graph cut of lib/core/analysis.ml (M2-L2)
   deliberately scoped its 1UIP assertion to
   [Analysis.one_uip]'s own [postcondition] and left [Analysis.conflict_side] accepting
   two conflict-level literals precisely so that this row would not have to re-generalise
   it. It has not been re-generalised: [Analysis.one_uip] is untouched and its
   postcondition is still its own.

   Under BAGUETTE_PB_ONLY the integer loop reads the same slack THROUGH THE LADDER, as
   the learned row's propagator does (D-0341, "THE STOP, READ THROUGH THE LADDER" below);
   [assertive_slack] here, which the list loop and the analysis beside the clause use,
   still reads a literal at a time.

   [first_resolution] is the second criterion, and it is here for the reason a second
   implementation always is -- a component with one instance is a constant wearing a
   record. It stops after exactly one elimination, guarantees nothing about levels, and
   says so.

   ---------------------------------------------------------------------------
   [falsified] is frozen AT THE PROPAGATION, and this is the I-X6 obligation
   ---------------------------------------------------------------------------

   lib/core/reduce.ml reads no store on purpose and says whose job this is: "The caller
   (M2-L6) owns freezing that predicate; this module cannot un-freeze it." Here is the
   discharge, and it is not the obvious one.

   The obvious predicate is "falsified under the assignment as it stands at the conflict".
   That is WRONG for a reduction, and wrong in a way that would have shown up as a
   100% fallback rate rather than as an unsound proof. A reason row [R] propagated its
   pivot at trail position [at]; [Reduce]'s postcondition demands that the reduced row
   have slack EXACTLY ZERO, and that holds for the assignment as of [at], not as of the
   conflict. By the conflict, strictly more literals of [R] are falsified, the slack sum
   is smaller, and [Reduce.conflicting_invariant]'s [slack = 0] clause simply fails -- so
   every reduction would be rejected by its own postcondition and every conflict would
   fall back.

   So [bounds_before] reconstructs each variable's domain as of just before [at], out of
   the trail entries' own [old]/[now] pair, and [falsified_before] answers from that. The
   store is read, but only for values the trail already fixes; nothing here can see a
   domain the propagation did not see. That is I-X6 on this half.

   [falsified_before] answers from the variable's bound history in O(log moves), with
   the same answers, and [bounds_before] stays as the specification it is checked against
   under [BAGUETTE_DEBUG]. Still never a live read. The scan it replaced was a downward
   walk of the trail per literal query, four to five queries per term per elimination
   (M11-complexity-T4, D-0144: learning and PB analysis without their quadratic
   lists).

   ---------------------------------------------------------------------------
   Where the PB row has a linear reading and the clause has none (D-0044's fork, from
   the other side)
   ---------------------------------------------------------------------------

   A PB row resolved from model rows can often be read back as an integer linear row
   ([Learned.to_linear_row] accepts it) over a conflict whose 1UIP clause has no such
   reading. The reason is uniformity. [Encoding.linear_terms_int_lin_le] gives every rung
   of a variable's ladder the SAME coefficient, so a model row's expansion is
   ladder-UNIFORM; a positive linear combination of ladder-uniform rows is
   ladder-uniform; and [Reduce.round_to_one] keeps a non-falsified literal exactly when
   its coefficient is divisible by the divisor, at [a / d] -- so a uniform run survives a
   division as a uniform run. A clause, by contrast, names single thresholds, and
   [to_linear_row] returns [None] on a threshold strictly INSIDE an integer variable's
   ladder (D-0044's amendment, lib/core/learned.ml's header).

   "Can often" is not "always": the falsified literals kept by a reduction are an
   arbitrary subset of a ladder and break uniformity at once. So this is not a theorem
   and is not claimed as one -- it is a possibility the clause path does not have, and
   [Search.n_pb_converts] (`pb-convert` in `--stats`) measures how often it is realised
   rather than asserting that it is. Since M2-L13 the answer steers nothing: every
   learned row propagates through lib/core/prop/pb.ml whether or not it converts.

   The clause side, measured 2026-09-18 (M2-L4) by solving every model in test/models/
   with `--stats` and summing the `learned` and `convertible` lines: **13 of 88** learned
   clauses convert, concentrated in the Boolean models. That is why clause learning
   (M2-L3) first took fork (ii) of D-0044's amendment and kept its clauses proof-only,
   until M2-L13 gave every learned row a propagator. The denominator was 86 here until
   M2-L4 re-ran it, stale by `ladder_lift_unsat`'s two clauses, neither of which
   converts; the numerator was and is right. Stated because the correction is the same
   shape as the two M2-L11 made below: a figure copied forward across a task that added
   a model.

   ---------------------------------------------------------------------------
   I-S4 for a [pol]: a PB derivation cites only lines that outlive it
   ---------------------------------------------------------------------------

   A derivation built here cites model rows and level-0 bridge rows and nothing else, so
   every line it cites outlives the line citing it (I-S4). lib/core/learn.ml's header
   discharges I-S4's "outlives" half for its own [rup] by observing that a [rup] names no
   id, and then hands the question here: "A [pol] citing a hole line across levels WOULD
   be a violation, and the reduction steps of PB conflict analysis (M2-L6) are the first
   thing that could write one."

   They do not write one, and the reason is structural rather than lucky. Every leaf of a
   derivation this module builds is an [Explanation.Model_row] carrying a
   [Propagator.pb_row]'s [r_cid] -- a row of the .opb, introduced before the proof's first
   decision and retired by nothing. The only other summand is [Explanation.Weaken], which
   is literal axioms and names no id at all. No hole line, no trace line, no
   conflict-level id is ever cited. [cited_ids] returns the set so a test can assert it
   rather than a reader having to take this paragraph's word for it, and [Search] checks
   it under [Debug].

   The bits encoding adds ONE kind of leaf, and it keeps the discharge: a row with a bits
   term is instantiated through its atoms' bridges and its bound rows (lib/core/ladder.ml,
   "The bits arm"; M8-bits-encoding, D-0153). The bound rows are .opb rows. A bridge is a
   `red` line, minted by [Encoding.ensure_atom] at LEVEL 0 and never deleted before the
   conclusion (D-0132 section 2.8, the bits encoding for [Linear]) -- so it, too, is
   deleted by no backjump ([Writer.wipe_level], which imitates the `w` command VeriPB
   3.0 lacks, deletes only ids tagged at the levels it undoes), and outlives every line
   that cites it. Still no hole line, trace line or conflict-level id.

   ---------------------------------------------------------------------------
   The integer propagator is STRONGER than PB propagation on the same row, and the
   ladder lift that answers it
   ---------------------------------------------------------------------------

   Measured while building this module (M2-L6), and not anticipated by D-0044. The answer
   is the ladder lift of lib/core/ladder.ml (M2-L11).

   [Reduce]'s postcondition requires that the reason row PROPAGATED the pivot, i.e. that
   its slack under the assignment at the propagation was below the pivot's coefficient.
   For a model row expanded over an order encoding, that is often false even though the
   integer propagator legitimately made the pruning. Worked case, and it is not exotic --
   it is [int_lin_le] doing its ordinary job:

     3a + 2b <= 14,  a, b declared 0..4,  and lo(b) = 4 already established.

   [Linear] deduces a <= 2, correctly. The row's PB form is

     3~[a>=1] + 3~[a>=2] + 3~[a>=3] + 3~[a>=4] + 2~[b>=1] + ... + 2~[b>=4] >= 6

   and with b at 4 every [b] term is falsified, leaving slack (3+3+3+3) - 6 = 6. The
   pivot ~[a>=3] has coefficient 3, and 3 > 6 is false: the row ALONE does not
   PB-propagate it. It cannot -- the fact that ~[a>=3] entails ~[a>=4] lives in the
   LADDER constraints, which are separate rows of the .opb (D-0028, docs/PROOF-FORMAT.md
   section 3), and a single row knows nothing about them.

   So [Postcondition_failed] is not a defect in [Reduce] and not a defect in
   [bounds_before]. It is the honest report that the reason for this pruning is the model
   row PLUS a ladder chain, which is exactly what [Linear] already builds as an
   [Explanation] ([Order_reason.weaken_declared]; D-0010, a bound fact is a chain of
   order literals). M2-L11 gives the same chain to THIS module as a row --
   lib/core/ladder.ml -- and [step] below retries the reduction on the lifted row when
   the bare one fails.

   Where the PB path does succeed without any of that -- test/models/backjump_lineq_unsat
   .fzn, 3 of 3 conflicts, no fallback -- it is because the prunings there are at ladder
   ENDS, where the row's own slack is tight enough to propagate without the ladder's help.

   TWO CORRECTIONS TO M2-L6'S OWN NUMBERS, both found by M2-L11 and both worth having in
   front of whoever reads this section next.

     1. [Postcondition_failed] is NOT "the dominant non-[No_row] fallback", which is what
        this heading used to say. Counted over the 38 models on 2026-09-18: of 50
        fallbacks, [No_pivot] is 26, [No_row] is 21 (int_ne 12, bool_clause 3,
        array_bool_or 3, array_bool_and 2, bool_not 1, bool_eq 1) and
        [Postcondition_failed] is 2. The scene the paragraph above describes is real and
        the reasoning about it is right; it is simply not where the traffic is. The
        traffic is conflicts whose conflict-level literals all rest on DECISIONS, which
        nothing can resolve away.
     2. "every learned row is the empty contradiction, 36 of 36" does not hold either. See
        [Search.n_pb_nondegenerate]: it is 26 of 36 NON-degenerate, and the degenerate
        ones are the int_lin_eq family alone.

   ---------------------------------------------------------------------------
   The fallback is permanent, and it is most of the traffic
   ---------------------------------------------------------------------------

   D-0044 records that the clause path is permanent and not transitional, because the
   other solvers that learn linear constraints (IntSat, HaifaCSP, Pumpkin's LLG) all need
   the same fallback. [fallback] below is the reason why, enumerated, and every
   constructor is a measured outcome rather than an error. The most frequent are
   [No_pivot] and [No_row] (26 and 21 of 50 in the count above):

     - [No_pivot]: no falsified conflict-level literal established by a propagation is
       left; what remains rests on DECISIONS, which nothing can resolve away.
     - [No_row]: [Ne], [Bool_clause] and [Bool2int] expose no PB row, because a
       disequality is a pair of big-M rows and a clause propagator is not a single
       inequality either. Any conflict whose conflicting constraint or whose first
       resolvable reason is one of those falls back immediately.
     - [Not_conflicting] is the condition D-0044 names in its own sentence. With
       [division] or [round_to_one] it should not fire -- both reduce to slack zero, and
       adding a slack-zero row to a conflicting one keeps it conflicting -- so a
       non-trivial count here is evidence about a NEW reduction (saturation was one, task
       M2-L7, closed unbuilt) and not about this loop. It is checked every step
       regardless, because "should not fire" is exactly the kind of claim that stops being
       true when the component it rests on is swapped.
     - [Overflow] is I-X8 / D-0029. Coefficients multiply here and nowhere else in the
       solver, so this is where growth past [Checked]'s cap is met. It RAISES inside
       [Learned.combine] and is caught here, which is the only place it may be caught:
       the answer to overflow is to learn a clause instead, never to wrap and never to
       abandon the solve.
     - [Pivot_not_in_reason] is an attribution or encoding mismatch and is the one arm
       that indicates a defect somewhere else. It is a fallback rather than a raise
       because a wrong learned constraint is a soundness bug and a missing one is not.

   ---------------------------------------------------------------------------
   One pass per row (D-0315)
   ---------------------------------------------------------------------------

   The loop used to read the row it holds four times per elimination: the conflict check
   after the combination, the criterion's slack, its propagation test and the pivot
   choice, each asking every literal for the trail position that falsified it through a
   hash table keyed by the literal. On rows over wide order-encoded variables (a term is
   one literal per value of its variable) that was a quarter of the analysis's time, most
   of it spent in analyses that then fell back.

   Under [assertive_slack] the loop now reads a row ONCE ([scan]), and the read asks only
   what the three answers depend on, which is the literals falsified AT THE CONFLICT
   LEVEL:

     - the conflict check [slack_at v conflict_level < 0] sums the terms falsified above
       the conflict level. There are none, so it is [0 - degree < 0], and no term is read;
     - [assertive_slack] at [conflict_level - 1] sums the terms falsified at the conflict
       level and compares the largest of them with the slack;
     - the pivot is the most recently falsified of them whose entry has a reason.

   A literal [x >= k] is falsified by the entry that brought [x]'s upper bound below [k],
   which is not later than the entry behind [x]'s CURRENT upper bound
   ([Store.hi_support]), and levels do not decrease along the trail. So when that entry is
   below the conflict level no literal [x >= k] is at the conflict level, whatever [k]: one
   load per variable answers for its whole run of literals, and only the variables the
   conflict level moved are asked literal by literal. Symmetric on the lower bound.

   The generic read stays, as the specification the fast one is checked against under
   BAGUETTE_DEBUG, as the path of any other criterion, and for the one case the shortcut
   does not cover: [falsified_at] reports a literal its declared domain falsifies at
   position 0, so when position 0 is itself at the conflict level (a conflict at level 1
   over an empty root) such a literal counts as a conflict-level one, and the generic
   read is taken. The learned row, its derivation, the fallback and every proof byte are
   the same (both differential lanes equal to their references).

   ---------------------------------------------------------------------------
   What one analysis costs, and what RoundingSat does differently (D-0315)
   ---------------------------------------------------------------------------

   Measured on the same trees, instructions per conflict in millions, release build,
   before D-0315 and after it (the one pass above, [Reduce]'s postcondition in two reads
   instead of seven and a table, [Ladder.lift]'s multipliers by prefix sums), with the
   clause path alone in the third column. CONTEXT: D-0315, on [dfs] (the search that went
   back one level after a conflict, the default until D-0330) with the default slack; the
   CDCL loop and BAGUETTE_PB_ONLY were not measured this way:

     2019 kidney-exchange 3_20_0.25_5      31.3     21.5      3.4
     2011 prize-collecting 25-5-5-9        32.0     25.9      5.6
     2011 fast-food ff71                   89.6     47.7     20.5
     2016 celar CELAR6-SUB4               228.6     84.2     63.7
     2015 is A3PZaPjnUz                   221.0    182.2     65.7
     codes-cp QR48, basis, sums            10.2     10.1      1.5
     2024 triangular n11                   15.1     15.0      1.6

   On the first five no row, or next to none, is learned: the analysis is work done before
   a fallback. On the last two a row is learned at nine conflicts in ten and the analysis
   is under 5 % of the run; what a conflict costs there is the propagation of the learned
   rows (lib/core/prop/pb.ml), and they pay for it many times over in conflicts (48 042
   against 3 035 on the codes instance).

   What is left in an analysis that falls back is the REPRESENTATION, and it is not in
   this module. A row is a list sorted by literal, a literal is a record holding the
   variable's name, and an integer term is one literal PER VALUE of its variable's
   declared domain ([Linear.pb_row]). Fetching a reason builds that list, [Learned.make]
   normalises and sorts it (five to eight lists of the row's length), [Reduce] partitions
   it, and [Learned.combine] merges two of them into a third, at every elimination. On
   `is` a conflict row has 20 000 to 150 000 terms and the analysis falls back at its
   first reason.

   RoundingSat (src/Solver.cpp [Solver::analyze], src/ConstrExp.hpp and .cpp, read at
   commit d4edbf79 of gitlab.com/MIAOresearch/software/roundingsat) organises the same
   loop around one working constraint that is never rebuilt:

     - [ConstrExp] is a dense array of coefficients indexed by variable ([coefs]), a
       [used] bitmap and the list [vars] of the variables touched. Adding a reason
       ([addUp]) is one pass over the REASON's terms, whatever the working row holds.
       Ours is a merge of both rows into a new list.
     - the pivot is not searched for: [analyze] walks the trail backwards and asks
       [confl->hasLit(-l)], one array read. Ours read every literal of the row.
     - a clause or a cardinality reason is added by a loop of its own
       ([resolveWith(const Clause&)]), without being expanded or reduced. Ours has no
       row for a learned clause, a [bool_clause] or a [bool2int] and falls back there
       ([No_row]), which is nine fallbacks in ten on the Challenge instances.
     - the reason is reduced by [weakenDivideRound], which by default weakens a
       non-falsified literal only by its coefficient's remainder ([c % div], partial
       weakening) and saturates after the division. [round_to_one] here weakens it away.
     - the asserting test ([isAssertingBefore]) is a pass over [vars] per elimination,
       with an early exit, and counts the literals that are not falsified in the slack.
       It is not incremental there either.

   An integer variable there is a few bits and never a ladder, so a row's length is the
   number of variables. A working row with an integer term kept as (coefficient,
   variable, range of thresholds) instead of one literal per value is D-0337's
   [Learned.Irow], and the analysis over it is [analyse_int] below ("THE INTEGER LOOP"),
   under BAGUETTE_PB_ONLY (BAGUETTE_PB_TERMS=lits keeps the list loop there, D-0337's
   addendum). The learned row still leaves it
   as a [Learned.t], which lib/core/prop/pb.ml, [Retention] and [Explanation] share.

   ---------------------------------------------------------------------------
   Where the analysis is not worth its cost: the gate and the budget (D-0315)
   ---------------------------------------------------------------------------

   An analysis that falls back has cost what it read and has learned nothing. On the
   codes-cp instances with parity checks written as sums, and on `triangular`, a row is
   learned at nine conflicts in ten and the solver needs them (3 035 conflicts against
   80 385 on QR48, an answer against none on the orbit instances). On most MiniZinc
   Challenge instances a row is learned at fewer than one conflict in twenty and the
   analysis is up to nine tenths of the run. Three switches, read once at start-up and
   kept in refs a test can set ([gate_setting], [budget_setting], [true_slack_setting]).
   None adds a proof rule or touches [Explanation.t]: an analysis that is skipped or cut
   short is a [Fallback], the conflict is learned as its 1UIP clause as after any other
   fallback, and every row that IS learned is derived and stated in the proof as before.
   None reads a clock: the decisions are counts of analyses and of terms, so two runs
   make the same ones.

   ALL THREE ARE OFF BY DEFAULT ([default_gate] is [Always]), measured on two searches.
   On [dfs] (D-0315 section 6, the 400 held-out instances) `auto` was faster in both modes
   (time where both finish 0.858 without proof and 0.889 with it), kept the codes set and
   missed D-0307's share with proof (0.519 against 0.542). On the CDCL loop, the default
   since D-0330 (D-0323 section 5, the same 400, main `1d9b2590`'s defaults), `auto`
   gains three complete answers without proof and loses three verified ones with proof
   (costas-array 16, solbat 13_13_5_3, filters ewf_1_1, tpp 7_5_20_1), so by D-0323's rule
   it is not the default either. Under BAGUETTE_PB_ONLY the gate is not used (the row is
   the conflict's only learned constraint).

     THE GATE (BAGUETTE_PB_GATE, [gate]). THE SIGNAL is the share of the analyses that
     READ A ROW (the conflicting constraint has one) and gave a row that says MORE THAN A
     CLAUSE, that is, one with a coefficient below its degree ([more_than_a_clause]).
     Measured over 219 instances on [dfs] (D-0315 section 5), that share is 0.96 to 0.99 on
     the codes with sums, on `triangular` and on one `multi-knapsack` (13 instances, 7
     of them won by the analysis and none lost) and at most 0.67 on the other 206
     (22 won, 47 lost). A conflict whose constraint has no row (a clause, a [bool2int], a reified or a
     global constraint) falls back at once and for nothing, so it is neither skipped nor
     counted: on the codes three fallbacks in four are of that kind (conflicts on
     learned clauses), and a gate that counted them closed on the very instances that
     need the analysis (4 060 conflicts became 9 050).

     THE RULE is a leaky count [f] over the run. An analysis that gives such a row takes
     [down] off it, any other adds 1, and it never passes the value at which the skip
     below reaches [cap]. While [f >= after], an analysis is followed by [2 ^ (f - after)]
     conflicts that are not analysed, [cap] at most. So the count rises exactly when
     fewer than one analysis in [1 + down] gives a row: [down] is the threshold on the
     share, [after] how long a run of failures is tolerated, and [cap] the floor, one
     analysis in [cap + 1] whatever happened, so that a change of phase in the search is
     seen and the gate reopens (each success takes [down] off the count and halves the
     skip that many times). `auto` is [global:4:64:3]: threshold three in four, floor one
     in 65.

     THE BUDGET (BAGUETTE_PB_BUDGET=N, 0 for none). The terms of every row an analysis
     fetches and of every combination are counted, and the analysis gives up
     ([Over_budget]) when they pass N. The length of an instance's row is a constant of
     the instance (it is written over DECLARED domains), so it is remembered, and a row
     already known to pass the budget is not built again. It bounds what one analysis at
     the gate's floor can cost: on `is`, whose rows have 20 000 to 150 000 terms, one
     analysis costs as much as a dozen conflicts. `auto` sets 2 000 terms, 30 times what
     an analysis reads on the codes (70 terms on average).

     THE SLACK (BAGUETTE_PB_SLACK=true) is a finding and not part of `auto`. The
     criterion's slack counts a literal that is not falsified at all as falsified at
     level 0 ([view]'s [c_level_of] answers 0 for both), which is not what [slack_at]
     says it computes. So [assertive_slack] stops early: of the rows learned on QR48
     with sums, 9 % assert at the level below the conflict when the literals that are
     not falsified are counted (16 % on `triangular`; D-0315, on [dfs]), and the conflict
     check after a combination is a test of the degree. Every learned row is still a
     conflicting row, derived and checked, and the default search jumps on the clause,
     never on the row (D-0056, D-0330), so nothing is unsound. [true] counts those
     literals as RoundingSat's [isAssertingBefore] does: the analysis then goes on until
     the row asserts (5.9 eliminations a row instead of 1.5 on [dfs]), and the codes that
     write parity as sums need MORE conflicts. On [dfs] (D-0315 section 7): 5 444 against
     3 998 and 9 585 against 4 060 on the orbit instances. On the CDCL loop (D-0323
     section 5): the codes take 1.25 times the time without proof and 1.21 with it, X2 q48
     fix orbit e2 1 084 conflicts against 574. The early rows are the useful ones there.
     Left as it is, with the switch. BAGUETTE_PB_ONLY forces the true slack (D-0328): its
     row is the conflict's only learned constraint, and the jump is computed from it.

   ---------------------------------------------------------------------------
   Determinism
   ---------------------------------------------------------------------------

   No [Hashtbl] is iterated and every list is built in a fixed order: the row's terms
   come from [Learned.make], which sorts, and the pivot is chosen by a total order on
   trail positions. scripts/check_determinism.sh requires two runs to emit a
   byte-identical proof, and a learned row whose terms came out of a hash table is the
   way that breaks. *)

module Lit = Baguette_proof.Lit
module Opb = Baguette_proof.Opb
module Writer = Baguette_proof.Writer
module Encoding = Baguette_proof.Encoding

(* ------------------------------------------------------- the frozen assignment *)

(* The domain of [v] as of just BEFORE trail position [at].

   Read off the trail's own record rather than the store's current state -- see the header
   on I-X6. Three cases and they are exhaustive:

     - the newest entry on [v] strictly below [at] holds the answer in its [now];
     - if there is none, [v] had not moved by [at], so the OLDEST entry on [v] at or above
       [at] holds it in its [old];
     - if there is no entry on [v] at all, [v] has not moved in this search and the
       store's current domain is still the one [at] saw.

   [Domain.t] is a value, so reading [e.old] cannot observe a later narrowing. *)
let bounds_before store ~at v =
  let n = Store.trail_length store in
  let rec down i =
    if i < 0 then None
    else
      let e = Store.trail_entry store i in
      if Var.equal e.Store.var v then Some (Domain.lo e.Store.now, Domain.hi e.Store.now)
      else down (i - 1)
  in
  let rec up i best =
    if i >= n then best
    else
      let e = Store.trail_entry store i in
      if Var.equal e.Store.var v then Some (Domain.lo e.Store.old, Domain.hi e.Store.old)
      else up (i + 1) best
  in
  match down (min (at - 1) (n - 1)) with
  | Some b -> b
  | None -> (
      match up at None with
      | Some b -> b
      | None ->
          let d = Store.get store v in
          (Domain.lo d, Domain.hi d))

(* Is [l] falsified by the assignment as of just before trail position [at]?

   [[x >= k]] is false exactly when [hi x < k]; its negation is false exactly when
   [lo x >= k]. An [Eq] literal (the direct encoding, which the solver does not reason
   on: D-0019, D-0040) has no bound to read and is reported NOT falsified, which is the
   safe direction: [Reduce] weakens away what is not falsified, and weakening a literal
   that happens to be falsified only raises the slack, which [Reduce]'s own
   postcondition then rejects -- a fallback, not a wrong row. No [Linear.pb_row]
   contains one, so this arm is unreached today and is written to be
   unreachable-and-safe rather than unreachable-and-absent. A [Bit] literal is answered
   the same way; the bits arm of lib/core/ladder.ml removes every bit from a row before
   the analysis resolves on it. *)
let falsified_before_scan store ~at (l : Lit.t) =
  match l.Lit.v with
  | Lit.Eq _ | Lit.Bit _ -> false
  | Lit.Ge (name, k) -> (
      match Store.var_named store name with
      | None -> false
      | Some v ->
          let lo, hi = bounds_before store ~at v in
          if l.Lit.positive then hi < k else lo >= k)

(* [Store.var_named store] that remembers the last name it answered, by the name's
   physical identity: a row asks about one variable's literals in a run, all carrying the
   one string the store named it with, and the hash is then paid once per run. Any other
   string, equal or not, is looked up. [falsified_before] uses it (D-0157), and so does
   the analysis's [falsified_at] memo (see [falsified_at_with]; M16-file-review-T3,
   D-0191, which took the hashing costs out of learning). *)
let var_named_last store =
  let last = ref None in
  fun name ->
    match !last with
    | Some (n, v) when n == name -> v
    | _ ->
        let v = Store.var_named store name in
        last := Some (name, v);
        v

(* The same answer as [falsified_before_scan] above, case for case, from [v]'s bound
   history in O(log moves) instead of the two trail walks of [bounds_before]. [Reduce]
   and [Ladder] ask it four to five times per term per elimination, so the walk was paid
   trail-length times that per PB step (M11-complexity-T4, D-0144, item P1 of the cost
   inventory D-0140).

   [[x >= k]] is false before [at] iff [hi x <= k - 1] then, i.e. iff that bound had been
   established strictly below [at] or held from the start. A bound only tightens along the
   trail (I-D3), so:

     - if it does not hold NOW, it held at no earlier position either: [false];
     - otherwise [Store.var_support] names the one live entry that established it, and
       the answer is whether that entry sits strictly below [at]: [bounds_before] reads
       the bound off the newest entry on [v] below [at], which includes that entry's
       tightening exactly when that entry is among them;
     - [no_support] while it holds now means no entry established it: it held in the
       domain [v] was created with, which is what [bounds_before] reconstructs at every
       [at] (the oldest entry's [old], or the store's domain when [v] has no entry).

   The negation [~[x >= k]] is the same question on the lower bound with value [k]. The
   scan stays as the [BAGUETTE_DEBUG] cross-check, as [falsified_at_scan] does for
   [falsified_at].

   Applied to [store] and [~at] alone it is a predicate that remembers the last name it
   looked up, by the name's physical identity, in front of [Store.var_named]'s hash
   (M11-complexity-T9, D-0157). A step asks it of one reason's terms over and over, and
   [Ladder.instantiate]'s binary search asks it of one variable's atoms O(log w) times in
   a row. A name is a name: the same string answers the same variable. *)
let falsified_before store ~at =
  let var_named = var_named_last store in
  fun (l : Lit.t) ->
    let r =
      match l.Lit.v with
      | Lit.Eq _ | Lit.Bit _ -> false
      | Lit.Ge (name, k) -> (
          match var_named name with
          | None -> false
          | Some v ->
              let d = Store.get store v in
              let positive = l.Lit.positive in
              let holds_now = if positive then Domain.hi d < k else Domain.lo d >= k in
              if not holds_now then false
              else
                let p =
                  if positive then Store.var_support store v ~is_lower:false ~value:(k - 1)
                  else Store.var_support store v ~is_lower:true ~value:k
                in
                p = Store.no_support || p < at)
    in
    Debug.check "M11-T4: falsified_before agrees with the trail scan" (fun () ->
        r = falsified_before_scan store ~at l);
    r

(* The same question at the conflict, i.e. with the whole trail in force. *)
let falsified_now store (l : Lit.t) =
  falsified_before store ~at:(Store.trail_length store) l

(* The trail position at which [l] became falsified, or [Store.no_support] when it is not
   falsified. A literal its declared domain already falsifies is reported at position 0
   (see the cases below). Used to pick the pivot (the most recently falsified
   conflict-level literal) and to find the entry whose instance is the reason. A literal
   falsified by the declared domain alone has no entry of its own and must never be a
   pivot, since nothing propagated it. It is not one: position 0 is a root entry, below
   any conflict level PB analysis runs at, or, when the root has none, the decision that
   opened level 1, which has no reason and which [pivot_of] therefore skips. *)
let falsified_at_scan store (l : Lit.t) =
  (* ONE pass over the trail, not the O(trail^2) of asking [falsified_before] at every
     position (each of which scanned the trail again). Measured on a real instance
     (MiniZinc Challenge 2011 costas-array, 15.dzn): PB analysis was 5.8 s of a 15 s run
     at 0.44 s a conflict, nearly all of it here (M6-T9, the study of why corpus
     instances time out). The answer is the SAME position the quadratic form returned,
     case for case, and the proof artefacts of the whole model suite are byte-identical
     across the change (D-0080, the profile of where a 300 s run goes):

       - [v] has no trail entry: the domain is the store's, constant over the trail, so
         the first position (0) if it falsifies [l], else none;
       - the NEWEST entry's [now] does not falsify [l]: not falsified now, none;
       - the OLDEST entry's [old] already falsifies [l]: position 0, exactly as the
         quadratic form returned (a change of that answer would need a decision
         record);
       - otherwise the first entry on [v] whose [now] falsifies [l]. Between two
         entries on [v] the reconstructed domain does not move, so no other position
         can be the first. *)
  match l.Lit.v with
  | Lit.Eq _ | Lit.Bit _ -> Store.no_support
  | Lit.Ge (name, k) -> (
      match Store.var_named store name with
      | None -> Store.no_support
      | Some v ->
          let n = Store.trail_length store in
          let fals (d : Domain.t) =
            if l.Lit.positive then Domain.hi d < k else Domain.lo d >= k
          in
          if n = 0 then Store.no_support
          else
            let first = ref (-1) and last = ref (-1) in
            for i = 0 to n - 1 do
              if Var.equal (Store.trail_entry store i).Store.var v then (
                if !first < 0 then first := i;
                last := i)
            done;
            if !first < 0 then if fals (Store.get store v) then 0 else Store.no_support
            else if not (fals (Store.trail_entry store !last).Store.now) then
              Store.no_support
            else if fals (Store.trail_entry store !first).Store.old then 0
            else
              let rec go i =
                if i > !last then Store.no_support
                else
                  let e = Store.trail_entry store i in
                  if Var.equal e.Store.var v && fals e.Store.now then i else go (i + 1)
              in
              go !first)

(* The same position as [falsified_at_scan] above, case for case, from [v]'s bound
   history in O(log moves) instead of one pass over the whole trail per literal
   (M6-T14, D-0088: per-variable trail histories replace the trail scans). [fals] reads
   only the bounds, so the scan's cases collapse: not falsified now -> none; otherwise the
   first bound-mover on [v] whose [now] falsifies, which [Store.var_support] returns
   unless the declared bound already falsified (the scan's "position 0" cases, a moverless
   [v] included). An empty trail is the scan's own [none] and is kept. The scan stays one
   wave as the [BAGUETTE_DEBUG] cross-check. *)
(* [falsified_at] with the name lookup handed in: [analyse] passes [var_named_last],
   because the rows it reads put a wide variable's order literals side by side, all
   under one name. [Store.var_named] there was 5.5 % of 2019_fox-geese-corn's samples
   (D-0191). The lookup returns what [Store.var_named] returns, so
   the position is the same. *)
let falsified_at_with ~var_named store (l : Lit.t) =
  let at =
    match l.Lit.v with
    | Lit.Eq _ | Lit.Bit _ -> Store.no_support
    | Lit.Ge (name, k) -> (
        match var_named name with
        | None -> Store.no_support
        | Some v ->
            let d = Store.get store v in
            let fals_now = if l.Lit.positive then Domain.hi d < k else Domain.lo d >= k in
            if Store.trail_length store = 0 || not fals_now then Store.no_support
            else
              let at =
                if l.Lit.positive then
                  Store.var_support store v ~is_lower:false ~value:(k - 1)
                else Store.var_support store v ~is_lower:true ~value:k
              in
              if at = Store.no_support then 0 else at)
  in
  Debug.check "M6-T14: falsified_at agrees with the trail scan" (fun () ->
      at = falsified_at_scan store l);
  at

let falsified_at store l = falsified_at_with ~var_named:(Store.var_named store) store l

(* The decision level at which [l] became falsified; 0 when it is falsified by the
   declared domain or not falsified at all. *)
let level_of store (l : Lit.t) =
  let at = falsified_at store l in
  if at = Store.no_support then 0 else Store.level_of_index store at

(* ------------------------------------------------------- the criterion *)

(* What a criterion is shown: the row under construction, the conflict level, how many
   eliminations have happened, and -- the field that makes this criterion slack-based
   rather than a literal count -- [c_level_of], the level at which each literal became
   falsified. Frozen functions, not a store: a criterion that could reach the store could
   read live state, which is the wrong side of I-X6's line, and lib/core/analysis.ml drew
   the same line for the same reason. *)
type view = {
  c_row : Learned.t;
  c_conflict_level : int;
  c_steps : int;
  c_level_of : Lit.t -> int;
}

type criterion = {
  crit_name : string;
  stop : view -> bool;
  postcondition : view -> bool;
      (* What THIS criterion guarantees about the row it stopped on. It is not a property
         of [view]; see the header, and lib/core/analysis.ml's [criterion] for the same
         decision taken first. *)
}

(* Slack of [v.c_row] under the assignment restricted to levels <= [lvl]: the sum of the
   coefficients of the terms NOT falsified by then, minus the degree. *)
let slack_at v lvl =
  let sum =
    List.fold_left
      (fun acc (tm : Learned.term) ->
        if v.c_level_of tm.Learned.lit <= lvl then acc
        else Checked.add acc tm.Learned.coeff)
      0 (Learned.terms v.c_row)
  in
  Checked.sub sum (Learned.degree v.c_row)

(* Does the row conflict, or propagate something, under the assignment up to [lvl]?

   Both halves are one slack question. Negative slack is a conflict outright; a literal
   still unfalsified at [lvl] whose coefficient exceeds the slack is propagated. Nothing
   here counts literals at any level, which is the point -- see the header. *)
let asserts_at v lvl =
  let s = slack_at v lvl in
  s < 0
  || List.exists
       (fun (tm : Learned.term) ->
         v.c_level_of tm.Learned.lit > lvl && tm.Learned.coeff > s)
       (Learned.terms v.c_row)

(* ------------------------------------------------------- the levels the ROW names

   Two quantities, and neither is a dependency set: that is the finding of M2-L15
   (backjumping on the PB row; D-0056, the backjump rests on the decision closure and a
   PB row cannot supply one). They are computed here because this is where the frozen
   [view] is, and they are carried on [t] as DATA for lib/core/search.ml to compare
   against the decision closure's. Nothing in this module acts on them.

   [row_levels] is the set of decision levels at which this row's literals became
   falsified -- the PB analogue of [Analysis.cited_levels], level 0 dropped for the same
   reason (a literal falsified at its declared bound is not a decision).

   [asserting_level] is the PB analogue of [Analysis.backjump_level]: the DEEPEST level
   the row still says something at, i.e. the smallest [lvl] with [asserts_at v lvl]. In a
   SAT solver this number IS the backjump level. Here it is a number and nothing more,
   and the reason is exactly Le Berre et al. (arXiv 2107.13085): over PB there is no
   theorem taking "the row still propagates at [lvl]" to "the conflict does not rest on
   the decisions between [lvl] and the conflict level". [assertive_slack] already refuses
   to count literals for that reason; this refuses to backjump for it. *)
let row_levels v =
  List.rev
    (List.sort_uniq Int.compare
       (List.filter_map
          (fun (tm : Learned.term) ->
            let l = v.c_level_of tm.Learned.lit in
            (* [max_int] is a literal that is not falsified (BAGUETTE_PB_SLACK=true). *)
            if l > 0 && l < max_int then Some l else None)
          (Learned.terms v.c_row)))

(* Scans UP from 0 and takes the first level that asserts, so the answer is the deepest
   jump the row itself would license. [c_conflict_level] is returned when no lower level
   does -- "this row licenses no jump at all", which is a real outcome and not a failure:
   [assertive_slack] guarantees [conflict_level - 1] asserts, but [first_resolution]
   guarantees nothing, and a row learned under it can land here. *)
let asserting_level_reference v =
  let rec scan lvl =
    if lvl >= v.c_conflict_level then v.c_conflict_level
    else if asserts_at v lvl then lvl
    else scan (lvl + 1)
  in
  scan 0

(* [asserting_level_reference] above, in one pass over the terms instead of one per
   level: the reference is levels x terms, once per learned row, and the levels are the
   search depth (M11-complexity-T4, D-0144).

   At level [lvl] the unfalsified terms are those with [c_level_of > lvl], so the slack
   sum at [lvl + 1] is the one at [lvl] minus the coefficients falsified exactly at
   [lvl + 1], and the largest unfalsified coefficient is a suffix maximum over levels.
   Levels at or below 0 are falsified at every [lvl] scanned and are left out; levels at
   or above the conflict level are unfalsified at every [lvl] scanned and are bucketed
   there.

   The [Checked] operations are the reference's, value for value, so an overflow raises
   where it raised and with the same message (it reaches [Fallback (Overflow m)]). The
   level-0 sum is accumulated over the terms in list order with [Checked.add], which is
   exactly the reference's first sum; every later sum is that one minus nonnegative
   coefficients (a row's coefficients are >= 1, [Learned.make]), so it cannot overflow and
   the reference's own additions for it could not either. Each level's [Checked.sub] of
   the degree is then the reference's, on the same two integers. *)
let asserting_level v =
  let cl = v.c_conflict_level in
  if cl <= 0 then cl
  else
    let at_lvl = Array.make (cl + 1) 0 and max_at = Array.make (cl + 1) 0 in
    let s0 =
      List.fold_left
        (fun acc (tm : Learned.term) ->
          let l = v.c_level_of tm.Learned.lit in
          if l <= 0 then acc
          else
            let b = if l > cl then cl else l in
            let c = tm.Learned.coeff in
            at_lvl.(b) <- at_lvl.(b) + c;
            if c > max_at.(b) then max_at.(b) <- c;
            Checked.add acc c)
        0 (Learned.terms v.c_row)
    in
    (* max_at.(b) becomes the largest coefficient at any level >= b *)
    for b = cl - 1 downto 1 do
      if max_at.(b + 1) > max_at.(b) then max_at.(b) <- max_at.(b + 1)
    done;
    let degree = Learned.degree v.c_row in
    let rec scan lvl sum =
      if lvl >= cl then cl
      else
        let s = Checked.sub sum degree in
        (* the terms unfalsified at [lvl] sit at levels >= lvl + 1 *)
        if s < 0 || max_at.(lvl + 1) > s then lvl
        else scan (lvl + 1) (sum - at_lvl.(lvl + 1))
    in
    scan 0 s0

(* THE criterion (docs/ROADMAP.md M2-L6 test (a2)). Stop as soon as the row would still
   say something after the conflict level is undone -- that is, as soon as it conflicts or
   propagates at [conflict_level - 1].

   Read what this does NOT say. It does not say "one conflict-level literal". A row
   carrying five of them satisfies this the moment its slack at the lower level is small
   enough, and is accepted. That is Le Berre et al.'s point and it is the reason
   [Analysis.one_uip]'s postcondition could not simply have been reused.

   At least one elimination is required before stopping, because the row before any
   elimination is the conflicting constraint itself: already on the page, already
   citable, and learning it would put a copy of a model row into the proof for nothing.
   See [analyse]'s [Nothing_to_learn]. *)
(* DO NOT REINTRODUCE LITERAL COUNTING HERE. The criterion is stated in slack precisely
   because Le Berre et al. (arXiv 2107.13085) show assertiveness gives NO BACKJUMP
   GUARANTEE over PB constraints, and an optimisation that counts conflict-level literals
   because it is cheaper or "matches the SAT solver" does not surface as a wrong answer --
   it surfaces as worse backjumps, which nothing in this repo measures. *)
let assertive_slack =
  let ok v = v.c_steps >= 1 && asserts_at v (v.c_conflict_level - 1) in
  { crit_name = "assertive-slack"; stop = ok; postcondition = ok }

(* The second criterion: stop after exactly one elimination. It guarantees nothing about
   levels and says so, which is what makes it useful -- it is the standing proof that
   [assertive_slack]'s postcondition is [assertive_slack]'s and not a property of the
   type. lib/core/analysis.ml's [conflict_side] is here for the same reason. *)
let first_resolution =
  {
    crit_name = "first-resolution";
    stop = (fun v -> v.c_steps >= 1);
    postcondition = (fun v -> v.c_steps >= 1);
  }

let criteria = [ assertive_slack; first_resolution ]
let find_criterion name = List.find_opt (fun c -> String.equal c.crit_name name) criteria
let postcondition_holds (c : criterion) (v : view) = c.postcondition v

(* ------------------------------------------------------- the outcome *)

(* Why PB analysis handed the conflict back to the clause path. Every one of these is a
   measured outcome, not an error; see the header. *)
type fallback =
  | No_row of string  (** an instance exposes no PB row -- which instance, by name *)
  | Not_conflicting  (** the combination stopped being conflicting: D-0044's condition *)
  | Overflow of string  (** I-X8 / D-0029: coefficient growth past [Checked]'s cap *)
  | Pivot_not_in_reason
  | No_pivot  (** no falsified conflict-level literal is left to resolve on *)
  | Reduction_declined
      (** [Reduce] said [None]: the pivot is not a literal of the reason, or the
          predicate reports it falsified. The latter is the interesting one -- it means
          the frozen assignment is inconsistent at the pivot. *)
  | Postcondition_failed of int * int
      (** [Reduce]'s own postcondition did not hold on its output, with (slack of the
          reduced row, coefficient of the pivot in the reason). A reason that genuinely
          propagated gives slack exactly 0, so a non-zero here says the row fetched for
          this entry did not propagate this pivot under the reconstructed assignment --
          which is a statement about [bounds_before], not about [Reduce]. Carried as
          numbers because the alternative is a counter nobody can act on. *)
  | Nothing_to_learn  (** the criterion stopped before any elimination happened *)
  | Diverged of int
  | Stopped
      (** M6-T23 (D-0149): the search's stop (the time limit) fired during the
          analysis, which was abandoned so that the stop lands at the next node *)
  | Too_long of int
      (** M21-memory-T3 (D-0226): the row this analysis carries has more terms than
          [max_terms] allows (the count is the row's), so the conflict is learned as its
          clause alone. Only under BAGUETTE_PB_MAX_TERMS. *)
  | Gated
      (** D-0315: the gate skipped this conflict, nothing was built or read. Only under
          BAGUETTE_PB_GATE. *)
  | Over_budget of int
      (** D-0315: the rows this analysis read, or was about to read, hold more terms
          than BAGUETTE_PB_BUDGET allows (the count is the terms). *)
  | Mixed_row of string
      (** M8-bits-encoding (D-0153): a row with a bits term whose blocks could not be
          instantiated (lib/core/ladder.ml, "The bits arm"), with what could not be
          read. Not expected from a compiled model -- every block there is [a * 2^i] over
          a variable the encoding knows -- and a fallback rather than a raise for the
          reason [Pivot_not_in_reason] is. *)

let fallback_to_string = function
  | No_row n -> Printf.sprintf "no PB row for instance %s" n
  | Not_conflicting -> "the combination stopped being conflicting"
  | Overflow m -> Printf.sprintf "coefficient growth past the cap: %s" m
  | Pivot_not_in_reason -> "the pivot is not a literal of the reason row"
  | No_pivot -> "no falsified conflict-level literal left to resolve on"
  | Reduction_declined -> "the reduction declined: pivot absent or reported falsified"
  | Postcondition_failed (s, d) ->
      Printf.sprintf "the reduction's postcondition failed (reduced slack %d, divisor %d)"
        s d
  | Nothing_to_learn -> "the criterion stopped before any elimination"
  | Diverged n -> Printf.sprintf "did not terminate after %d eliminations" n
  | Stopped -> "the search's stop fired during the analysis"
  | Mixed_row m -> Printf.sprintf "a mixed row's bits block was not instantiated: %s" m
  | Too_long n -> Printf.sprintf "the row has %d terms, over BAGUETTE_PB_MAX_TERMS" n
  | Gated -> "the gate skipped the analysis (BAGUETTE_PB_GATE)"
  | Over_budget n -> Printf.sprintf "%d terms read, over BAGUETTE_PB_BUDGET" n

(* THE SIZE GUARD on learned PB rows, off by default ([0]); M21-memory-T3, D-0226. With
   [N > 0] the analysis gives up as soon as the row it carries -- the conflict row, or
   the row after any elimination -- has more than [N] terms, and the conflict is learned
   as the 1UIP clause alone, which the search learns anyway (PB analysis is ADDITIVE,
   lib/core/search.ml's [pb] note). So the guard WEAKENS a long PB row to its clause: no
   row of more than [N] terms is derived, put on the page, held by the database or
   propagated, and the eliminations that would have built one are not done.

   Why it exists: on 2015 mapping mesh3x3_2 the learned PB rows have a median of 10 terms
   and a p90 of 457 (D-0221 section 5, the measurement of the retention default), every
   wake of one walks all of them ([Pb.pass]), and PB analysis plus those walks are 83 % of
   the cycles. D-0197 section 6 (the record of the stack overflow on 32-million-term rows)
   asked for a row length cap. This CHANGES the search, so it is a switch, and D-0226 has
   the measurement and the option table. Read once, at start-up, like every BAGUETTE_*
   switch of lib/core. Under the free search with the CDCL loop an unset
   BAGUETTE_PB_MAX_TERMS is 50 ([free_search_default], D-0367; the cap of D-0358, measured on
   subsets in D-0358 and D-0364 and in the campaigns pbcamp2 and pbcamp3). A reference so that
   bin/main.ml can set that default after its flags are read. *)
let max_terms_env = Option.bind (Sys.getenv_opt "BAGUETTE_PB_MAX_TERMS") int_of_string_opt
let max_terms = ref (match max_terms_env with Some n when n > 0 -> n | _ -> 0)

(* THE SWITCHES OF D-0315, read once at start-up. The header's section "Where the
   analysis is not worth its cost" says what each does and what was measured.

     BAGUETTE_PB_SLACK=level0|true    [level0], today's criterion: a literal that is not
                                      falsified counts as falsified at level 0. [true]
                                      counts it in the slack.
     BAGUETTE_PB_BUDGET=N             an analysis gives up once the rows it read hold more
                                      than N terms. 0, the default, is no budget.
     BAGUETTE_PB_GATE=always|auto|global[:T[:CAP[:DOWN]]][:any][:all]|inst[...]
                                      [always]: every conflict is analysed. [auto] is
                                      [global:4:64:3] with a budget of [auto_budget]
                                      terms. Otherwise a
                                      count of the analyses that gave no row saying more
                                      than a clause ([:any]: no row at all) rises by one
                                      at each, falls by DOWN at each that gave one (0:
                                      falls to 0), and from T on the next analyses are
                                      skipped, 1 then 2 then 4, at most CAP. A conflict
                                      whose constraint has no row costs nothing and is
                                      left out of the count ([:all]: counted). Counted
                                      over the run ([global]) or per conflicting
                                      constraint ([inst]). *)
let bad_switch name v =
  Printf.eprintf "baguette: %s=%S is not a setting.\n%!" name v;
  exit 2

let true_slack_setting =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_SLACK" with
    | None | Some "level0" -> false
    | Some "true" -> true
    | Some v -> bad_switch "BAGUETTE_PB_SLACK" v)

type gate =
  | Always
  | Backoff of {
      per_instance : bool;
      after : int;
      cap : int;
      down : int;
      any_row : bool;
      all_conflicts : bool;
    }

(* THE SETTING `auto` (D-0315): over the run, the analyses that read a row are counted,
   one that gives a row saying more than a clause takes 3 off the count and any other adds
   1, so the count rises when fewer than three analyses in four give such a row. From 4 on,
   analyses are skipped, at most 64 in a row. With it comes a budget of [auto_budget]
   terms per analysis, unless BAGUETTE_PB_BUDGET says otherwise. *)
let auto_gate =
  Backoff
    {
      per_instance = false;
      after = 4;
      cap = 64;
      down = 3;
      any_row = false;
      all_conflicts = false;
    }

let auto_budget = 2000

let gate_of_string v =
  match v with
  | "always" -> Some Always
  | "auto" -> Some auto_gate
  | _ -> (
      let num d = function
        | None -> Some d
        | Some x -> (
            match int_of_string_opt x with Some n when n >= 0 -> Some n | _ -> None)
      in
      (* The two words, in either order, after the numbers. *)
      let rec flags any all = function
        | "any" :: rest when not any -> flags true all rest
        | "all" :: rest when not all -> flags any true rest
        | rest -> (any, all, List.rev rest)
      in
      let any_row, all_conflicts, parts =
        flags false false (List.rev (String.split_on_char ':' v))
      in
      let nth k = List.nth_opt parts k in
      match (nth 0, num 4 (nth 1), num 64 (nth 2), num 0 (nth 3)) with
      | Some (("global" | "inst") as k), Some after, Some cap, Some down
        when cap >= 1 && List.length parts <= 4 ->
          Some
            (Backoff
               {
                 per_instance = String.equal k "inst";
                 after;
                 cap;
                 down;
                 any_row;
                 all_conflicts;
               })
      | _ -> None)

(* The default, when BAGUETTE_PB_GATE is not set. *)
let default_gate = Always

let gate_setting =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_GATE" with
    | None -> default_gate
    | Some v -> (
        match gate_of_string v with
        | Some g -> g
        | None -> bad_switch "BAGUETTE_PB_GATE" v))

let budget_setting =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_BUDGET" with
    | None -> if !gate_setting = auto_gate then auto_budget else 0
    | Some v -> (
        match int_of_string_opt v with
        | Some n when n >= 0 -> n
        | _ -> bad_switch "BAGUETTE_PB_BUDGET" v))

(* What the gate and the budget remember, for ONE store: the analysis is handed a store
   and nothing else that lives as long as a solve, so the state is kept beside the last
   store seen and forgotten when another one arrives (a test binary runs many scenes).
   [row_len] is the number of terms of an instance's row, -1 for an instance with none: a
   constant of the instance, since a row is written over DECLARED domains. [fails] and
   [skip] are keyed by the conflicting instance, or by -1 for the whole run. No table here
   is iterated. *)
(* D-0355, "THE BITS ARM ON SEGMENTS" and "THE REASON ROWS KEPT ON SEGMENTS" below. What
   of a row with a bits term does not depend on the position: its other terms on segments
   over the degree with the bits' signs normalised, and its blocks, in name order, as
   (name, a, positive, lo, hi, n, store index). *)
type bsplit = {
  bs_others : Learned.Irow.t;
  bs_blocks : (string * int * bool * int * int * int * int) list;
}

(* A reason row's form on segments: no bits term ([Irow.of_raw] of it), bits blocks
   recognised, or a bits row left to the list path. *)
type kept_form = K_plain of Learned.Irow.t | K_bits of bsplit | K_list

(* A kept form, with what identifies the row it was made from; [k_nobase] when that row
   brought no derivation of its own ([r_base] = [None]), so that its derivation is its
   citation and nothing of the row itself is needed to state it (D-0358). *)
type kept = { k_cid : int; k_len : int; k_form : kept_form; k_nobase : bool }

(* D-0358: a row as [analyse_int] holds it, its terms behind a lazy value. A row fetched
   from the engine is there already ([Lazy.from_val]). A row whose form is KEPT ("THE
   REASON ROWS KEPT ON SEGMENTS") is not fetched at all: the analysis needs its form, its
   proof id and its length, which the kept entry holds, and its terms only for the
   premises (wanted under BAGUETTE_DEBUG or by a test) or a form made again, when the
   lazy value asks the engine for the row, the same row by [inst_row]'s contract. *)
type frow = {
  f_row : Propagator.pb_row Lazy.t;
  f_cid : int;
  f_len : int;
  f_base : bool;  (** [r_base] is [Some _] *)
}

let frow_of (r : Propagator.pb_row) =
  {
    f_row = Lazy.from_val r;
    f_cid = r.Propagator.r_cid;
    f_len = List.length r.Propagator.r_terms;
    f_base = Option.is_some r.Propagator.r_base;
  }

type memory = {
  mutable owner : Store.t option;
  row_len : (int, int) Hashtbl.t;
  fails : (int, int) Hashtbl.t;
  skip : (int, int) Hashtbl.t;
  kept : (int, kept) Hashtbl.t;
      (** D-0355: the reason rows kept on segments, by instance *)
  mutable kept_segs : int;  (** the segments they hold, against [kept_cap] *)
}

let memory =
  {
    owner = None;
    row_len = Hashtbl.create 64;
    fails = Hashtbl.create 16;
    skip = Hashtbl.create 16;
    kept = Hashtbl.create 64;
    kept_segs = 0;
  }

let memory_of store =
  (match memory.owner with
  | Some s when s == store -> ()
  | _ ->
      memory.owner <- Some store;
      Hashtbl.reset memory.row_len;
      Hashtbl.reset memory.fails;
      Hashtbl.reset memory.skip;
      Hashtbl.reset memory.kept;
      memory.kept_segs <- 0);
  memory

type t = {
  row : Learned.t;  (** the learned PB inequality *)
  derivation : Explanation.t;  (** the cutting-planes derivation of exactly [row] *)
  steps : int;  (** eliminations performed *)
  pivots : Lit.t list;  (** the literals eliminated, in order *)
  reduction_name : string;
  criterion_name : string;
  antecedents : int list;  (** constraint ids the derivation cites, first-seen order *)
  antecedent_rows : Learned.t list;
      (** the same rows as data, in the same order. Carried so that M2-L6's test (e)
          can brute-force the entailment -- "these premises imply this conclusion" --
          rather than take the [pol] on trust. A cutting-planes derivation is sound at
          EVERY 0-1 point, not only at the ladder-consistent ones, so that oracle is
          never vacuous even when the model itself is unsatisfiable.

          The LADDER rows a lift cites ([Ladder.lift], M2-L11) are in here too, and they
          must be. Without them the premise set is not ladder-closed, and the conclusion
          genuinely is not entailed by it -- which is the whole finding the ladder lift
          answers, restated as an oracle failure. *)
  ladder_rungs : int;
      (** ladder rows cited by [Ladder.lift] across all eliminations, i.e. how much of
          the reason came from the order encoding rather than from the model row. 0
          means this analysis is exactly the one it would be without the lift. *)
  bits_bridges : int;
      (** bridge and bound rows cited to instantiate bits blocks (D-0153), over the
          conflict row and every reason. 0 means no row of this analysis had a bits
          term. *)
  levels : int list;
      (** M2-L15: the decision levels this row's literals are falsified at, DESCENDING,
          level 0 dropped -- the same shape and ordering as [Analysis.decision_levels] so
          that the two can be compared without either side reordering. NOT A DEPENDENCY
          SET. See [row_levels] above and lib/core/search.ml's [pb_level_verdict]. *)
  asserting_level : int;
      (** M2-L15: the deepest level this row still asserts at. The SAT solver's backjump
          level, computed and deliberately not used. See [asserting_level] above. *)
  conflict_level : int;  (** the level the conflict was found at, for the comparison *)
}

type result = Learned_row of t | Fallback of fallback

(* Monomorphic tables for the analysis (M11-complexity-T4, D-0144): a literal keyed
   through [Lit.equal], an id through [Int.equal], never the polymorphic compare. *)
module Lit_tbl = Hashtbl.Make (struct
  type t = Lit.t

  let equal = Lit.equal
  let hash = Hashtbl.hash
end)

module Int_tbl = Hashtbl.Make (Int)

(* A question about literals, remembered for ONE ROW's literals by their physical
   identity, in row order (M11-complexity-T9, D-0157).

   Each elimination reads the row it holds several times over -- the pivot choice, the
   criterion's slack and its propagation test, the conflict check after the combination
   -- and each read asked [falsified_at] of every term again, through [fat_memo], whose
   key is a [Lit.t]: a hash of the literal's name and a [Lit.equal] in the bucket, four
   times per term per step. [Reduce] and [Ladder] likewise ask [falsified_before] of the
   reason's terms four or five times each. Every one of those reads walks the row's
   terms first to last and asks about [tm.lit], the very record the row holds, so the
   next literal asked is the one after the last one answered, or a few further on (a
   reduced row skips the terms it weakened away). A pointer comparison at most [window]
   places ahead finds it, and its answer is computed once per row instead of once per
   read. A literal found nowhere near -- the pivot built by [Lit.negate], a term a
   combination rebuilt -- is answered by [f] itself.

   The answers are [f]'s: [f] is a function of the literal for the whole call (the trail
   does not move while [analyse] runs, and a reason's predicate is frozen at its
   position, I-X6), so remembering an answer changes how often [f] runs and nothing
   else. *)
let window = 4

let row_memo (lits : Lit.t array) (f : Lit.t -> int) : Lit.t -> int =
  let n = Array.length lits in
  let unknown = min_int (* no answer of [f] here is min_int: a position, or 0/1 *) in
  let ans = Array.make n unknown in
  let cur = ref 0 in
  let rec find i k l =
    if k > window || i >= n then -1
    else if lits.(i) == l then i
    else find (i + 1) (k + 1) l
  in
  fun l ->
    let i = find !cur 0 l in
    let i = if i >= 0 then i else find 0 0 l in
    if i < 0 then f l
    else (
      cur := i + 1;
      let a = ans.(i) in
      if a <> unknown then a
      else
        let a = f l in
        ans.(i) <- a;
        a)

(* A predicate, through [row_memo]. *)
let row_memo_bool (lits : Lit.t array) (p : Lit.t -> bool) : Lit.t -> bool =
  let m = row_memo lits (fun l -> if p l then 1 else 0) in
  fun l -> m l = 1

(* The array is made with a STATIC literal and then filled, never with one of the row's
   own (D-0191). [Array.make] of more than 256 words whose initial
   value is a young block runs a whole minor collection first (the runtime will not
   create that many major-to-minor pointers at once), and a row's literals are young: a
   combination or [Learned.of_pb_row] has just built them. A conflict row over a few
   wide order-encoded terms is longer than that, so every analysis of one paid a minor
   collection here: on 2019_fox-geese-corn (3 000 nodes, no proof) 306 of the run's 1 509,
   a fifth of its promoted words, and 35 % of its samples under this function with the
   major slices they brought. [filler] is a constant the compiler places outside the
   heap, and every cell is overwritten before the array is read. *)
let filler : Lit.t = { Lit.v = Lit.Ge ("", 0); positive = true }

let lits_array (row : Learned.t) : Lit.t array =
  match Learned.terms row with
  | [] -> [||]
  | terms ->
      let a = Array.make (List.length terms) filler in
      List.iteri (fun i (tm : Learned.term) -> a.(i) <- tm.Learned.lit) terms;
      a

(* ------------------------------------------------------- reading a derivation *)

(* Every constraint id the derivation cites. The I-S4 discharge in the header is a claim
   about this list: it holds model-row ids and nothing else. Recursion is over the ADT
   rather than a catch-all, so a constructor added to [Explanation] stops compiling here
   and whoever adds it says what it cites. *)
let cited_ids (e : Explanation.t) : int list =
  (* Built reversed and turned round once, the ids taken in a table (M11-complexity-T4,
     D-0144); the same ids in the same first-seen order as the [List.mem]/[@] it was. *)
  let seen = Int_tbl.create 16 in
  let acc = ref [] in
  let add id =
    if not (Int_tbl.mem seen id) then (
      Int_tbl.replace seen id ();
      acc := id :: !acc)
  in
  let rec go (e : Explanation.t) =
    match e with
    | Explanation.Model_row id -> add id
    | Explanation.Combine _ -> Explanation.summands_iter summand e
    | Explanation.Cut { e1 = a; e2 = b; c1 = _; c2 = _; _ } ->
        go a;
        go b
    (* A RELEASED thunk (M11-complexity-T13, D-0168) has no tree: [force] builds it
       again from the closure, the same derivation (explanation.ml's header), and it is
       not kept. *)
    | Explanation.Deferred _ -> go (Explanation.force e)
    (* M8-bits-encoding-T3 (D-0134): a choice derivation cites its parts' rows. *)
    | Explanation.Resolve { parts; _ } -> List.iter go parts
    | Explanation.Decision _ | Explanation.Clause { lits = _; _ } | Explanation.Linear _
      ->
        ()
  and summand = function
    | Explanation.Term (_, e) -> go e
    | Explanation.Weaken _ -> ()
    | Explanation.Linear_term r -> List.iter go r.lt_cited
    (* D-0275: a run of row citations cites every row of it, in order *)
    | Explanation.Rows { first; last } -> Explanation.iter_rows add first last
    (* A [Defining] cites the id of the line establishing a literal, resolved from
       [Justify]'s claim index at emit time (M4-T7 let an explanation ask for that id) --
       which is exactly the trace-line citation the I-S4 discharge above says this module
       never makes, and which this function could not report even if it did. Nothing here
       builds one; if that changes, the discharge has to be rewritten before this case
       can. *)
    | Explanation.Defining (_, l) ->
        invalid_arg
          (Printf.sprintf
             "Pb_analysis.cited_ids: a Defining summand (%s) cites a line resolved at \
              emit time, not a model row. See the I-S4 discharge in this module's \
              header."
             (Lit.to_string l))
  in
  go e;
  List.rev !acc

(* ------------------------------------------------------- the loop *)

let coeff_of (row : Learned.t) (l : Lit.t) =
  List.find_map
    (fun (tm : Learned.term) ->
      if Lit.equal tm.Learned.lit l then Some tm.Learned.coeff else None)
    (Learned.terms row)

exception Give_up of fallback

(* Whether [antecedents] and [antecedent_rows] list the premises of a DERIVED reason row
   (D-0321, [Propagator.pb_base]): the .opb rows its own derivation cites, a capacity row
   and ladder rungs by the hundred for a window of cumulative. Nothing in a solve reads
   them (the learned row's derivation cites those rows itself, and [cited_ids] reads the
   derivation), and building them was 0.6 ms a learned row on an rcpsp instance. So they
   are listed under BAGUETTE_DEBUG and for a test that sets this, which is where the
   entailment oracle reads them, and left out otherwise. *)
let report_derived_premises = ref false

(* The diagnosis (BAGUETTE_DIAG=1, D-0315): what the analysis did and where its time went,
   one `diag: pb` line and one `diag: pb-cpu` line on stderr at exit. The counters are
   lib/core/counters.ml's [pb_diag]. Counted always (a few increments per elimination),
   the clock read only under the switch, two [Sys.time] reads per phase. Nothing here is
   read back by the analysis. *)
let diag_on =
  match Sys.getenv_opt "BAGUETTE_DIAG" with Some ("1" | "on") -> true | _ -> false

let pd = Counters.c.Counters.pb_diag

let phase_names =
  [|
    "conflict_row";
    "pivot";
    "reason_row";
    "instantiate";
    "reduce";
    "postcondition";
    "lift";
    "combine";
    "slack";
    "derivation";
    "criterion";
    "finish";
    "introduce";
  |]

let ph_conflict_row = 0
and ph_pivot = 1
and ph_reason_row = 2
and ph_instantiate = 3
and ph_reduce = 4
and ph_postcondition = 5
and ph_lift = 6
and ph_combine = 7
and ph_slack = 8
and ph_derivation = 9
and ph_criterion = 10
and ph_finish = 11
and ph_introduce = 12

let fallback_names =
  [|
    "no_row";
    "not_conflicting";
    "overflow";
    "pivot_not_in_reason";
    "no_pivot";
    "reduction_declined";
    "postcondition_failed";
    "nothing_to_learn";
    "diverged";
    "stopped";
    "too_long";
    "mixed_row";
    "gated";
    "over_budget";
  |]

let fallback_index = function
  | No_row _ -> 0
  | Not_conflicting -> 1
  | Overflow _ -> 2
  | Pivot_not_in_reason -> 3
  | No_pivot -> 4
  | Reduction_declined -> 5
  | Postcondition_failed _ -> 6
  | Nothing_to_learn -> 7
  | Diverged _ -> 8
  | Stopped -> 9
  | Too_long _ -> 10
  | Mixed_row _ -> 11
  | Gated -> 12
  | Over_budget _ -> 13

(* D-0332: DERIVED reason rows ([Propagator.pb_base]: cumulative's, all_different's,
   global_cardinality's) a step was offered, how many it used rather than replacing by the
   entry's clause (their reduction met its postcondition), and the derived rows a conflict
   started from. One `diag: pb-derived` line at exit under the switch; read by nothing. *)
let derived_offered = ref 0
let derived_used = ref 0
let derived_conflicts = ref 0

(* D-0355: the reasons [analyse_int] prepares, by path, under BAGUETTE_DIAG: on the list
   path (a row with a bits term, [Ladder.instantiate] then [reduce_or_lift]) how many, their
   terms as the propagator gave them, their bits terms, how many needed the ladder lift;
   on segments how many and their terms. Read by nothing; one `diag: pb-reasons` line at
   exit. *)
let rs_list = ref 0
let rs_list_terms = ref 0
let rs_list_bits = ref 0
let rs_list_lifted = ref 0
let rs_list_ok = ref 0
let rs_int = ref 0
let rs_int_terms = ref 0
let rs_bits_int = ref 0

let () =
  if diag_on then
    at_exit (fun () ->
        if !rs_list + !rs_int > 0 then
          Printf.eprintf
            "diag: pb-reasons list=%d list_terms=%d list_bits=%d list_ok=%d \
             list_lifted=%d int=%d int_terms=%d bits_int=%d\n\
             %!"
            !rs_list !rs_list_terms !rs_list_bits !rs_list_ok !rs_list_lifted !rs_int
            !rs_int_terms !rs_bits_int)

(* D-0377: the rows the analysis learned, by length, under BAGUETTE_DIAG: over 50 terms
   (the default caps', BAGUETTE_PB_MAX_TERMS and BAGUETTE_PB_PROPAGATE_MAX) and over 100.
   Counted where the diag already measures the row's length; one `diag: pb-long` line at
   exit. Read by nothing. *)
let long_over_50 = ref 0
let long_over_100 = ref 0

let () =
  if diag_on then
    at_exit (fun () ->
        if !long_over_50 > 0 then
          Printf.eprintf "diag: pb-long over_50=%d over_100=%d\n%!" !long_over_50
            !long_over_100)

let () =
  if diag_on then
    at_exit (fun () ->
        if !derived_offered + !derived_conflicts > 0 then
          Printf.eprintf "diag: pb-derived offered=%d used=%d conflicts=%d\n%!"
            !derived_offered !derived_used !derived_conflicts)

(* [f ()], its CPU time added to phase [ph] under the switch, a raise included. *)
let timed ph f =
  if not diag_on then f ()
  else
    let t0 = Sys.time () in
    match f () with
    | v ->
        pd.Counters.pd_cpu.(ph) <- pd.Counters.pd_cpu.(ph) +. (Sys.time () -. t0);
        v
    | exception e ->
        pd.Counters.pd_cpu.(ph) <- pd.Counters.pd_cpu.(ph) +. (Sys.time () -. t0);
        raise e

let () =
  if diag_on then
    at_exit (fun () ->
        let open Counters in
        if pd.pd_calls > 0 then (
          Printf.eprintf
            "diag: pb calls=%d learned=%d genuine=%d asserting=%d conflicting=%d \
             norow_conflict=%d norow_first=%d steps=%d steps_wasted=%d terms=%d \
             terms_wasted=%d row_terms=%d row_max=%d conflict_terms=%d lifts=%d \
             cpu_learned=%.3f cpu_fallback=%.3f fallbacks=%s\n"
            pd.pd_calls pd.pd_learned pd.pd_genuine pd.pd_asserting pd.pd_conflicting
            pd.pd_norow_conflict pd.pd_norow_first pd.pd_steps pd.pd_steps_wasted
            pd.pd_terms pd.pd_terms_wasted pd.pd_row_terms pd.pd_row_max
            pd.pd_conflict_terms pd.pd_lifts pd.pd_cpu_learned pd.pd_cpu_fallback
            (String.concat ","
               (List.filter_map
                  (fun i ->
                    if pd.pd_fb.(i) = 0 then None
                    else Some (Printf.sprintf "%s:%d" fallback_names.(i) pd.pd_fb.(i)))
                  (List.init (Array.length fallback_names) Fun.id)));
          Printf.eprintf "diag: pb-cpu %s\n%!"
            (String.concat " "
               (List.mapi
                  (fun i n -> Printf.sprintf "%s=%.3f" n pd.pd_cpu.(i))
                  (Array.to_list phase_names)))))

(* Eliminate the pivot by linear combination and reduction.

   [row_of] is [Engine.row_of] partially applied -- the instance's PB row, or [None]. It
   is passed rather than the engine for the reason lib/core/analysis.ml passes [scope_of]:
   this module is shown two narrow questions about the engine and cannot reach anything
   else.

   [name_of] is only for the [No_row] message and may answer anything; a fallback reason
   nobody can read is a counter with no diagnosis behind it. *)
(* BAGUETTE_PB_ONLY (D-0328). Is [p], made true by the trail entry [e], the entry's own
   bound (the new lower bound [x >= lo], or the new upper bound [x <= hi]), or a weaker
   rung of the same variable that the order ladder gives from it? A weaker rung can be
   resolved on even when [e] is a decision: its reason is the ladder clause
   [p \/ ~claim], which [Search.pb_entry_clause] writes. That merges the rungs one
   entry falsified onto the entry's own literal, as the clause walk merges a weaker fact
   into a stronger one; without it a row keeps several rungs of the decision variable
   at the conflict level, none of them resolvable, and the analysis stops on [No_pivot].
   A value or bit literal counts as the claim. *)
let is_bound_claim (e : Store.entry) (p : Lit.t) =
  match p.Lit.v with
  | Lit.Ge (_, k) ->
      if p.Lit.positive then k >= Domain.lo e.Store.now
      else k - 1 <= Domain.hi e.Store.now
  | Lit.Eq _ | Lit.Bit _ -> true

(* THE REDUCTION OF A REASON, with the ladder lift as its retry (M2-L6, M2-L11): one
   attempt at [reduction] on [r] for the pivot [p] under the frozen predicate [falsified],
   its postcondition checked; when it fails, the row lifted onto [p] by its ladder chain
   ([Ladder.lift]) and the reduction tried again. Raises [Give_up] with the FIRST failure
   when neither works. Shared by the list loop ([analyse_core]'s [prepare]) and the
   integer loop of D-0337, so the two reduce a reason by one rule. *)
let reduce_or_lift ~stop ~ladder_id ~break_ladder ~(reduction : Reduce.t) (r : Learned.t)
    (p : Lit.t) (falsified : Lit.t -> bool) =
  (* One attempt at the reduction, as a result rather than a raise, so that the
     M2-L11 ladder lift below can be a RETRY on the same pivot instead of a second
     copy of this block. *)
  let attempt candidate =
    let v = { Reduce.row = candidate; pivot = p; falsified } in
    match timed ph_reduce (fun () -> reduction.Reduce.reduce v) with
    | None -> Error Reduction_declined
    | Some o ->
        if timed ph_postcondition (fun () -> Reduce.postcondition_holds reduction v o)
        then Ok o
        else
          Error
            (Postcondition_failed
               (Reduce.slack o.Reduce.reduced ~falsified, o.Reduce.divisor))
  in
  (* The ladder lift (lib/core/ladder.ml, M2-L11) is a RETRY. The bare model row
     often does NOT PB-propagate the pivot our integer propagator legitimately
     deduced, because the strength is in the order encoding's ladder implications
     and those are separate .opb rows (D-0028). The bare row is tried FIRST and
     unchanged -- so a conflict the bare row handles takes exactly the derivation it
     would take without the lift, and the lift is purely additive -- and the lift is
     the retry when it fails.

     A lift that does not help is not an error: the ORIGINAL failure is reported, so
     [pb_fallback_rev]'s diagnosis still names the condition that actually stopped
     the reduction rather than the rescue that also did not. *)
  match attempt r with
  | Ok o -> (o, (fun e -> e), None)
  | Error e0 -> (
      let lifted =
        try
          timed ph_lift (fun () ->
              Ladder.lift ~stop ~row:r ~pivot:p ~falsified ~ladder_id ())
        with
        | Checked.Overflow m -> raise (Give_up (Overflow m))
        | Ladder.Stopped -> raise (Give_up Stopped)
      in
      match lifted with
      | None -> raise (Give_up e0)
      | Some lt -> (
          match attempt lt.Ladder.lifted with
          | Ok o -> (o, Ladder.derive ~break:break_ladder lt, Some lt)
          | Error _ -> raise (Give_up e0)))

let analyse_core ?(stop = fun () -> false) ?(bits = Ladder.no_bits)
    ?(entry_clause = fun ~at:_ ~pivot:_ -> None) ?(conflict_clause = fun () -> None)
    ?(pb_only = false) store (c : Store.conflict)
    ~(row_of : ?query:Propagator.row_query -> int -> Propagator.pb_row option)
    ~(name_of : int -> string) ~(ladder_id : string -> int -> int option)
    ~(break_ladder : bool) ~(reduction : Reduce.t) ~(criterion : criterion) : result =
  let conflict_level = Store.level store in
  let max_steps = Store.trail_length store + 1 in
  (* Under BAGUETTE_PB_ONLY (D-0328) the caller forces the TRUE slack: a literal nothing
     falsifies counts in the slack at every level, as the definition of slack says. The
     default reads it at level 0, which makes a row look conflicting at every level and
     stops the criterion after one elimination (D-0315 section 7 found it and kept it as a
     switch, measured on the search that does not jump). *)
  let true_slack = pb_only || !true_slack_setting and budget = !budget_setting in
  (* The trail does not move while [analyse] runs, so [falsified_at] is a pure function
     of the literal for the whole call; asked once per term per step by the pivot and
     once per term per criterion check by [level_of], it is memoised here (M6-T9).
     [Lit.t] holds no closure and nothing mutable, so structural hashing is sound; the
     table is only ever looked up, never iterated, so no emitted byte depends on its
     order. It is keyed through [Lit.equal] rather than the polymorphic compare of a
     plain [Hashtbl] (M11-complexity-T4, D-0144); [Lit.equal] is structural equality on
     the same record, so the same lookups hit.

     The table made here is replaced, empty, by one sized at the conflict row once that
     row is known and longer than 64 (below), because a table that grows re-hashes every
     literal it holds at each doubling: a third of the memo's cost on
     2019_fox-geese-corn, some of whose conflict rows run past 256 literals (see
     [lits_array]; D-0191). Nothing reads it before then. *)
  let fat_memo = ref (Lit_tbl.create 64) in
  let var_named = var_named_last store in
  let falsified_at store l =
    match Lit_tbl.find_opt !fat_memo l with
    | Some i -> i
    | None ->
        (* --time-limit per literal looked up (D-0299): the conflict row's slack, read
           before the first elimination, looks up every literal of a row that can hold
           millions (a liner-sf objective: 9.6 s between two asks of the stop). *)
        Baguette_proof.Deadline.poll 1;
        let i = falsified_at_with ~var_named store l in
        Lit_tbl.add !fat_memo l i;
        i
  in
  (* The ids [antecedents] already holds, so that the dedup below is a lookup instead of
     a [List.mem] over the list so far (D-0144). *)
  let cited = Int_tbl.create 16 in
  (* [antecedents], [rows] and [pivots] are carried REVERSED through the loop and turned
     round once when it stops (M11-complexity-T4, D-0144: they were appended with [@],
     quadratic in the steps); [cited] holds the ids taken. *)
  let add (antecedents, rows) cid r =
    if Int_tbl.mem cited cid then (antecedents, rows)
    else (
      Int_tbl.replace cited cid ();
      (cid :: antecedents, r :: rows))
  in
  (* A row with a bits term is INSTANTIATED before anything resolves on it (D-0153) --
     every bits block replaced through its bridge at the bound in force under [falsified],
     or at [pivot]'s own atom for the pruned block (lib/core/ladder.ml, "The bits arm"). A
     row with none is returned as it is, with the model row as its derivation, which is
     every row at [--bits-above none]: the analysis is then the one it would be without
     the bits arm, line for line.
     The rows added are returned as [(id, row)] premises. *)
  let bridges = ref 0 in
  (* [row_of] under BAGUETTE_PB_BUDGET: the terms of every row fetched and of every
     combination are counted, and the analysis gives up when they pass the budget, BEFORE
     building a row whose length is already known to pass it. *)
  let mem = memory_of store in
  let spent = ref 0 in
  let spend n =
    spent := !spent + n;
    if budget > 0 && !spent > budget then raise (Give_up (Over_budget !spent))
  in
  let row_of ~query id =
    (if budget > 0 then
       match Hashtbl.find_opt mem.row_len id with
       | Some n when n >= 0 && !spent + n > budget ->
           raise (Give_up (Over_budget (!spent + n)))
       | _ -> ());
    match row_of ~query id with
    | None ->
        Hashtbl.replace mem.row_len id (-1);
        None
    | Some r as row ->
        let n = List.length r.Propagator.r_terms in
        Hashtbl.replace mem.row_len id n;
        spend n;
        row
  in
  (* For the diagnosis: eliminations done and terms read by them, in this call. *)
  let nsteps = ref 0 and work = ref 0 in
  (* D-0321: a DERIVED reason row ([Propagator.pb_base], cumulative's cleared capacity
     row) brings its own derivation, and its premises are the .opb rows that derivation
     cites; every other row is its own premise and its derivation is its citation. *)
  let base_of (r : Propagator.pb_row) =
    match r.Propagator.r_base with
    | Some b -> b.Propagator.b_expl
    | None -> Explanation.model_row r.Propagator.r_cid
  in
  (* A derived row's premises are asked for only if a row is learned: a list per fetch
     (a capacity row and the rungs of its clearing) is work an analysis that falls back
     would have done for nothing. They are added after the others, in fetch order. *)
  let late = ref [] in
  let add_premises acc (r : Propagator.pb_row) r0 =
    match r.Propagator.r_base with
    | None -> add acc r.Propagator.r_cid r0
    | Some b ->
        late := b.Propagator.b_premises :: !late;
        acc
  in
  let with_late acc =
    if not (!report_derived_premises || Debug.enabled) then acc
    else
      List.fold_left
        (fun acc premises ->
          List.fold_left
            (fun acc (pr : Propagator.pb_row) ->
              add acc pr.Propagator.r_cid (Learned.of_pb_row pr))
            acc (Lazy.force premises))
        acc (List.rev !late)
  in
  let instantiated r0 ~from ~pivot ~falsified =
    if not (Ladder.has_bits r0) then (r0, base_of from, [])
    else
      match Ladder.instantiate ~bits ~row:r0 ~pivot ~falsified with
      | Error m -> raise (Give_up (Mixed_row m))
      | Ok i ->
          bridges := !bridges + List.length i.Ladder.added;
          ( i.Ladder.inst,
            Ladder.derive_instantiated i (base_of from),
            List.map (fun (_, id, r) -> (id, r)) i.Ladder.added )
  in
  (* A row is read through [row_memo] over its own literals -- [at_of] below -- built
     once per row and shared by every read of it: the pivot choice, the conflict check
     after the combination that made it, and the criterion's view (D-0157). The view's
     [c_level_of] is [falsified_at]'s level. *)
  let at_of row = row_memo (lits_array row) (falsified_at store) in
  let view row at_of steps =
    {
      c_row = row;
      c_conflict_level = conflict_level;
      c_steps = steps;
      c_level_of =
        (fun l ->
          let at = at_of l in
          if at = Store.no_support then if true_slack then max_int else 0
          else Store.level_of_index store at);
    }
  in
  (* The literal to resolve on: falsified, established at the conflict level by an entry
     that rests on facts (a decision rests on none and is never resolved away -- the same
     root rule lib/core/analysis.ml states), and the most RECENT such, which is what makes
     the walk terminate: every elimination's pivot is strictly below the last. Returned
     with its coefficient in the row (D-0157): a row names a literal once
     ([Learned.make]), so this is the coefficient [coeff_of row l] would find by a second
     scan of the row. *)
  (* Can the entry at [at] be resolved on for the row literal [l]: it has a reason, or
     under BAGUETTE_PB_ONLY [~l] is a weaker rung than its bound ([is_bound_claim]). *)
  let resolvable at l =
    let e = Store.trail_entry store at in
    (not (Reason.is_empty e.Store.reason))
    || (pb_only && not (is_bound_claim e (Lit.negate l)))
  in
  let pivot_of row at_of =
    List.fold_left
      (fun best (tm : Learned.term) ->
        let l = tm.Learned.lit in
        let at = at_of l in
        if at = Store.no_support then best
        else if Store.level_of_index store at <> conflict_level then best
        else if not (resolvable at l) then best
        else
          match best with
          | Some (_, b, _) when b >= at -> best
          | _ -> Some (l, at, tm.Learned.coeff))
      None (Learned.terms row)
  in
  (* THE FAST READ of a row (D-0315), for [assertive_slack]. See the header, "One pass per
     row". [conf_at l] is the trail position at which [l] became falsified when that is
     at the conflict level, and -1 otherwise. [fast] says when the shortcut below is the
     generic answer: a literal's level is the level of the entry that established the
     bound falsifying it, an entry not later than the one behind the variable's current
     bound on that side ([Store.hi_support], [Store.lo_support]), so when THAT entry is
     below the conflict level the literal is not at the conflict level, and one load per
     variable answers for its whole run of literals. The generic read reports a literal
     its declared domain falsifies at position 0, so the shortcut is not taken when
     position 0 is itself at the conflict level. *)
  let fast =
    criterion == assertive_slack && conflict_level >= 1
    && Store.trail_length store > 0
    && Store.level_of_index store 0 <> conflict_level
  in
  (* [conf_at l] as above, or -2 for a literal that is not falsified at all, which only
     BAGUETTE_PB_SLACK=true tells apart. *)
  let conf_at =
    let last = ref "" and lo_cl = ref false and hi_cl = ref false in
    let lo = ref min_int and hi = ref max_int in
    let at_cl p =
      p <> Store.no_support && Store.level_of_index store p = conflict_level
    in
    fun (l : Lit.t) ->
      match l.Lit.v with
      | Lit.Eq _ | Lit.Bit _ -> if true_slack then -2 else -1
      | Lit.Ge (name, k) ->
          if not (name == !last) then (
            last := name;
            match Store.var_named store name with
            | None ->
                lo_cl := false;
                hi_cl := false;
                lo := min_int;
                hi := max_int
            | Some v ->
                lo_cl := at_cl (Store.lo_support store v);
                hi_cl := at_cl (Store.hi_support store v);
                if true_slack then (
                  let d = Store.get store v in
                  lo := Domain.lo d;
                  hi := Domain.hi d));
          if true_slack && if l.Lit.positive then !hi >= k else !lo < k then -2
          else if if l.Lit.positive then !hi_cl else !lo_cl then
            (* Not through [fat_memo]: the hash of the literal costs more than the
               bound history's answer. *)
            let at = falsified_at_with ~var_named store l in
            if at_cl at then at else -1
          else -1
  in
  (* One pass: the pivot [pivot_of] finds and, from the second row on, what
     [assertive_slack] reads, the sum and the largest of the coefficients falsified at
     the conflict level. The sum is [slack_at]'s, added in the same order through
     [Checked], so it raises where [slack_at] raised. *)
  let scan row ~steps =
    let best = ref None and sum = ref 0 and largest = ref 0 and free = ref 0 in
    List.iter
      (fun (tm : Learned.term) ->
        Baguette_proof.Deadline.poll 1;
        let at = conf_at tm.Learned.lit in
        if at = -2 then (
          (* Not falsified: in the slack at every level (BAGUETTE_PB_SLACK=true). *)
          free := Checked.add !free tm.Learned.coeff;
          if steps >= 1 then (
            sum := Checked.add !sum tm.Learned.coeff;
            if tm.Learned.coeff > !largest then largest := tm.Learned.coeff))
        else if at >= 0 then (
          if steps >= 1 then (
            sum := Checked.add !sum tm.Learned.coeff;
            if tm.Learned.coeff > !largest then largest := tm.Learned.coeff);
          if resolvable at tm.Learned.lit then
            match !best with
            | Some (_, b, _) when b >= at -> ()
            | _ -> best := Some (tm.Learned.lit, at, tm.Learned.coeff)))
      (Learned.terms row);
    (* With the literals that are not falsified counted, the conflict check is a real
       one: what they sum to must stay below the degree. *)
    if true_slack && not (Checked.sub !free (Learned.degree row) < 0) then
      raise (Give_up Not_conflicting);
    (!best, !sum, !largest)
  in
  let step row pivot expl steps pivots antecedents rows lifts =
    match pivot with
    | None -> raise (Give_up No_pivot)
    | Some (l, at, a) ->
        let e = Store.trail_entry store at in
        (* The pivot in the REASON is the complement: the conflict row carries [l]
           falsified, and the entry propagated [~l] true. *)
        let p = Lit.negate l in
        (* Everything below that depends on the reason row, as one function of it, so
           that under BAGUETTE_PB_ONLY (D-0328) a model row whose reduction fails can be
           replaced by the entry's clause, which always propagates the pivot with slack 0
           under the frozen assignment ([Search.pb_entry_clause]). *)
        let prepare ?(clause = false) ((reason_row : Propagator.pb_row), r0) =
          (* Frozen at the propagation, not at the conflict. This is the I-X6 discharge and
             the header says why it cannot be the conflict-time predicate. A CLAUSE reason
             (BAGUETTE_PB_ONLY) is read just AFTER the entry: a ladder clause
             [p \/ ~claim] rests on the entry's own bound, which is unassigned before it,
             and "after" also leaves a facts clause with slack 0 ([p] true, every other
             literal falsified before the entry). *)
          let falsified_at_prop =
            falsified_before store ~at:(if clause then at + 1 else at)
          in
          (* D-0153: the reason's bits blocks, at the bounds the propagation read and at
             the pivot's own atom. [r] is [r0] when it has none. *)
          let r, base, bridge_rows =
            timed ph_instantiate (fun () ->
                instantiated r0 ~from:reason_row ~pivot:(Some p)
                  ~falsified:falsified_at_prop)
          in
          (* D-0157: the same predicate, remembered for [r]'s literals, which [Reduce] and
             [Ladder.lift] read term by term several times over. *)
          let falsified = row_memo_bool (lits_array r) falsified_at_prop in
          if coeff_of r p = None then raise (Give_up Pivot_not_in_reason);
          let o, wrap, lift =
            reduce_or_lift ~stop ~ladder_id ~break_ladder ~reduction r p falsified
          in
          (reason_row, r0, r, base, bridge_rows, o, wrap, lift)
        in
        let as_clause f =
          match entry_clause ~at ~pivot:p with
          | Some c -> prepare ~clause:true (c, Learned.of_pb_row c)
          | None -> raise (Give_up f)
        in
        let reason_row, r0, r, base, bridge_rows, o, wrap, lift =
          match
            timed ph_reason_row (fun () ->
                (* D-0321: the question names the entry and the literal it made true,
                   for a family whose row depends on the pruning. *)
                let query =
                  { Propagator.q_at = at; q_pivot = Some p; q_pb_only = pb_only }
                in
                row_of ~query e.Store.prop)
          with
          | Some r -> (
              let derived = Option.is_some r.Propagator.r_base in
              if derived then incr derived_offered;
              try
                let prepared = prepare (r, Learned.of_pb_row r) in
                if derived then incr derived_used;
                prepared
              with
              | Give_up
                  (( Postcondition_failed _ | Reduction_declined | Pivot_not_in_reason
                   | Mixed_row _ ) as f)
              ->
                as_clause f)
          | None -> (
              (* BAGUETTE_PB_ONLY (D-0328): the entry's reason as the clause "its facts
                 imply the pivot"; without it, the fallback. *)
              try as_clause (No_row (name_of e.Store.prop))
              with Give_up (No_row _) as x ->
                if steps = 0 then
                  pd.Counters.pd_norow_first <- pd.Counters.pd_norow_first + 1;
                raise x)
        in
        (* I-X8 / D-0029: [Learned.combine] multiplies through [Checked], which RAISES
           past the cap. Caught here and turned into a fallback -- never wrapped, and
           never allowed to abandon the solve. [a] is the pivot's coefficient in [row],
           from [pivot_of]. *)
        let row' =
          try timed ph_combine (fun () -> Learned.combine row 1 o.Reduce.reduced a)
          with Checked.Overflow m -> raise (Give_up (Overflow m))
        in
        if budget > 0 then spend (List.length (Learned.terms row'));
        if diag_on then (
          let n = List.length (Learned.terms row) + List.length (Learned.terms r) in
          work := !work + n;
          pd.Counters.pd_terms <- pd.Counters.pd_terms + n);
        (* D-0044's named condition, checked every step. See the header on why it should
           not fire for the reductions that exist today and is checked anyway. *)
        (* No literal is falsified above the conflict level, so [slack_at] at that level
           sums nothing and is minus the degree. The fast read says so directly. *)
        let reader' =
          if fast then (
            (* Under BAGUETTE_PB_SLACK=true the next [scan] makes the check. *)
            if (not true_slack) && not (Checked.sub 0 (Learned.degree row') < 0) then
              raise (Give_up Not_conflicting);
            None)
          else
            let at_of' = at_of row' in
            let v' = view row' at_of' (steps + 1) in
            if not (timed ph_slack (fun () -> slack_at v' conflict_level < 0)) then
              raise (Give_up Not_conflicting);
            Some at_of'
        in
        let expl' =
          timed ph_derivation (fun () ->
              Explanation.combine
                [
                  Explanation.term 1 expl;
                  Explanation.term a (o.Reduce.derive (wrap base));
                ]
                1)
        in
        (* The model row is the premise as the .opb holds it ([r0]), and the bridges a
           bits block was instantiated through are premises beside it. *)
        let acc = add_premises (antecedents, rows) reason_row r0 in
        let acc = List.fold_left (fun acc (cid, br) -> add acc cid br) acc bridge_rows in
        (* The ladder rows are PREMISES of this derivation and are recorded as such. The
           entailment oracle reads [antecedent_rows], and a premise it was not shown is a
           premise it would wrongly report the conclusion as independent of. *)
        let antecedents, rows =
          match lift with
          | None -> acc
          | Some lt ->
              List.fold_left (fun acc (cid, lr) -> add acc cid lr) acc lt.Ladder.rows
        in
        let lifts =
          match lift with None -> lifts | Some lt -> lifts + lt.Ladder.rungs
        in
        nsteps := steps + 1;
        (row', reader', expl', l :: pivots, antecedents, rows, lifts)
  in
  try
    let conflict_row, row0_opb =
      timed ph_conflict_row (fun () ->
          match
            row_of
              ~query:{ Propagator.q_at = -1; q_pivot = None; q_pb_only = pb_only }
              c.Store.c_prop
          with
          | None -> (
              (* BAGUETTE_PB_ONLY (D-0328): the conflict's facts as the clause that
                 refutes them, written by the caller. *)
              match conflict_clause () with
              | Some r -> (r, Learned.of_pb_row r)
              | None ->
                  pd.Counters.pd_norow_conflict <- pd.Counters.pd_norow_conflict + 1;
                  raise (Give_up (No_row (name_of c.Store.c_prop))))
          | Some r ->
              if Option.is_some r.Propagator.r_base then incr derived_conflicts;
              (r, Learned.of_pb_row r))
    in
    (* D-0153: the conflict row's bits blocks, at the bounds in force at the conflict. *)
    let row0, expl0, bridge_rows0 =
      timed ph_instantiate (fun () ->
          instantiated row0_opb ~from:conflict_row ~pivot:None
            ~falsified:(falsified_before store ~at:(Store.trail_length store)))
    in
    (* If our reconstruction of the conflicting row is not actually conflicting, the row
       we built is not the row the store conflicted on. That is a real disagreement and it
       falls back rather than deriving from a premise the search does not share. *)
    let reader0 =
      if fast then (
        if diag_on then
          pd.Counters.pd_conflict_terms <-
            pd.Counters.pd_conflict_terms + List.length (Learned.terms row0);
        if (not true_slack) && not (Checked.sub 0 (Learned.degree row0) < 0) then
          raise (Give_up Not_conflicting);
        None)
      else
        let lits0 = lits_array row0 in
        if Array.length lits0 > 64 then fat_memo := Lit_tbl.create (Array.length lits0);
        let at_of0 = row_memo lits0 (falsified_at store) in
        if diag_on then
          pd.Counters.pd_conflict_terms <-
            pd.Counters.pd_conflict_terms + Array.length lits0;
        if
          not
            (timed ph_slack (fun () -> slack_at (view row0 at_of0 0) conflict_level < 0))
        then raise (Give_up Not_conflicting);
        Some at_of0
    in
    let rec loop row reader expl steps pivots antecedents rows lifts =
      (if !max_terms > 0 then
         let n = List.length (Learned.terms row) in
         if n > !max_terms then raise (Give_up (Too_long n)));
      (* The criterion's answer and the pivot. The fast read gives both in one pass; the
         generic one asks the criterion, and finds the pivot only if it goes on. The
         reader of the row is built when something needs every literal's level: the
         generic read, and the levels of a row that is learned. *)
      let reader = lazy (match reader with Some r -> r | None -> at_of row) in
      let stops, pivot =
        if fast then (
          let best, sum, largest = timed ph_criterion (fun () -> scan row ~steps) in
          let stops =
            steps >= 1
            &&
            let s = Checked.sub sum (Learned.degree row) in
            s < 0 || largest > s
          in
          Debug.check "D-0315: the fast read of a row agrees with the generic one"
            (fun () ->
              let r = at_of row in
              let same_pivot =
                match (best, pivot_of row r) with
                | None, None -> true
                | Some (l, at, a), Some (l', at', a') ->
                    Lit.equal l l' && at = at' && a = a'
                | _ -> false
              in
              same_pivot && Bool.equal stops (criterion.stop (view row r steps)));
          (stops, lazy best))
        else
          let at_of_row = Lazy.force reader in
          ( timed ph_criterion (fun () -> criterion.stop (view row at_of_row steps)),
            lazy (timed ph_pivot (fun () -> pivot_of row at_of_row)) )
      in
      if stops then (
        if steps = 0 then raise (Give_up Nothing_to_learn)
        else
          timed ph_finish @@ fun () ->
          let at_of_row = Lazy.force reader in
          let v = view row at_of_row steps in
          if diag_on then (
            (* The slack with the literals that are not falsified at all counted in, at
               the conflict and with the conflict level undone. *)
            let sum lvl =
              List.fold_left
                (fun acc (tm : Learned.term) ->
                  let at = at_of_row tm.Learned.lit in
                  if at <> Store.no_support && Store.level_of_index store at <= lvl then
                    acc
                  else acc + tm.Learned.coeff)
                0 (Learned.terms row)
              - Learned.degree row
            in
            let s = sum (conflict_level - 1) in
            if sum conflict_level < 0 then
              pd.Counters.pd_conflicting <- pd.Counters.pd_conflicting + 1;
            if
              s < 0
              || List.exists
                   (fun (tm : Learned.term) ->
                     let at = at_of_row tm.Learned.lit in
                     (at = Store.no_support
                     || Store.level_of_index store at > conflict_level - 1)
                     && tm.Learned.coeff > s)
                   (Learned.terms row)
            then pd.Counters.pd_asserting <- pd.Counters.pd_asserting + 1);
          let premises = lazy (with_late (antecedents, rows)) in
          Learned_row
            {
              row;
              derivation = expl;
              steps;
              pivots = List.rev pivots;
              reduction_name = reduction.Reduce.name;
              criterion_name = criterion.crit_name;
              antecedents = List.rev (fst (Lazy.force premises));
              antecedent_rows = List.rev (snd (Lazy.force premises));
              ladder_rungs = lifts;
              bits_bridges = !bridges;
              (* M2-L15, from the FROZEN view and at the moment the criterion stopped --
                 not recomputed later against a store that has moved (I-X6). *)
              levels = row_levels v;
              asserting_level = asserting_level v;
              conflict_level;
            })
      else if steps >= max_steps then raise (Give_up (Diverged steps))
      else if stop () then raise (Give_up Stopped)
      else
        let row', reader', expl', pivots', antecedents', rows', lifts' =
          step row (Lazy.force pivot) expl steps pivots antecedents rows lifts
        in
        loop row' reader' expl' (steps + 1) pivots' antecedents' rows' lifts'
    in
    let antecedents0, rows0 =
      List.fold_left
        (fun acc (cid, br) -> add acc cid br)
        (add_premises ([], []) conflict_row row0_opb)
        bridge_rows0
    in
    loop row0 reader0 expl0 0 [] antecedents0 rows0 0
  with
  | Give_up f ->
      pd.Counters.pd_steps_wasted <- pd.Counters.pd_steps_wasted + !nsteps;
      pd.Counters.pd_terms_wasted <- pd.Counters.pd_terms_wasted + !work;
      Fallback f
  (* Anything that overflows anywhere in the walk is a fallback, never an abandoned
     solve. The combination and the ladder lift are wrapped above, but the SLACK of a
     combined row is a sum too, and the criterion asks for it on every step ([slack_at]
     via [stop]/[asserts_at]). On 2014_rectangle-packing (MiniZinc Challenge) that sum
     passed 2^62 and the raise reached bin/main.ml's internal-overflow arm, exit 4,
     ending the run, before this catch existed (M6-T9). *)
  | Checked.Overflow m -> Fallback (Overflow m)

(* ===========================================================================
   THE INTEGER LOOP (D-0337, under BAGUETTE_PB_ONLY only, unless BAGUETTE_PB_TERMS=lits)
   ===========================================================================

   The same analysis as [analyse_core] under BAGUETTE_PB_ONLY (the true slack,
   [assertive_slack], every reason a PB constraint), over a working row of INTEGER TERMS
   ([Learned.Irow]: a variable's run of rungs with one coefficient is one segment), with
   one change of algorithm that the representation makes natural: an elimination is a
   TRAIL ENTRY, not a rung. docs/DECISIONS.md D-0337 sections 2 and 3 are the design.

   ONE STEP. The pivot entry [e] is the most recent entry of the conflict level that
   falsified a rung of the working row and can be resolved on (it has a reason, or it is a
   decision and the row holds a rung of it weaker than its bound). [e] moved one bound of
   [x]; let [K] be the rung whose negation is that bound (`x <= h` falsified [x>=h+1]:
   [K = h + 1] at the positive polarity; `x >= l` falsified ~[x>=l]: [K = l] at the negative
   one). Every other rung of the row [e] falsified on that side is weaker than [K]:
     1. THE MOVE. Those rungs are carried onto [K] ([Learned.Irow.move]): their
        coefficients add up on [K], the degree does not change. The derivation adds the
        ladder rows of [x] at the prefix sums of the moved coefficients (lib/core/ladder.ml's
        step, a range at once), or on a variable without ladder rows (the bits encoding)
        the ladder clause [lit \/ ~claim] of D-0328 for each moved rung
        ([Search.pb_entry_clause], as the list loop cites it).
     2. THE RESOLUTION, when [e] has a reason: [K] is eliminated against the reason
        reduced on [~K] (the claim), multiplied by [K]'s coefficient, as the list loop
        eliminates a pivot. The reason is reduced over segments ([reduce_int]), a row
        with a bits term first instantiated on segments ("THE BITS ARM ON SEGMENTS",
        D-0355; the list rule, [Ladder.instantiate] and [reduce_or_lift] on the expansion,
        kept for a row that arm does not recognise); when the postcondition fails the
        ladder lift over segments is the retry, and when that fails too the entry's
        clause (D-0328), exactly as in [analyse_core].
   The list loop resolves the same run one rung at a time, the bound [K] first in literal
   order, so a run of r rungs costs it r resolutions against the same reason and r - 1
   ladder steps; the step above is their sum (D-0337 section 3 says when the two rows
   differ: the criterion is read after each step, and a step is coarser).

   THE SCAN reads each variable of the row once: its bounds now and the movers of each
   bound at the conflict level, newest first, walked back along the bound's own chain
   ([Store.entry]'s [sup_lo]/[sup_hi]). A positive segment's rungs [k > hi] are
   falsified, those with [hi < k <= H] at the conflict level ([H] the upper bound before
   the level's first mover), the others count in the slack; mirrored for a negative one.
   It gives the criterion's two numbers (as [scan] in [analyse_core]) and the pivot entry.

   THE WORKING ROW IS DENSE (D-0346): [Drow], the row indexed by variable, each variable's
   pieces changed in place by the step's move and combination and its part of the scan
   cached, so a step costs the variables it touches and the scan a pass over cached
   numbers; the same row as on segments ("THE DENSE WORKING ROW" below), segments taken
   up again when the dense row cannot keep a literal or a [Checked] operation overflows.

   TERMINATION. After a step no rung of the row is falsified by [e] on that side but a
   decision's own bound, which is not resolvable, and the rows a resolution adds are
   falsified before [e]. So the pivot entries' positions strictly decrease (one step per
   trail entry at most, [max_steps]).

   THE STOP, READ THROUGH THE LADDER (D-0341). The row stops when it would conflict or
   propagate one level below the conflict AS lib/core/prop/pb.ml PROPAGATES IT: there a
   rung's effective coefficient is the sum of the non-false rungs of its (variable,
   polarity) group at least as strong, so the weakest unassigned rung of a group is forced
   once the group's UNASSIGNED MASS exceeds the slack. The scan reads, per variable, its
   bounds before the conflict level ([lb], [hb], the [old] of the level's first movers)
   and sums each group's rungs [lb < k <= hb]; the stop is [s < 0 || largest > s ||
   group mass > s] ([largest > s] the literal test it had before, kept). Why: a variable
   whose bound moved several times at the conflict level leaves one rung per move in the
   row (the move above merges only the rungs ONE entry falsified), and read rung by rung
   those are several conflict-level literals, so the literal test resolved past the point
   where the clause walk, which keeps one fact per bound ([Analysis.stronger]), has its
   UIP; on pentominoes 07 that made rows weaker than the 1UIP clause or incomparable with
   it at 67 conflicts in 974, and on rows that are clauses the two now agree but for a
   handful (D-0341 section 2). Sound: the stop chooses only where the loop ends; the row it
   ends on is derived by the same steps, so its [pol] and [ia] are what they were. What the
   stop owes is the search's progress, and it keeps it: the row forces something at the
   level [Search.pb_row_jump] (read the same way) sends the search to, through pb.ml's
   group rule. BAGUETTE_PB_STOP=lits restores the literal test and the literal jump.

   THE PROOF is the list loop's kind of line: a [pol] per step adding the ladder rows (or
   ladder clauses) and the reduced reason (literal axioms, then a division) to the row so
   far, over the .opb's literals. It is built from a record of the steps when the row is
   STATED ([Explanation.deferred]), so a run without proof does not build it, and
   [Justify.emit_stating]'s `ia` compares it with the row the integer arithmetic gave.
   [antecedents] and [antecedent_rows] are listed under BAGUETTE_DEBUG and for a test that
   sets [report_derived_premises], and left empty otherwise (nothing in a solve reads
   them).

   AT THE CAP (D-0379). Under BAGUETTE_PB_MAX_TERMS the loop gives up when the working row
   has more terms than the cap. BAGUETTE_PB_SHORT (off by default, [short_setting]) shortens
   the row there instead, by weakening terms not falsified at the conflict and by carrying
   the rungs one level falsified onto one ([shorten]), and gives up only if it is still
   over; both keep the slack under every prefix that ends a level, so the row still
   conflicts and asserts what it asserted.

   PAST THE STOP (D-0380). Under BAGUETTE_PB_IMPLIES=minimise or minclause (off by default,
   lib/core/search.ml) the loop does not end at its stop: with the clause loop's 1UIP walk
   made before the analysis (BAGUETTE_PB_CLAUSE=loop), it resolves away, with each term's
   trail entry's reason taken as a clause, the terms on groups the minimised 1UIP clause
   lacks and the cut before the minimisation had ([minimise_then_finish]), so that the row
   implies the clause as the cut's minimisation does. Each step is the loop's step, so the
   proof is the same kind of `pol`. *)

(* The integer loop is the representation of the single PB analysis since D-0337's
   addendum (criterion (v) measured again: verified 3 times out of 3 under both forms):
   unset is [int], which [analyse] reads under BAGUETTE_PB_ONLY only; [lits] keeps the
   list loop there. *)
let terms_setting =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_TERMS" with
    | None | Some "int" -> true
    | Some "lits" -> false
    | Some v -> bad_switch "BAGUETTE_PB_TERMS" v)

(* D-0341: the single PB analysis stops when its row would propagate one level below the
   conflict READ THROUGH THE LADDER, as lib/core/prop/pb.ml propagates a learned row: a
   rung's effective coefficient there is the sum of the non-false rungs of its (variable,
   polarity) group at least as strong as it, so the weakest unassigned rung of a group is
   forced as soon as the group's unassigned mass exceeds the slack. The literal test
   ([largest > s]) reads each rung alone and misses that. Where it matters: a variable
   whose bound moved several times at the conflict level leaves one rung per move in the
   row ([x >= 9] by one entry, [x >= 10] by the next), each a conflict-level literal for
   the literal test, which then resolves past the point where the clause walk stops
   (lib/core/analysis.ml keeps only the strongest fact of a bound, [stronger]: one
   conflict-level literal, the UIP). BAGUETTE_PB_STOP=lits keeps the literal test (and the
   literal jump in [Search.pb_row_jump]). *)
let ladder_stop_setting =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_STOP" with
    | None | Some ("" | "ladder") -> true
    | Some "lits" -> false
    | Some v -> bad_switch "BAGUETTE_PB_STOP" v)

(* The stops the ladder reading made and the literal one would not have. *)
let ladder_stops = ref 0

(* D-0341: which constraint a conflict of the single PB analysis learns when its row says
   no more than a clause ([more_than_a_clause] false), BAGUETTE_PB_CLAUSE:
     [row]      the row (D-0328's rule);
     [uip]      the clause path's 1UIP clause, through the clause path's own `rup` and its
                learned-clause instance (lib/core/prop/clause.ml), the row dropped;
     [uiprow]   [uip] with the clause's instance a PB row (lib/core/prop/pb.ml): which
                propagator carries it, the rest equal;
     [stronger] the 1UIP clause when the row does not imply it ([vs_clause] answers the
                clause stronger, or the two incomparable), the row otherwise;
     [rowclause] the row, as [row], with its runtime instance a learned CLAUSE
                (lib/core/prop/clause.ml's two watched literals over the row's literals,
                the same row and the same proof id): which propagator carries it, the row
                unchanged ([uiprow]'s converse).
   Each is one learned constraint, and the jump is taken from it. *)
type clause_form =
  | Form_row
  | Form_uip
  | Form_uiprow
  | Form_stronger
  | Form_rowclause
  | Form_walk
  | Form_walkrow
  | Form_loop

(* [Form_walk] (D-0350, BAGUETTE_PB_CLAUSE=walk): THE CLAUSE CASE IS THE CLAUSE LOOP'S. A
   conflict whose 1UIP walk resolves only entries whose propagators give the analysis no row
   richer than a clause is learned as the loop learns it (lib/core/search.ml [cdcl], "THE
   CLAUSE CASE"), without this analysis; on the others this analysis runs, and a row it
   gives that says no more than a clause gives way to the 1UIP clause, as [Form_uip].
   [Form_walkrow] (BAGUETTE_PB_CLAUSE=walkrow): the same clause case, and on the other
   conflicts a row that is a clause is carried as [Form_rowclause] carries it.
   [Form_loop] (D-0361, BAGUETTE_PB_CLAUSE=loop): [Form_walk]'s clause case with the walk
   made WHOLE on every conflict (it notes a richer entry instead of stopping at it), so the
   loop's 1UIP clause is at hand whatever the analysis does: a row that is a clause, a row
   over BAGUETTE_PB_PROPAGATE_MAX, an analysis given up (BAGUETTE_PB_MAX_TERMS) or a row
   without a jump learn that clause without a second walk; and a conflict whose row says
   more than a clause bumps that clause's variables in the activity heuristic, the set the
   loop with clauses bumps for the same conflict (lib/core/search.ml [cdcl]).
   Under the free search with the CDCL loop an unset BAGUETTE_PB_CLAUSE is [loop]
   ([free_search_default]): D-0367 made it [rowclause], and D-0371's campaign found [loop]
   at parity with [rowclause] on the 400 held-out instances in both modes (net -2.50 / -1.25
   within a floor of 3.50, time where both finish 0.954 / 0.992) and made it the default by
   D-0356's parity clause, because the single analysis's clause case is then the clause
   loop's minimised clause, the user's direction. BAGUETTE_PB_CLAUSE=rowclause gives back
   D-0367's default. A reference so that bin/main.ml can set that default after its flags
   are read. *)
let clause_form_env = Sys.getenv_opt "BAGUETTE_PB_CLAUSE"

let clause_form =
  ref
    (match clause_form_env with
    | None | Some ("" | "row") -> Form_row
    | Some "uip" -> Form_uip
    | Some "walk" -> Form_walk
    | Some "walkrow" -> Form_walkrow
    | Some "loop" -> Form_loop
    | Some "uiprow" -> Form_uiprow
    | Some "stronger" -> Form_stronger
    | Some "rowclause" -> Form_rowclause
    | Some v -> bad_switch "BAGUETTE_PB_CLAUSE" v)

(* D-0367: the free search's defaults of this module's two switches of `C'`, called once by
   [Search.free_search_pb_defaults] before anything is compiled; an explicit setting wins.
   BAGUETTE_PB_CLAUSE's is [loop] since D-0371 ([rowclause] before). *)
let free_search_default () =
  if max_terms_env = None then max_terms := 50;
  match clause_form_env with None | Some "" -> clause_form := Form_loop | Some _ -> ()

let uip_taken = ref 0
let rows_as_clauses = ref 0

(* D-0398: THE CONFLICT ROW OVER THE CAP, BAGUETTE_PB_LONG_CONFLICT=off|clause, off by
   default. Under BAGUETTE_PB_MAX_TERMS the integer loop gives up at once when the
   conflict's own row has more terms than the cap (D-0379: a quarter to a half of the
   give-ups), so that conflict meets no reason's inequality at all and learns the clause
   loop's clause. With [clause] such a conflict starts from the clause of its facts instead
   (what a conflict whose propagator exposes no row starts from, [conflict_clause], its `rup`
   written by the caller), and the analysis goes on through the reasons' rows as on any
   other conflict: the conflict's own arithmetic is dropped, the reasons' is kept. Judged
   on the static row's length, the one the cap meets first. The integer loop only; the
   list loop is unchanged. Read once, at start-up. *)
let long_conflict_clause =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_LONG_CONFLICT" with
    | None | Some ("" | "off") -> false
    | Some "clause" -> true
    | Some v -> bad_switch "BAGUETTE_PB_LONG_CONFLICT" v)

(* The conflicts [long_conflict_clause] started from their clause; printed on the
   `pb-rows:` line. *)
let long_conflicts_clause = ref 0

(* D-0341: the LBD of a row that says no more than a clause, read as the clause it is: per
   (variable, polarity) group only its WEAKEST falsified rung counts (the one falsified
   last, at the highest level), which is the literal the clause path's semantic
   minimisation keeps ([Learn.minimise], [Analysis.stronger]); level 0 is dropped as in
   [row_levels]. A stronger rung of the same group falsified earlier adds its level to
   [levels] and nothing to what the clause says. [None] for a row that says more than a
   clause. BAGUETTE_PB_LBD=all keeps [levels] for every row. *)
let clause_lbd_setting =
  match Sys.getenv_opt "BAGUETTE_PB_LBD" with
  | None | Some ("" | "clause") -> true
  | Some "all" -> false
  | Some v -> bad_switch "BAGUETTE_PB_LBD" v

(* The upper bound of [x] just before trail position [q]: the [now] of the newest mover of
   that bound below [q]; with none, the [old] of the oldest mover, or the store's domain
   when the bound never moved. A walk of the bound's own chain from its current support,
   O(its moves at or after [q]). [bounds_before] is the specification (BAGUETTE_DEBUG). *)
let hi_before store x q =
  let rec back p (last : Store.entry option) =
    if p = Store.no_support then
      match last with
      | Some e -> Domain.hi e.Store.old
      | None -> Domain.hi (Store.get store x)
    else
      let e = Store.trail_entry store p in
      if p < q then Domain.hi e.Store.now else back e.Store.sup_hi (Some e)
  in
  back (Store.hi_support store x) None

let lo_before store x q =
  let rec back p (last : Store.entry option) =
    if p = Store.no_support then
      match last with
      | Some e -> Domain.lo e.Store.old
      | None -> Domain.lo (Store.get store x)
    else
      let e = Store.trail_entry store p in
      if p < q then Domain.lo e.Store.now else back e.Store.sup_lo (Some e)
  in
  back (Store.lo_support store x) None

let bounds_at store x q =
  let r = (lo_before store x q, hi_before store x q) in
  Debug.check
    "D-0337: the bounds before a position read off the chains agree with the scan"
    (fun () -> r = bounds_before store ~at:q (Var.of_int x));
  r

(* The ladder reading of the stop, literal by literal over the expansion: the
   specification [analyse_int]'s scan is checked against under BAGUETTE_DEBUG. [q] is the
   conflict level's first trail position; [level_of] the frozen view's. *)
let ladder_asserts_reference store ~q ~lvl ~(level_of : Lit.t -> int) (row : Learned.t) =
  let masses = Hashtbl.create 16 in
  let sum = ref 0 in
  List.iter
    (fun (tm : Learned.term) ->
      let l = tm.Learned.lit and c = tm.Learned.coeff in
      let x =
        match l.Lit.v with
        | Lit.Ge (n, _) -> (
            match Store.var_named store n with Some v -> Var.to_int v | None -> -1)
        | Lit.Eq _ | Lit.Bit _ -> -1
      in
      match l.Lit.v with
      | Lit.Ge (n, k) when x >= 0 ->
          let lb, hb = bounds_at store x q in
          let fals = if l.Lit.positive then k > hb else k <= lb in
          if not fals then sum := !sum + c;
          if lb < k && k <= hb then
            let key = (n, l.Lit.positive) in
            Hashtbl.replace masses key
              (c + Option.value (Hashtbl.find_opt masses key) ~default:0)
      | _ ->
          if level_of l > lvl then (
            sum := !sum + c;
            let key = (Lit.to_string l, true) in
            Hashtbl.replace masses key c))
    (Learned.terms row);
  let s = !sum - Learned.degree row in
  s < 0 || Hashtbl.fold (fun _ m acc -> acc || m > s) masses false

(* The entries at or after [q] that moved one bound of [x], newest first. *)
let movers store x ~upper q =
  let rec go p acc =
    if p = Store.no_support || p < q then List.rev acc
    else
      let e = Store.trail_entry store p in
      go (if upper then e.Store.sup_hi else e.Store.sup_lo) ((p, e) :: acc)
  in
  go (if upper then Store.hi_support store x else Store.lo_support store x) []

(* THE SCAN'S READS OF A VARIABLE, ONCE PER ANALYSIS (D-0344). [analyse_int]'s scan reads,
   for each variable of the working row, its bounds now, the movers of each bound at the
   conflict level ([movers], newest first) and the bounds before that level (the oldest
   mover's [old]). It reads them again at every step, for every variable of the row, where
   only the row changed: the store is the conflict's throughout the analysis (nothing in it
   moves a domain or pushes a trail entry; the proof-side work it does, the ladder clauses
   and the bits bridges, writes lines, not bounds). So each variable's reads are taken once
   per analysis and kept here, stamped with the analysis ([gen]); the scan's answers, hence
   the rows, the proof and the search, are the same. On D-0344's profiles the scan was 7 to
   16 % of a run under BAGUETTE_PB_ONLY, its two lazies, the movers' walks and their
   [List.nth] a large part of it. BAGUETTE_DEBUG checks every hit against fresh reads.

   WHAT THE CACHE MUST NOT KEEP (D-0394). The movers are trail entries, each with its
   reason, and a stamp from an earlier analysis only says "read again before use": until
   this module released them, the lists of every variable an analysis had read stayed in
   [up] and [dn] until that variable was read again, holding entries the backjump had popped.
   On 2021 MZNC connect 0083_02 without proof that was 2.2 GB of 2.5 GB live at 6 000 nodes
   (4.7 of 5.0 GB with BAGUETTE_ELEMENT_SCALE=on): one node's propagation there moves a bound
   thousands of times, and the analysis after it kept every move. So [release] empties the
   lists the analysis filled ([filled]) when it returns ([analyse] calls it however the
   analysis ends) and [start] before it opens a new one, at a cost of one write per variable
   read; nothing reads a list without [fill] first, [fill] refills any variable whose stamp
   is not the current one, and what a step keeps for later holds the lists themselves, not
   the arrays, so no read changes and no byte with it. Between two analyses the cache holds
   no mover. *)
module Vread = struct
  let gen = ref 0
  let stamp = ref [||]
  let lo = ref [||]
  let hi = ref [||]
  let lb = ref [||]
  let hb = ref [||]
  let up : (int * Store.entry) list array ref = ref [||]
  let dn : (int * Store.entry) list array ref = ref [||]

  (* The variables [fill] wrote in the current generation, so [start] can drop their movers. *)
  let filled : int list ref = ref []

  let release () =
    List.iter
      (fun x ->
        Array.unsafe_set !up x [];
        Array.unsafe_set !dn x [])
      !filled;
    filled := []

  let start () =
    release ();
    incr gen

  let grow x =
    let n = Array.length !stamp in
    if x >= n then (
      let m = Int.max (x + 1) (2 * n) in
      let ext a d =
        let b = Array.make m d in
        Array.blit a 0 b 0 n;
        b
      in
      stamp := ext !stamp (-1);
      lo := ext !lo 0;
      hi := ext !hi 0;
      lb := ext !lb 0;
      hb := ext !hb 0;
      up := ext !up [];
      dn := ext !dn [])

  (* The bound before the oldest mover of a non-empty list, or [now]. *)
  let before (mv : (int * Store.entry) list) now get =
    match mv with
    | [] -> now
    | _ -> get (snd (List.nth mv (List.length mv - 1))).Store.old

  (* [x >= 0]: its reads at the conflict whose level starts at trail position [q]. *)
  let fill store ~q x =
    grow x;
    if Array.unsafe_get !stamp x <> !gen then (
      let d = Store.get store x in
      let l = Domain.lo d and h = Domain.hi d in
      let u = movers store x ~upper:true q and v = movers store x ~upper:false q in
      filled := x :: !filled;
      !stamp.(x) <- !gen;
      !lo.(x) <- l;
      !hi.(x) <- h;
      !up.(x) <- u;
      !dn.(x) <- v;
      !hb.(x) <- before u h Domain.hi;
      !lb.(x) <- before v l Domain.lo)
    else
      Debug.check "D-0344: a variable's reads do not move during one analysis" (fun () ->
          let d = Store.get store x in
          Domain.lo d = !lo.(x)
          && Domain.hi d = !hi.(x)
          && List.map fst (movers store x ~upper:true q) = List.map fst !up.(x)
          && List.map fst (movers store x ~upper:false q) = List.map fst !dn.(x))
end

(* D-0379: THE GIVE-UPS of the single PB analysis's cap (BAGUETTE_PB_MAX_TERMS), profiled
   under BAGUETTE_DIAG. When the working row passes the cap, its terms (the expansion's, one
   per rung) are classed by their state at the conflict: falsified at the conflict level,
   below it above level 0, at level 0; true at level 0, true above it; open; and the terms
   that are not order literals of a store variable ([gu_other]). Beside them the row's
   segments, variables and coefficient spread, the lengths four reductions would leave
   (what [gu_fit] counts), and, for a give-up after a step, the step that made the row pass:
   the row before it, after its move, the reason reduced (its terms, falsified before the
   entry or not) and after the combination. Read by nothing; `diag: pb-giveup` lines at exit
   ([gu0] the give-ups at the conflict row itself, [gu1] after a step). *)
type gu = {
  mutable gu_n : int;
  mutable gu_steps : int;
  mutable gu_rungs : int;
  mutable gu_segs : int;
  mutable gu_vars : int;
  mutable gu_other : int;
  mutable gu_f_cl : int;
  mutable gu_f_mid : int;
  mutable gu_f_0 : int;
  mutable gu_t_0 : int;
  mutable gu_t_mid : int;
  mutable gu_open : int;
  mutable gu_lvl_groups : int;
      (** distinct (variable, polarity, level) of falsified rungs *)
  mutable gu_groups : int;  (** distinct (variable, polarity) of falsified rungs *)
  mutable gu_levels : int;  (** distinct levels above 0 of falsified rungs *)
  gu_spread : int array;  (** max/min coefficient: 1, below 10, below 100, more *)
  gu_len : int array;  (** the row's terms: to 100, 200, 500, 1000, more *)
  gu_fit : int array;
      (** rows at most the cap after: weakening the terms true at level 0; that and the
          rungs falsified at level 0 moved onto one per group; the falsified rungs moved
          onto one per (group, level); weakening every non-falsified term; both; counting a
          segment as one term *)
  mutable gu_by_reason : int;  (** the reason reduced alone over the cap *)
  mutable gu_before : int;
  mutable gu_moved : int;
  mutable gu_reason_raw : int;
  mutable gu_reduced : int;
  mutable gu_red_fals : int;
  mutable gu_red_nonfals : int;
  mutable gu_after : int;
}

let gu_make () =
  {
    gu_n = 0;
    gu_steps = 0;
    gu_rungs = 0;
    gu_segs = 0;
    gu_vars = 0;
    gu_other = 0;
    gu_f_cl = 0;
    gu_f_mid = 0;
    gu_f_0 = 0;
    gu_t_0 = 0;
    gu_t_mid = 0;
    gu_open = 0;
    gu_lvl_groups = 0;
    gu_groups = 0;
    gu_levels = 0;
    gu_spread = Array.make 4 0;
    gu_len = Array.make 5 0;
    gu_fit = Array.make 6 0;
    gu_by_reason = 0;
    gu_before = 0;
    gu_moved = 0;
    gu_reason_raw = 0;
    gu_reduced = 0;
    gu_red_fals = 0;
    gu_red_nonfals = 0;
    gu_after = 0;
  }

let gu0 = gu_make ()
let gu1 = gu_make ()

(* The step the next give-up check reads: (row before, after the move, the reason's raw
   terms, reduced, reduced falsified, reduced not falsified, after). *)
let gu_last = Array.make 7 0

let () =
  if diag_on then
    at_exit (fun () ->
        List.iter
          (fun (tag, g) ->
            if g.gu_n > 0 then
              let a = Array.to_list in
              let s v = String.concat "," (List.map string_of_int (a v)) in
              Printf.eprintf
                "diag: pb-giveup %s n=%d steps=%d rungs=%d segs=%d vars=%d other=%d \
                 f_cl=%d f_mid=%d f_0=%d t_0=%d t_mid=%d open=%d lvl_groups=%d groups=%d \
                 levels=%d spread=%s len=%s fit=%s by_reason=%d before=%d moved=%d \
                 reason_raw=%d reduced=%d red_fals=%d red_nonfals=%d after=%d\n\
                 %!"
                tag g.gu_n g.gu_steps g.gu_rungs g.gu_segs g.gu_vars g.gu_other g.gu_f_cl
                g.gu_f_mid g.gu_f_0 g.gu_t_0 g.gu_t_mid g.gu_open g.gu_lvl_groups
                g.gu_groups g.gu_levels (s g.gu_spread) (s g.gu_len) (s g.gu_fit)
                g.gu_by_reason g.gu_before g.gu_moved g.gu_reason_raw g.gu_reduced
                g.gu_red_fals g.gu_red_nonfals g.gu_after)
          [ ("step0", gu0); ("later", gu1) ])

(* The rungs of [(a, b]] a bound's movers falsified, by level: [f lo hi lvl] for each mover
   of [x]'s upper bound (falsifying [x>=k], [k] in [(now, old]]) or lower bound
   (falsifying ~[x>=k], [k] in [(old, now]]), newest first, then the declared domain's part
   at level 0 ([k > declared hi], or [k <= declared lo]). *)
let gu_movers store x ~upper f =
  let rec back p (last : Store.entry option) =
    if p = Store.no_support then
      let d = match last with Some e -> e.Store.old | None -> Store.get store x in
      if upper then f (Domain.hi d) max_int 0 else f min_int (Domain.lo d) 0
    else
      let e = Store.trail_entry store p in
      let l = Store.level_of_index store p in
      if upper then f (Domain.hi e.Store.now) (Domain.hi e.Store.old) l
      else f (Domain.lo e.Store.old) (Domain.lo e.Store.now) l;
      back (if upper then e.Store.sup_hi else e.Store.sup_lo) (Some e)
  in
  back (if upper then Store.hi_support store x else Store.lo_support store x) None

let gu_profile store ~conflict_level ~steps (w : Learned.Irow.t) =
  let module I = Learned.Irow in
  let g = if steps = 0 then gu0 else gu1 in
  let cap = !max_terms in
  let q0 = Store.trail_mark_at store 0 in
  let count u v = if v > u then v - u else 0 in
  let lvl_tbl = Hashtbl.create 64
  and grp = Hashtbl.create 64
  and f0g = Hashtbl.create 16
  and levs = Hashtbl.create 16
  and vars = Hashtbl.create 64 in
  let f_cl = ref 0 and f_mid = ref 0 and f_0 = ref 0 in
  let t_0 = ref 0 and t_mid = ref 0 and opn = ref 0 in
  let other = ref (List.length w.I.atoms) in
  let cmin = ref max_int and cmax = ref 0 in
  let note c =
    if c < !cmin then cmin := c;
    if c > !cmax then cmax := c
  in
  List.iter (fun (tm : Learned.term) -> note tm.Learned.coeff) w.I.atoms;
  Array.iter
    (fun (s : I.seg) ->
      note s.I.c;
      let x = s.I.x in
      if x < 0 then other := !other + I.len s
      else (
        Hashtbl.replace vars x ();
        let d = Store.get store x in
        let lo = Domain.lo d and hi = Domain.hi d in
        let lo0, hi0 = if conflict_level >= 1 then bounds_at store x q0 else (lo, hi) in
        let a = s.I.a and b = s.I.b in
        let nonf, tru, tru0 =
          if s.I.pos then
            (count a (Int.min b hi), count a (Int.min b lo), count a (Int.min b lo0))
          else (count (Int.max a lo) b, count (Int.max a hi) b, count (Int.max a hi0) b)
        in
        t_0 := !t_0 + tru0;
        t_mid := !t_mid + (tru - tru0);
        opn := !opn + (nonf - tru);
        gu_movers store x ~upper:s.I.pos (fun u v l ->
            let n = count (Int.max a u) (Int.min b v) in
            if n > 0 then (
              if l = 0 then (
                f_0 := !f_0 + n;
                Hashtbl.replace f0g (x, s.I.pos) ())
              else if l >= conflict_level then f_cl := !f_cl + n
              else f_mid := !f_mid + n;
              Hashtbl.replace lvl_tbl (x, s.I.pos, l) ();
              Hashtbl.replace grp (x, s.I.pos) ();
              if l > 0 then Hashtbl.replace levs l ()))))
    w.I.segs;
  let n = I.length w in
  let fals = !f_cl + !f_mid + !f_0 in
  g.gu_n <- g.gu_n + 1;
  g.gu_steps <- g.gu_steps + steps;
  g.gu_rungs <- g.gu_rungs + n;
  g.gu_segs <- g.gu_segs + Array.length w.I.segs;
  g.gu_vars <- g.gu_vars + Hashtbl.length vars;
  g.gu_other <- g.gu_other + !other;
  g.gu_f_cl <- g.gu_f_cl + !f_cl;
  g.gu_f_mid <- g.gu_f_mid + !f_mid;
  g.gu_f_0 <- g.gu_f_0 + !f_0;
  g.gu_t_0 <- g.gu_t_0 + !t_0;
  g.gu_t_mid <- g.gu_t_mid + !t_mid;
  g.gu_open <- g.gu_open + !opn;
  g.gu_lvl_groups <- g.gu_lvl_groups + Hashtbl.length lvl_tbl;
  g.gu_groups <- g.gu_groups + Hashtbl.length grp;
  g.gu_levels <- g.gu_levels + Hashtbl.length levs;
  let r = if !cmin <= 0 || !cmin = max_int then 1 else !cmax / !cmin in
  let bk = if r <= 1 then 0 else if r < 10 then 1 else if r < 100 then 2 else 3 in
  g.gu_spread.(bk) <- g.gu_spread.(bk) + 1;
  let lb =
    if n <= 100 then 0
    else if n <= 200 then 1
    else if n <= 500 then 2
    else if n <= 1000 then 3
    else 4
  in
  g.gu_len.(lb) <- g.gu_len.(lb) + 1;
  let fit i m = if m <= cap then g.gu_fit.(i) <- g.gu_fit.(i) + 1 in
  fit 0 (n - !t_0);
  fit 1 (n - !t_0 - !f_0 + Hashtbl.length f0g);
  fit 2 (n - fals + Hashtbl.length lvl_tbl);
  fit 3 (fals + !other);
  fit 4 (Hashtbl.length lvl_tbl + !other);
  fit 5 (Array.length w.I.segs + List.length w.I.atoms);
  if steps >= 1 then (
    let l = gu_last in
    if l.(3) > cap then g.gu_by_reason <- g.gu_by_reason + 1;
    g.gu_before <- g.gu_before + l.(0);
    g.gu_moved <- g.gu_moved + l.(1);
    g.gu_reason_raw <- g.gu_reason_raw + l.(2);
    g.gu_reduced <- g.gu_reduced + l.(3);
    g.gu_red_fals <- g.gu_red_fals + l.(4);
    g.gu_red_nonfals <- g.gu_red_nonfals + l.(5);
    g.gu_after <- g.gu_after + l.(6))

(* A reduced reason's terms falsified just before [q], and the others (the pivot among
   them), for [gu_last]. *)
let gu_reason_split store (r : Learned.Irow.t) ~q =
  let module I = Learned.Irow in
  let count u v = if v > u then v - u else 0 in
  let fals = ref 0 and nonf = ref (List.length r.I.atoms) in
  Array.iter
    (fun (s : I.seg) ->
      if s.I.x < 0 then nonf := !nonf + I.len s
      else
        let lo, hi = bounds_at store s.I.x q in
        let nf =
          if s.I.pos then count s.I.a (Int.min s.I.b hi)
          else count (Int.max s.I.a lo) s.I.b
        in
        nonf := !nonf + nf;
        fals := !fals + (I.len s - nf))
    r.I.segs;
  (!fals, !nonf)

(* D-0379: THE WORKING ROW KEPT UNDER THE CAP, BAGUETTE_PB_SHORT=off|weaken|level|both, off
   by default. Under BAGUETTE_PB_MAX_TERMS the integer loop gives up as soon as its working
   row has more terms than the cap, and the conflict is then learned as the clause loop's
   clause. D-0379 section 2 measured what such a row holds: about a third of its terms are
   falsified at the conflict, the rest are true or open (half of them true at level 0, the
   rungs of an integer term below its root bound that a reason of coefficient 1 carries in
   whole), and the falsified rungs of one (variable, polarity) group are often falsified at
   one level by several bound moves. With this switch the loop SHORTENS the row when it
   passes the cap, and gives up only if it is still over:

     [weaken]  every term of the row that is not falsified at the conflict is weakened away
               (a literal axiom at its coefficient). The slack under every prefix of the
               trail is unchanged: a term not falsified at the conflict is falsified under
               no prefix, so it leaves the sum of the non-falsified coefficients and the
               degree together. So the row still conflicts, and one level below the
               conflict it still has the slack it had, its conflict-level rungs unchanged.
               What it loses is the chance to propagate the weakened literals themselves.
     [level]   the rungs of a (variable, polarity) group that one level falsified are
               carried onto the weakest of them by the ladder rows, as the step's MOVE
               carries those of one entry ([Irow.move], [ladder_chain]). Rungs falsified at
               one level have the same state under every prefix that ends a level, so the
               slack at every level is unchanged too. A group whose variable has no ladder
               rows (the bits encoding) is left as it is.
     [both]    [weaken], then [level].

   The derivation is the step's kind: literal axioms and ladder rows added to the row so
   far in one more summand list, so the row's `pol` and `ia` are what the integer
   arithmetic gives. Only at the cap, so an analysis whose row never passes it is the
   default's, byte for byte. Read once, at start-up. *)
type short_weaken = Sw_none | Sw_all | Sw_needed
type short = { s_on : bool; s_weaken : short_weaken; s_level : bool }

let short_of = function
  | None | Some ("" | "off") -> Some { s_on = false; s_weaken = Sw_none; s_level = false }
  | Some "core" -> Some { s_on = true; s_weaken = Sw_all; s_level = false }
  | Some "corelevel" -> Some { s_on = true; s_weaken = Sw_all; s_level = true }
  | Some "weaken" -> Some { s_on = true; s_weaken = Sw_needed; s_level = false }
  | Some "level" -> Some { s_on = true; s_weaken = Sw_none; s_level = true }
  | Some "both" -> Some { s_on = true; s_weaken = Sw_needed; s_level = true }
  | Some _ -> None

let short_setting =
  let v = Sys.getenv_opt "BAGUETTE_PB_SHORT" in
  ref
    (match short_of v with
    | Some s -> s
    | None -> bad_switch "BAGUETTE_PB_SHORT" (Option.get v))

(* Under BAGUETTE_DIAG: the shortenings made, the rows under the cap after one, the terms
   weakened and moved, the rows learned from an analysis that shortened, and how many of
   those say more than a clause. One `diag: pb-short` line at exit; read by nothing. *)
let sh_calls = ref 0
let sh_fit = ref 0
let sh_weakened = ref 0
let sh_moved = ref 0
let sh_rows = ref 0
let sh_richer = ref 0
let sh_terms = ref 0

let () =
  if diag_on then
    at_exit (fun () ->
        if !sh_calls > 0 then
          Printf.eprintf
            "diag: pb-short calls=%d fit=%d weakened=%d moved=%d rows=%d richer=%d \
             row_terms=%d\n\
             %!"
            !sh_calls !sh_fit !sh_weakened !sh_moved !sh_rows !sh_richer !sh_terms)

(* [weaken]'s half on segments: the row without its terms not falsified at the conflict,
   and the weakening axioms that derive it, [(coefficient, negated literal)] as
   [weakened_axioms] writes them. A segment of a variable the store does not know, and the
   atoms, are kept. *)
let weaken_unfalsified store (r : Learned.Irow.t) =
  let module I = Learned.Irow in
  let bf = I.buf (Array.length r.I.segs) in
  let ws = ref [] and mass = ref 0 and n = ref 0 in
  let drop (s : I.seg) u v =
    (* the rungs (u, v] of [s] *)
    if v > u then (
      for k = v downto u + 1 do
        ws := (s.I.c, Lit.negate (I.lit_of s k)) :: !ws
      done;
      n := !n + (v - u);
      mass := Checked.add !mass (Checked.mul s.I.c (v - u)))
  in
  Array.iter
    (fun (s : I.seg) ->
      if s.I.x < 0 then I.push bf s
      else
        let d = Store.get store s.I.x in
        let lo = Domain.lo d and hi = Domain.hi d in
        if s.I.pos then (
          (* [x>=k] is not falsified iff k <= hi *)
          let m = Int.max s.I.a (Int.min s.I.b hi) in
          drop s s.I.a m;
          I.push bf { s with I.a = m })
        else
          (* ~[x>=k] is not falsified iff k > lo *)
          let m = Int.min s.I.b (Int.max s.I.a lo) in
          drop s m s.I.b;
          I.push bf { s with I.b = m })
    r.I.segs;
  ( { r with I.segs = I.contents bf; degree = Checked.sub r.I.degree !mass },
    List.rev !ws,
    !n )

(* [level]'s groups: for each variable of the row and each polarity of its rungs, the
   thresholds each level falsified at the conflict, as [(lvl, u, v)] (the rungs [(u, v]]),
   one interval a level: the movers of one level are consecutive on the bound's chain and
   their intervals adjacent. Inside the declared domain only (the declared part has no
   rung in a row). *)
let level_intervals store x ~upper =
  let acc = ref [] in
  let rec back p =
    if p <> Store.no_support then (
      let e = Store.trail_entry store p in
      let l = Store.level_of_index store p in
      let u, v =
        if upper then (Domain.hi e.Store.now, Domain.hi e.Store.old)
        else (Domain.lo e.Store.old, Domain.lo e.Store.now)
      in
      (if v > u then
         match !acc with
         | (l', u', v') :: rest when l' = l ->
             acc := (l, Int.min u u', Int.max v v') :: rest
         | _ -> acc := (l, u, v) :: !acc);
      back (if upper then e.Store.sup_hi else e.Store.sup_lo))
  in
  back (if upper then Store.hi_support store x else Store.lo_support store x);
  !acc

(* [weaken]'s half, weakening only what the cap asks: the row's terms not falsified at the
   conflict, cut into PIECES (the rungs of a segment that became true at one level, or that
   are open), are weakened in the order (the level they became true at, open last; then
   the coefficient; then the row's order) until [excess] terms are gone, the last piece in
   part (its weakest rungs first: the smallest thresholds of a positive piece, the largest
   of a negative one). A literal true at a low level is open only below that level, so it
   is the one the learned row is least likely to propagate; a small coefficient leaves the
   degree most of its weight. Returns what [weaken_unfalsified] returns. *)
let weaken_needed store (r : Learned.Irow.t) ~excess =
  let module I = Learned.Irow in
  let segs = r.I.segs in
  let pieces = ref [] in
  Array.iteri
    (fun i (s : I.seg) ->
      if s.I.x >= 0 then (
        let x = s.I.x and a = s.I.a and b = s.I.b in
        let d = Store.get store x in
        let lo = Domain.lo d and hi = Domain.hi d in
        let add key u v =
          let u = Int.max a u and v = Int.min b v in
          if v > u then pieces := (key, s.I.c, i, u, v) :: !pieces
        in
        (* the open rungs: (lo, hi] at either polarity *)
        add max_int lo hi;
        (* the true ones, by the level of the bound move that made them true: [x>=k] by a
           lower bound reaching k, ~[x>=k] by an upper bound going below k *)
        List.iter
          (fun (l, u, v) -> add l u v)
          (level_intervals store x ~upper:(not s.I.pos))))
    segs;
  let pieces =
    List.sort
      (fun (k1, c1, i1, u1, _) (k2, c2, i2, u2, _) ->
        compare (k1, c1, i1, u1) (k2, c2, i2, u2))
      !pieces
  in
  (* the rungs dropped from each segment, as ranges *)
  let drops = Array.make (Array.length segs) [] in
  let left = ref excess in
  List.iter
    (fun (_, _, i, u, v) ->
      if !left > 0 then (
        let n = Int.min !left (v - u) in
        let u, v = if segs.(i).I.pos then (u, u + n) else (v - n, v) in
        drops.(i) <- (u, v) :: drops.(i);
        left := !left - n))
    pieces;
  let bf = I.buf (Array.length segs) in
  let ws = ref [] and mass = ref 0 and nw = ref 0 in
  Array.iteri
    (fun i (s : I.seg) ->
      let ds = List.sort compare drops.(i) in
      let a = ref s.I.a in
      List.iter
        (fun (u, v) ->
          I.push bf { s with I.a = !a; b = u };
          for k = v downto u + 1 do
            ws := (s.I.c, Lit.negate (I.lit_of s k)) :: !ws
          done;
          nw := !nw + (v - u);
          mass := Checked.add !mass (Checked.mul s.I.c (v - u));
          a := v)
        ds;
      I.push bf { s with I.a = !a })
    segs;
  ( { r with I.segs = I.contents bf; degree = Checked.sub r.I.degree !mass },
    List.rev !ws,
    !nw )

(* A candidate pivot entry: its position, and the variable and polarity of the row's rungs
   it falsified. *)
type icand = { i_at : int; i_name : string; i_x : int; i_pos : bool }

(* ---------------------------------------------------------------------------
   THE DENSE WORKING ROW (D-0346), BAGUETTE_PB_DENSE (on unless [off]).

   [analyse_int]'s working row was an immutable [Learned.Irow.t]: every step copied it
   (the move's cut, the combination's merge, as blocks since D-0344) and the scan walked
   every segment of it at every step, reading each variable's bounds and movers. On sudoku
   p20 the analysis cost about 10 M instructions a conflict against the clause walk's 4.5 M
   (D-0344 section 7 item 2), for rows that are clauses, where a resolution step should cost
   what the reason costs. This is RoundingSat's ConstrExp for a row over order literals: the
   row INDEXED BY VARIABLE, each variable's rungs a short array of maximal PIECES of signed
   coefficients ([a, b) thresholds (a, b], [s > 0] the positive literal at [s], [s < 0] the
   negative one at [-s]), so a step touches only the variables of the reason and of the
   move; each variable's part of the scan (its non-falsified mass, its mass falsified at the
   conflict level, its largest coefficient, its ladder group mass, its candidate pivot) is
   CACHED and recomputed only for the variables a step touched, the row's totals kept by
   difference; the stop then reads the totals and one pass over the variables' cached
   numbers for the largest and the latest candidate. The records, their piece arrays and
   the scratch are kept from one analysis to the next ([vtab], stamped by [gen]), so a step
   allocates nothing but the pieces of its derivation.

   THE SAME ROW. Every operation is [Learned.Irow]'s on one variable: the move is [Irow.cut]
   on the moved variable's pieces then the sweep of [Irow.combine] with the one piece at
   [onto]; the combination is that sweep, variable by variable of the reason, the netting
   of the two polarities piece by piece and the degree's [dropped] as there; a variable
   absent from the reason is untouched, as the merge copies it. Pieces stay maximal (the
   push merges adjacent equal ones), so the row read back ([to_irow]: the variables sorted
   by name, as [Irow]'s I1 orders them, each one's pieces as segments) is [Irow]'s normal
   form, and the row stated is the one the segment loop stated: the same rows, the same
   proof, the same search. Each [Checked] product and sum is the one [Irow] makes (the same
   pieces, the same addends, sums of non-negative masses overflowing exactly when their
   totals do); on any [Checked.Overflow] the dense row is read back and the step is made
   again on segments, which raises [Irow]'s own overflow with [Irow]'s message, or not. An
   operation computes everything into scratch before it changes the row, so an overflow
   leaves the row as it was. A row with a literal that is not an order literal over a
   variable of the store (an atom, a name without an index) is worked on segments from that
   point on. BAGUETTE_DEBUG compares every dense operation and every scan with the segment
   one on the row read back; BAGUETTE_PB_DENSE=off works on segments throughout. *)
let dense_setting =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_DENSE" with
    | Some ("off" | "0") -> false
    | _ -> true)

module Drow = struct
  module I = Learned.Irow

  exception Bail

  type v = {
    mutable vname : string;
    vx : int;
    mutable pa : int array;
    mutable pb : int array;
    mutable ps : int array;
    mutable pn : int;
    mutable vlen : int;  (** its expanded terms *)
    mutable vfree : int;  (** coefficient times rungs not falsified now *)
    mutable vsum : int;
        (** [vfree] plus coefficient times rungs falsified at the level *)
    mutable vlarge : int;  (** the largest coefficient of a piece counted in [vsum] *)
    mutable vg : int;
        (** the larger of its two ladder groups' masses unassigned before *)
    mutable vcand : int;  (** its candidate pivot's position, [-1] for none *)
    mutable vcpos : bool;  (** that candidate's polarity *)
    mutable vdirty : bool;  (** the five above need computing again *)
    mutable vstamp : int;  (** the analysis it belongs to *)
  }

  let gen = ref 0
  let vtab : v option array ref = ref [||]
  let vs : v array ref = ref [||]
  let n = ref 0
  let degree = ref 0
  let len = ref 0
  let nseg = ref 0
  let free = ref 0
  let sum = ref 0

  (* the scratch the operations compute into before they change the row *)
  let sa = ref (Array.make 64 0)
  let sb = ref (Array.make 64 0)
  let ss = ref (Array.make 64 0)
  let sn = ref 0
  let ta = ref (Array.make 64 0)
  let tb = ref (Array.make 64 0)
  let tt = ref (Array.make 64 0)
  let tn = ref 0
  let qa = ref (Array.make 64 0)
  let qb = ref (Array.make 64 0)
  let qs = ref (Array.make 64 0)
  let qn = ref 0

  (* [add]'s staging: each touched variable's new pieces, one after the other *)
  let ga = ref (Array.make 64 0)
  let gb = ref (Array.make 64 0)
  let gs = ref (Array.make 64 0)
  let gx = ref (Array.make 16 0)
  let goff = ref (Array.make 16 0)
  let gcnt = ref (Array.make 16 0)
  let gname = ref (Array.make 16 "")

  let start () =
    incr gen;
    n := 0;
    degree := 0;
    len := 0;
    nseg := 0;
    free := 0;
    sum := 0

  let grow3 (a : int array ref) (b : int array ref) (c : int array ref) k =
    if k >= Array.length !a then (
      let m = Int.max (k + 1) (2 * Array.length !a) in
      let g r =
        let x = Array.make m 0 in
        Array.blit !r 0 x 0 (Array.length !r);
        r := x
      in
      g a;
      g b;
      g c)

  (* [Irow.push] on the scratch [sa sb ss]: a piece appended, merged into the last one when
     they meet with one signed coefficient. *)
  let spush a b s =
    if a < b && s <> 0 then
      let k = !sn in
      if k > 0 && Array.unsafe_get !sb (k - 1) = a && Array.unsafe_get !ss (k - 1) = s
      then Array.unsafe_set !sb (k - 1) b
      else (
        grow3 sa sb ss k;
        Array.unsafe_set !sa k a;
        Array.unsafe_set !sb k b;
        Array.unsafe_set !ss k s;
        sn := k + 1)

  (* The variable [x] of the row, made with no piece when it is not in it yet. *)
  let get x name =
    if x >= Array.length !vtab then (
      let m = Int.max (x + 1) (2 * Array.length !vtab) in
      let t = Array.make m None in
      Array.blit !vtab 0 t 0 (Array.length !vtab);
      vtab := t);
    let v =
      match Array.unsafe_get !vtab x with
      | Some v -> v
      | None ->
          let v =
            {
              vname = name;
              vx = x;
              pa = Array.make 4 0;
              pb = Array.make 4 0;
              ps = Array.make 4 0;
              pn = 0;
              vlen = 0;
              vfree = 0;
              vsum = 0;
              vlarge = 0;
              vg = 0;
              vcand = -1;
              vcpos = true;
              vdirty = true;
              vstamp = -1;
            }
          in
          !vtab.(x) <- Some v;
          v
    in
    if v.vstamp <> !gen then (
      v.vstamp <- !gen;
      v.vname <- name;
      v.pn <- 0;
      v.vlen <- 0;
      v.vfree <- 0;
      v.vsum <- 0;
      v.vlarge <- 0;
      v.vg <- 0;
      v.vcand <- -1;
      v.vdirty <- true;
      if !n >= Array.length !vs then (
        let a = Array.make (Int.max 16 (2 * !n)) v in
        Array.blit !vs 0 a 0 !n;
        vs := a);
      !vs.(!n) <- v;
      incr n);
    v

  let find x =
    if x >= 0 && x < Array.length !vtab then
      match Array.unsafe_get !vtab x with
      | Some v when v.vstamp = !gen && v.pn > 0 -> Some v
      | _ -> None
    else None

  (* The variable's pieces replaced by [k] pieces of [a b s] from [off]; the row's length
     and its totals follow. *)
  let commit_from v (a : int array) (b : int array) (s : int array) off k =
    if k > Array.length v.pa then (
      let m = Int.max k (2 * Array.length v.pa) in
      v.pa <- Array.make m 0;
      v.pb <- Array.make m 0;
      v.ps <- Array.make m 0);
    Array.blit a off v.pa 0 k;
    Array.blit b off v.pb 0 k;
    Array.blit s off v.ps 0 k;
    let l = ref 0 in
    for i = 0 to k - 1 do
      l := !l + (Array.unsafe_get v.pb i - Array.unsafe_get v.pa i)
    done;
    len := !len - v.vlen + !l;
    nseg := !nseg - v.pn + k;
    v.vlen <- !l;
    v.pn <- k;
    free := !free - v.vfree;
    sum := !sum - v.vsum;
    v.vfree <- 0;
    v.vsum <- 0;
    v.vlarge <- 0;
    v.vg <- 0;
    v.vcand <- -1;
    v.vdirty <- true

  let commit v = commit_from v !sa !sb !ss 0 !sn

  (* [Irow.sweep] of the variable's pieces [p] (multiplier 1) with the signed pieces
     [ta tb tt] (one variable, sorted, disjoint), each elementary piece netted as
     [Irow.combine] nets it, into the scratch; returns what the netting takes out of the
     degree, [Checked] as there. *)
  let sweep_into (pa : int array) (pb : int array) (ps : int array) pn =
    sn := 0;
    let dropped = ref 0 in
    let f lo hi sx sy =
      let pm = Checked.add (Int.max sx 0) (Int.max sy 0)
      and nm = Checked.add (Int.max (-sx) 0) (Int.max (-sy) 0) in
      let m = Int.min pm nm in
      if m > 0 then dropped := Checked.add !dropped (Checked.mul m (hi - lo));
      spush lo hi (pm - nm)
    in
    let ya = !ta and yb = !tb and yt = !tt and yn = !tn in
    (* the two lists, each with its current piece's start (a piece is cut as the sweep
       passes into it) *)
    let i = ref 0 and j = ref 0 in
    let xa = ref (if pn > 0 then pa.(0) else 0)
    and ja = ref (if yn > 0 then ya.(0) else 0) in
    while !i < pn || !j < yn do
      if !j >= yn then (
        f !xa pb.(!i) ps.(!i) 0;
        incr i;
        if !i < pn then xa := pa.(!i))
      else if !i >= pn then (
        f !ja yb.(!j) 0 yt.(!j);
        incr j;
        if !j < yn then ja := ya.(!j))
      else
        let xb = pb.(!i) and ybj = yb.(!j) in
        if xb <= !ja then (
          f !xa xb ps.(!i) 0;
          incr i;
          if !i < pn then xa := pa.(!i))
        else if ybj <= !xa then (
          f !ja ybj 0 yt.(!j);
          incr j;
          if !j < yn then ja := ya.(!j))
        else if !xa < !ja then (
          f !xa !ja ps.(!i) 0;
          xa := !ja)
        else if !ja < !xa then (
          f !ja !xa 0 yt.(!j);
          ja := !xa)
        else
          let e = Int.min xb ybj in
          f !xa e ps.(!i) yt.(!j);
          if xb > e then xa := e
          else (
            incr i;
            if !i < pn then xa := pa.(!i));
          if ybj > e then ja := e
          else (
            incr j;
            if !j < yn then ja := ya.(!j))
    done;
    !dropped

  let tpush a b s =
    let k = !tn in
    grow3 ta tb tt k;
    Array.unsafe_set !ta k a;
    Array.unsafe_set !tb k b;
    Array.unsafe_set !tt k s;
    tn := k + 1

  (* The row from a segment row ([Bail] when it has a literal the dense row does not
     keep). *)
  let of_irow (w : I.t) =
    if w.I.atoms <> [] || Array.exists (fun (s : I.seg) -> s.I.x < 0) w.I.segs then
      raise Bail;
    start ();
    let segs = w.I.segs in
    let m = Array.length segs in
    let i = ref 0 in
    while !i < m do
      let j = I.run_end w ~from:!i in
      let s0 = segs.(!i) in
      sn := 0;
      for k = !i to j - 1 do
        let s = segs.(k) in
        spush s.I.a s.I.b (if s.I.pos then s.I.c else -s.I.c)
      done;
      commit (get s0.I.x s0.I.name);
      i := j
    done;
    degree := w.I.degree

  (* The row read back as segments: [Irow]'s normal form. *)
  let to_irow () : I.t =
    let live = ref [] in
    for k = !n - 1 downto 0 do
      let v = !vs.(k) in
      if v.pn > 0 then live := v :: !live
    done;
    let sorted =
      List.stable_sort (fun (u : v) (w : v) -> I.name_compare u.vname w.vname) !live
    in
    let total = List.fold_left (fun t (v : v) -> t + v.pn) 0 sorted in
    let out = Array.make total I.dummy in
    let p = ref 0 in
    List.iter
      (fun (v : v) ->
        for k = 0 to v.pn - 1 do
          let s = v.ps.(k) in
          out.(!p) <-
            {
              I.name = v.vname;
              x = v.vx;
              pos = s > 0;
              a = v.pa.(k);
              b = v.pb.(k);
              c = (if s > 0 then s else -s);
            };
          incr p
        done)
      sorted;
    { I.segs = out; atoms = []; degree = !degree }

  let length () = !len

  (* [Irow.coeff] *)
  let coeff ~x ~pos k =
    match find x with
    | None -> 0
    | Some v ->
        let r = ref 0 in
        for i = 0 to v.pn - 1 do
          let s = v.ps.(i) in
          if s > 0 = pos && v.pa.(i) < k && k <= v.pb.(i) then
            r := if s > 0 then s else -s
        done;
        !r

  (* [Irow.combine row 1 q cb]. [Bail] before any change when [q] has a literal the dense
     row does not keep; every [Checked] operation before any change too. *)
  let add (q : I.t) cb =
    if q.I.atoms <> [] || Array.exists (fun (s : I.seg) -> s.I.x < 0) q.I.segs then
      raise Bail;
    let segs = q.I.segs in
    let m = Array.length segs in
    (* phase 1: every touched variable's new pieces, staged one after the other *)
    let dropped = ref 0 and gtot = ref 0 and nv = ref 0 in
    let i = ref 0 in
    while !i < m do
      let j = I.run_end q ~from:!i in
      let s0 = segs.(!i) in
      tn := 0;
      for k = !i to j - 1 do
        let s = segs.(k) in
        let c = Checked.mul cb s.I.c in
        tpush s.I.a s.I.b (if s.I.pos then c else -c)
      done;
      let d =
        match find s0.I.x with
        | Some v -> sweep_into v.pa v.pb v.ps v.pn
        | None -> sweep_into [||] [||] [||] 0
      in
      dropped := Checked.add !dropped d;
      let k = !sn and off = !gtot in
      grow3 ga gb gs (off + k);
      Array.blit !sa 0 !ga off k;
      Array.blit !sb 0 !gb off k;
      Array.blit !ss 0 !gs off k;
      gtot := off + k;
      let e = !nv in
      grow3 gx goff gcnt e;
      if e >= Array.length !gname then (
        let t = Array.make (2 * (e + 1)) "" in
        Array.blit !gname 0 t 0 (Array.length !gname);
        gname := t);
      !gx.(e) <- s0.I.x;
      !goff.(e) <- off;
      !gcnt.(e) <- k;
      !gname.(e) <- s0.I.name;
      nv := e + 1;
      i := j
    done;
    let deg =
      Checked.add
        (Checked.sub
           (Checked.add (Checked.mul 1 !degree) (Checked.mul cb q.I.degree))
           !dropped)
        0
    in
    (* phase 2 *)
    for e = 0 to !nv - 1 do
      commit_from (get !gx.(e) !gname.(e)) !ga !gb !gs !goff.(e) !gcnt.(e)
    done;
    degree := deg

  (* [Irow.move]: the pieces moved and their mass, the row changed only when the mass is
     not 0, every [Checked] operation before any change. *)
  let qpush a b s =
    if a < b && s <> 0 then
      let k = !qn in
      if k > 0 && Array.unsafe_get !qb (k - 1) = a && Array.unsafe_get !qs (k - 1) = s
      then Array.unsafe_set !qb (k - 1) b
      else (
        grow3 qa qb qs k;
        Array.unsafe_set !qa k a;
        Array.unsafe_set !qb k b;
        Array.unsafe_set !qs k s;
        qn := k + 1)

  let move ~x ~name:_ ~pos ~lo ~hi ~onto =
    match find x with
    | None -> ([], 0)
    | Some v ->
        (* [Irow.cut]: the rest into [qa qb qs], pushed as [Irow.push] pushes it *)
        qn := 0;
        let cut = ref [] and mass = ref 0 in
        for k = 0 to v.pn - 1 do
          let a = v.pa.(k) and b = v.pb.(k) and s = v.ps.(k) in
          if s > 0 <> pos || b <= lo || hi <= a then qpush a b s
          else
            let a' = Int.max a lo and b' = Int.min b hi in
            let c = if s > 0 then s else -s in
            qpush a a' s;
            cut := (a', b', c) :: !cut;
            mass := Checked.add !mass (Checked.mul c (b' - a'));
            qpush b' b s
        done;
        if !mass = 0 then ([], 0)
        else (
          tn := 0;
          tpush (onto - 1) onto (if pos then !mass else - !mass);
          let dropped = sweep_into !qa !qb !qs !qn in
          let deg =
            Checked.add
              (Checked.sub
                 (Checked.add (Checked.mul 1 !degree) (Checked.mul 1 0))
                 dropped)
              0
          in
          commit v;
          degree := deg;
          (List.rev !cut, !mass))

  (* One variable's part of [analyse_int]'s scan, the segment scan's loop body on its
     pieces in threshold order ([refresh] is that body; [scan] below sums and compares). *)
  let refresh store ~q_cl ~ladder_on v =
    let x = v.vx in
    Vread.fill store ~q:q_cl x;
    let lo = Array.unsafe_get !Vread.lo x and hi = Array.unsafe_get !Vread.hi x in
    let up_movers = Array.unsafe_get !Vread.up x
    and lo_movers = Array.unsafe_get !Vread.dn x in
    let lb = if not ladder_on then 0 else Array.unsafe_get !Vread.lb x
    and hb = if not ladder_on then 0 else Array.unsafe_get !Vread.hb x in
    let free = ref 0
    and sum = ref 0
    and large = ref 0
    and gpos = ref 0
    and gneg = ref 0 in
    let cand = ref (-1) and cpos = ref true in
    let count u w = if w > u then w - u else 0 in
    for k = 0 to v.pn - 1 do
      Baguette_proof.Deadline.poll 1;
      let sg = Array.unsafe_get v.ps k in
      let pos = sg > 0 and c = if sg > 0 then sg else -sg in
      let a = Array.unsafe_get v.pa k and b = Array.unsafe_get v.pb k in
      let nf, ncl, cnd =
        if pos then
          let nf = count a (Int.min b hi) in
          match up_movers with
          | [] -> (nf, 0, -1)
          | mv ->
              let h_before = Array.unsafe_get !Vread.hb x in
              let ncl = count (Int.max a hi) (Int.min b h_before) in
              let cnd =
                if ncl = 0 then -1
                else
                  let rec first = function
                    | [] -> -1
                    | (p, (e : Store.entry)) :: rest ->
                        let nh = Domain.hi e.Store.now and oh = Domain.hi e.Store.old in
                        let u = Int.max a nh and w = Int.min b oh in
                        if
                          u < w
                          && ((not (Reason.is_empty e.Store.reason))
                             || Int.max u (nh + 1) < w)
                        then p
                        else first rest
                  in
                  first mv
              in
              (nf, ncl, cnd)
        else
          let nf = count (Int.max a lo) b in
          match lo_movers with
          | [] -> (nf, 0, -1)
          | mv ->
              let l_before = Array.unsafe_get !Vread.lb x in
              let ncl = count (Int.max a l_before) (Int.min b lo) in
              let cnd =
                if ncl = 0 then -1
                else
                  let rec first = function
                    | [] -> -1
                    | (p, (e : Store.entry)) :: rest ->
                        let nl = Domain.lo e.Store.now and ol = Domain.lo e.Store.old in
                        let u = Int.max a ol and w = Int.min b nl in
                        if
                          u < w
                          && ((not (Reason.is_empty e.Store.reason))
                             || u < Int.min w (nl - 1))
                        then p
                        else first rest
                  in
                  first mv
              in
              (nf, ncl, cnd)
      in
      if nf > 0 then (
        let m = Checked.mul c nf in
        free := Checked.add !free m;
        sum := Checked.add !sum m;
        if c > !large then large := c);
      if ncl > 0 then (
        sum := Checked.add !sum (Checked.mul c ncl);
        if c > !large then large := c);
      (if ladder_on then
         let u = count (Int.max a lb) (Int.min b hb) in
         if u > 0 then
           if pos then gpos := Checked.add !gpos (Checked.mul c u)
           else gneg := Checked.add !gneg (Checked.mul c u));
      if cnd > !cand then (
        cand := cnd;
        cpos := pos)
    done;
    v.vfree <- !free;
    v.vsum <- !sum;
    v.vlarge <- !large;
    v.vg <- Int.max !gpos !gneg;
    v.vcand <- !cand;
    v.vcpos <- !cpos;
    v.vdirty <- false

  (* [analyse_int]'s scan of the segment row, from the cached parts: the variables a step
     touched computed again, the totals by difference, the largest and the latest
     candidate by one pass over the variables' cached numbers. Same answers, same
     [Give_up Not_conflicting]. *)
  let scan store ~q_cl ~steps =
    let ladder_on = !ladder_stop_setting in
    let large = ref 0 and g = ref 0 and best = ref (-1) and bv = ref 0 in
    for k = 0 to !n - 1 do
      let v = Array.unsafe_get !vs k in
      if v.pn > 0 then (
        if v.vdirty then (
          refresh store ~q_cl ~ladder_on v;
          free := Checked.add !free v.vfree;
          sum := Checked.add !sum v.vsum);
        if v.vlarge > !large then large := v.vlarge;
        if v.vg > !g then g := v.vg;
        if v.vcand > !best then (
          best := v.vcand;
          bv := k))
    done;
    if not (Checked.sub !free !degree < 0) then raise (Give_up Not_conflicting);
    let b =
      if !best < 0 then None
      else
        let v = !vs.(!bv) in
        Some { i_at = !best; i_name = v.vname; i_x = v.vx; i_pos = v.vcpos }
    in
    ( b,
      (if steps >= 1 then !sum else 0),
      (if steps >= 1 then !large else 0),
      if steps >= 1 && ladder_on then !g else 0 )

  let nsegs () = !nseg
end

(* The working row of [analyse_int]: the dense row ([Drow], its state module-wide, one
   analysis at a time) or segments. *)
type wrow = Wd | Wi of Learned.Irow.t

let wirow = function Wd -> Drow.to_irow () | Wi r -> r

(* The reduction of a reason over segments ([Reduce.round_to_one] or [Reduce.division],
   [keep] saying which), under the bounds just before [q]. The rungs of a segment split
   into the falsified ones and the others; a non-falsified rung that is not the pivot is
   weakened away unless [keep] says otherwise; every kept coefficient and the degree are
   divided by the pivot's coefficient, rounded up. [Ok (reduced, weakened, divisor)] when
   the postcondition holds (the pivot's coefficient 1 and the slack 0, which is
   [Reduce.conflicting_invariant] and, for these two rules, the rest of their
   postconditions by construction), the weakened terms as pieces [(seg, a, b)] in row
   order. *)
(* D-0341, BAGUETTE_PB_LIFT=on (off by default, a measurement): LIFT the reason before
   its reduction, as a propagator's explanation names the weakest bounds that justify its
   pruning. The reason propagated its pivot with slack [s] below the pivot's coefficient
   [d]; weakening FALSIFIED rungs raises the slack by their coefficients and keeps the
   propagation while it stays below [d], so up to [d - 1 - s] of falsified mass is
   weakened away, the most recently falsified first (the variables whose bound before
   [q] was set latest, each from the rungs nearest its bound). The reduced reason then
   rests on earlier, weaker facts; the reduction's postcondition (slack 0 after the
   division) holds as before, the slack before it being in [0, d). Sound: weakening is
   literal axioms, the same step as weakening an unfalsified literal. *)
let lift_setting =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_LIFT" with
    | None | Some ("" | "off") -> false
    | Some "on" -> true
    | Some v -> bad_switch "BAGUETTE_PB_LIFT" v)

let lifted_mass = ref 0

(* The trail position of the entry that set [x]'s upper (lower) bound in force just before
   [q], or -1 for the declared bound. *)
let support_before store x ~upper q =
  let rec back p =
    if p = Store.no_support then -1
    else if p < q then p
    else
      let e = Store.trail_entry store p in
      back (if upper then e.Store.sup_hi else e.Store.sup_lo)
  in
  back (if upper then Store.hi_support store x else Store.lo_support store x)

let reduce_int store ~(keep : divisor:int -> int -> bool) (r : Learned.Irow.t)
    ~(pivot : Lit.t) ~q =
  let module I = Learned.Irow in
  match pivot.Lit.v with
  | Lit.Eq _ | Lit.Bit _ -> Error Pivot_not_in_reason
  | Lit.Ge (pname, pk) ->
      let ppos = pivot.Lit.positive in
      let pseg = ref (-1) in
      Array.iteri
        (fun i (s : I.seg) ->
          if
            s.I.pos = ppos && s.I.a < pk && pk <= s.I.b
            && I.name_compare s.I.name pname = 0
          then pseg := i)
        r.I.segs;
      if !pseg < 0 then Error Pivot_not_in_reason
      else
        let last = ref (-2) and lo = ref 0 and hi = ref 0 in
        let bounds x =
          if x < 0 then (min_int, max_int)
          else (
            if x <> !last then (
              let l, h = bounds_at store x q in
              last := x;
              lo := l;
              hi := h);
            (!lo, !hi))
        in
        let ps = r.I.segs.(!pseg) in
        let plo, phi = bounds ps.I.x in
        if (ppos && phi < pk) || ((not ppos) && plo >= pk) then Error Reduction_declined
        else
          let d = ps.I.c in
          let up x = if x <= 0 then 0 else Checked.ceildiv x d in
          (* D-0341's lift: [lift.(i)] rungs of segment [i] to weaken, falsified ones. *)
          let lift = Array.make (Array.length r.I.segs) 0 in
          if !lift_setting then (
            let nf0 = ref 0 and cands = ref [] in
            Array.iteri
              (fun i (s : I.seg) ->
                let l, h = bounds s.I.x in
                let open_n, false_n =
                  if s.I.pos then
                    let m = Int.max s.I.a (Int.min s.I.b h) in
                    (m - s.I.a, s.I.b - m)
                  else
                    let m = Int.max s.I.a (Int.min s.I.b l) in
                    (s.I.b - m, m - s.I.a)
                in
                nf0 := Checked.add !nf0 (Checked.mul s.I.c open_n);
                if false_n > 0 && s.I.x >= 0 then
                  let pos = support_before store s.I.x ~upper:s.I.pos q in
                  (* nearest its bound first: ascending thresholds for a positive
                     segment, descending for a negative one *)
                  let near = if s.I.pos then -s.I.a else s.I.b in
                  cands := (pos, s.I.x, s.I.pos, near, i, false_n) :: !cands)
              r.I.segs;
            List.iter
              (fun (tm : Learned.term) -> nf0 := Checked.add !nf0 tm.Learned.coeff)
              r.I.atoms;
            let room = ref (d - 1 - Checked.sub !nf0 r.I.degree) in
            let blocked = Hashtbl.create 8 in
            List.iter
              (fun (_, x, pos, _, i, n) ->
                let c = r.I.segs.(i).I.c in
                if !room >= c && not (Hashtbl.mem blocked (x, pos)) then (
                  let t = Int.min n (!room / c) in
                  lift.(i) <- t;
                  room := !room - (t * c);
                  lifted_mass := !lifted_mass + (t * c);
                  if t < n then Hashtbl.replace blocked (x, pos) ())
                else Hashtbl.replace blocked (x, pos) ())
              (List.sort
                 (fun (p1, x1, _, n1, _, _) (p2, x2, _, n2, _, _) ->
                   if p1 <> p2 then Int.compare p2 p1
                   else if x1 <> x2 then Int.compare x1 x2
                   else Int.compare n2 n1)
                 !cands));
          let bf = I.buf (Array.length r.I.segs + 2) in
          let deg = ref r.I.degree and nf = ref 0 and weakened = ref [] in
          let open_piece i (s : I.seg) u v =
            (* the non-falsified rungs (u, v] of segment [i] *)
            if u < v then
              let piece u v =
                if u < v then
                  if keep ~divisor:d s.I.c then (
                    let c' = up s.I.c in
                    I.push bf { s with I.a = u; b = v; c = c' };
                    nf := Checked.add !nf (Checked.mul c' (v - u)))
                  else (
                    deg := Checked.sub !deg (Checked.mul s.I.c (v - u));
                    weakened := (s, u, v) :: !weakened)
              in
              if i = !pseg && u < pk && pk <= v then (
                piece u (pk - 1);
                I.push bf { s with I.a = pk - 1; b = pk; c = up s.I.c };
                nf := Checked.add !nf 1;
                piece pk v)
              else piece u v
          in
          let false_piece (s : I.seg) u v =
            if u < v then I.push bf { s with I.a = u; b = v; c = up s.I.c }
          in
          let lifted_piece (s : I.seg) u v =
            if u < v then (
              deg := Checked.sub !deg (Checked.mul s.I.c (v - u));
              weakened := (s, u, v) :: !weakened)
          in
          Array.iteri
            (fun i (s : I.seg) ->
              let l, h = bounds s.I.x in
              let t = lift.(i) in
              if s.I.pos then (
                (* [x>=k] is falsified iff k > h *)
                let m = Int.max s.I.a (Int.min s.I.b h) in
                open_piece i s s.I.a m;
                lifted_piece s m (m + t);
                false_piece s (m + t) s.I.b)
              else
                (* ~[x>=k] is falsified iff k <= l *)
                let m = Int.max s.I.a (Int.min s.I.b l) in
                false_piece s s.I.a (m - t);
                lifted_piece s (m - t) m;
                open_piece i s m s.I.b)
            r.I.segs;
          (* The atoms ([Eq]) are never falsified ([falsified_before]). *)
          let kept_atoms, weakened_atoms =
            List.partition
              (fun (tm : Learned.term) -> keep ~divisor:d tm.Learned.coeff)
              r.I.atoms
          in
          let atoms =
            List.map
              (fun (tm : Learned.term) ->
                let c' = up tm.Learned.coeff in
                nf := Checked.add !nf c';
                { tm with Learned.coeff = c' })
              kept_atoms
          in
          List.iter
            (fun (tm : Learned.term) -> deg := Checked.sub !deg tm.Learned.coeff)
            weakened_atoms;
          let degree = up !deg in
          let reduced = { I.segs = I.contents bf; atoms; degree } in
          let slack = Checked.sub !nf degree in
          if slack = 0 then Ok (reduced, List.rev !weakened, weakened_atoms, d)
          else Error (Postcondition_failed (slack, d))

(* D-0380: the rungs this analysis weakened away, recorded only under D-0341's diagnostic
   BAGUETTE_PB_VS_CLAUSE (which changes no decision) for [record_vs_cause]: per (variable
   index, polarity), the threshold ranges (a, b] a reduction weakened. Cleared at the start
   of each analysis. *)
let vk_weak_on =
  match Sys.getenv_opt "BAGUETTE_PB_VS_CLAUSE" with
  | None | Some ("" | "0" | "off") -> false
  | Some _ -> true

let vk_weak : (int * bool, (int * int) list) Hashtbl.t = Hashtbl.create 16

let vk_note_weak x pos a b =
  if a < b then
    Hashtbl.replace vk_weak (x, pos)
      ((a, b) :: Option.value (Hashtbl.find_opt vk_weak (x, pos)) ~default:[])

(* The literal axioms of a reduction's weakened pieces, in row order, as
   [Reduce.derivation] wants them: the negation of every weakened literal at its
   coefficient. *)
let weakened_axioms pieces (atoms : Learned.term list) =
  let module I = Learned.Irow in
  let acc =
    ref
      (List.map
         (fun (tm : Learned.term) -> (tm.Learned.coeff, Lit.negate tm.Learned.lit))
         atoms)
  in
  List.iter
    (fun ((s : I.seg), u, v) ->
      for k = v downto u + 1 do
        acc := (s.I.c, Lit.negate (I.lit_of s k)) :: !acc
      done)
    (List.rev pieces);
  !acc

(* The ladder rows that carry the pieces [(a, b, c)] of one name onto the threshold
   [onto] (D-0337's move, and the compact ladder lift): rungs [k > onto] of polarity
   [pos = true] go DOWN by the rows [L_v], [v] in [onto, k - 1]; rungs [k < onto] of
   polarity [pos = false] go UP by the rows [v] in [k, onto - 1]. The multiplier of [L_v]
   is the sum of the moved coefficients whose chain passes [v], the prefix sums of
   [Ladder.lift_multipliers]. [None] when the chain's ends have no ladder row (a bits
   variable, or a ladder end): for an order-encoded variable the rows of
   [Encoding.consistency_id] are every [v] strictly inside the declared domain, so the
   ends decide for the whole chain (checked under BAGUETTE_DEBUG). [Some rows]: the rows
   as [(v, multiplier, id)] in the order [Ladder.derive] writes them, built when asked. *)
let ladder_chain ~ladder_id ~name ~pos ~onto pieces =
  match pieces with
  | [] -> None
  | _ ->
      let kmin = List.fold_left (fun m (a, _, _) -> Int.min m (a + 1)) max_int pieces
      and kmax = List.fold_left (fun m (_, b, _) -> Int.max m b) min_int pieces in
      let wlo, whi = if pos then (onto, kmax - 1) else (kmin, onto - 1) in
      let ladder =
        wlo <= whi
        && Option.is_some (ladder_id name wlo)
        && Option.is_some (ladder_id name whi)
      in
      Debug.check "D-0337: a ladder whose ends have rows has every row between" (fun () ->
          (not ladder)
          ||
          let ok = ref true in
          for v = wlo to whi do
            if ladder_id name v = None then ok := false
          done;
          !ok);
      if not ladder then None
      else
        let mult v =
          List.fold_left
            (fun acc (a, b, c) ->
              let n =
                if pos then (* rungs k > v of (a, b] *) Int.max 0 (b - Int.max a v)
                else (* rungs k <= v of (a, b] *) Int.max 0 (Int.min b v - a)
              in
              Checked.add acc (Checked.mul c n))
            0 pieces
        in
        Some
          (fun () ->
            let vs =
              List.init (whi - wlo + 1) (fun i -> if pos then whi - i else wlo + i)
            in
            List.filter_map
              (fun v ->
                let m = mult v in
                if m = 0 then None
                else Option.map (fun cid -> (v, m, cid)) (ladder_id name v))
              vs)

(* WHAT AN ANALYSIS KEEPS (D-0348). Each step of [analyse_int] hands back two closures, the
   summands the derivation adds for it and its premises, and the loop keeps them until the
   row is stated ([steps_rev]). A closure keeps alive what it captures: before D-0348 the
   premises closure held the reason's [pb_row] (its term list, one pair per rung) and the
   summands of a move without ladder rows held every entry clause as a row, so every reason
   row of the conflict stayed live until the end of the analysis. An analysis of fifty steps
   over rows of four hundred terms kept some 10^5 words live, and the minor collections that
   fall inside an analysis promoted them: on hrc exp1-1-5145, at 8 000 nodes without proof,
   197 M of the run's 199 M promoted words were promoted inside the analysis and its record
   (`L`, the loop with clauses, promotes 16 M in all). So now:
   - the premises closures exist only when the premises are wanted ([premises_wanted]:
     BAGUETTE_DEBUG, or a test), and capture nothing otherwise;
   - a move's summands capture the (coefficient, id) pairs of its entry clauses, not the rows;
   - without a proof ([proof] false: the writer is null, so [introduce] states nothing and the
     [Deferred] derivation is never forced, lib/core/justify.ml [emit]) the summands are not
     kept either, unless BAGUETTE_DEBUG reads the derivation (the I-S4 check of
     lib/core/search.ml).
   The derivation, when it is forced, is the same expression built from the same summands:
   the same proof bytes, and without a proof the same search, since nothing reads it. *)
(* ===========================================================================
   THE BITS ARM ON SEGMENTS (D-0355)
   ===========================================================================

   [Ladder.instantiate]'s rewrite of a row with a bits term, made on the propagator's
   own terms into a [Learned.Irow] instead of on a [Learned.t] list, so that such a
   reason takes the integer loop's reduction ([reduce_int]) and its ladder lift like any
   other reason, instead of [Learned.of_pb_row], [Ladder.instantiate], [reduce_or_lift]
   over lists and [Irow.of_learned] (the LIST path). D-0355 section 2: on kidney-exchange
   that path was 41 % of the run under `Q` at the largest budget, a few reasons of 1 800
   terms a conflict at 4 M instructions each, 94 % of them given up after the work.

   THE SAME ROW. A block [a * X'] (every bit [i] of [x] at [a * 2^i], one polarity) is
   replaced as lib/core/ladder.ml's bits arm says: a positive block by [a * B2_(u+1)] at
   the upper bound [u] in force (by [a * @ub] at the declared high), a negative one by [a *
   B1_l] at the lower bound [l] (by [a * @lb] at the declared low), the block of the
   pivot's variable at the pivot's own atom when the polarities match. Each addition
   cancels the block's bits (their sum [a (2^n - 1)] leaves the degree) and leaves the
   atom at [a K] or [a k]. So the instantiated row is the row's other terms plus one atom
   a block, over the degree [d + sum (a deg(B) - a (2^n - 1))], and [Irow]'s normal form of
   it is unique, which makes its expansion the [Learned.t] [Ladder.instantiate] builds
   (BAGUETTE_DEBUG compares the two, row and added lines). The bound in force is
   [Ladder.frozen_hi]'s answer read off the bound chains ([bounds_at], the same frozen
   assignment, I-X6): the smallest [u] in [lo, hi] with [x <= u] established before [q] is
   [hb] clamped to [lo, hi], and [frozen_lo] mirrors it.

   THE SAME PROOF. The added lines are named in [Ladder.instantiate]'s order (the blocks
   in the order of their names, as [Learned.make] sorts bits literals) and MINTED in that
   order ([bits.bridge] is [Encoding.ensure_atom]), at the same point of the analysis,
   so the proof's lines are the ones the list path wrote. Every row this function does
   not recognise as made of clean blocks (a bit missing or repeated, two polarities in a
   block, a coefficient off [a * 2^i], an [Eq] literal, a variable [bits] does not know,
   a pivot outside its range, any product that would leave [Checked]'s range) is
   answered [None] BEFORE anything is minted, and the caller takes the list path, which
   does what it always did with it (its [Mixed_row], its [Overflow]). The one [None] after
   the minting is an overflow of the row's own arithmetic, below 2^50 not reachable, and
   it would still write nothing new: the list path then asks [bits.bridge] for the same
   atoms in the same order, which [Encoding.ensure_atom] answers from its memo.

   Under BAGUETTE_PB_LIFT=on (D-0341's lift inside [reduce_int], which the list path does
   not have) a row with a bits term keeps the list path, so that switch's rows are what
   they were. *)
type binst = {
  bi_row : Learned.Irow.t;  (** the row with every bits block replaced *)
  bi_added : (int * int) list;
      (** (multiplier, constraint id) of the lines added, in [Ladder.instantiate]'s order *)
  bi_rows : unit -> (int * Learned.t) list;
      (** the same lines as (id, row), for premises *)
}

(* ===========================================================================
   THE REASON ROWS KEPT ON SEGMENTS (D-0355)
   ===========================================================================

   A reason row's form on segments ([kept_form]: [Irow.of_raw] of it, or [split_bits] of
   a row with a bits term) depends on the row alone, and the row of an instance whose row
   does not depend on the query ([Engine.row_per_query] false) is the same at every ask:
   lib/core/propagator.ml's contract for [inst_row] ("emphatically not a function of the
   store because it reads live domains": the .opb row [r_cid] names), and an instance id
   is never given to another instance (lib/core/engine.ml [add], [remove]). So the form is
   made once per instance and kept ([memory.kept]), checked at every ask against the row
   handed over (its [r_cid] and its length), and the analysis then pays only what depends
   on the position: the reduction, and for a bits row its atoms and one merge. The caller
   says which instances qualify ([row_static], lib/core/search.ml: not per query, and not
   a learned row, whose instance the retention may evict). On a long model row this is
   where the time went once the list path was gone: the row's [of_raw], a name lookup per
   variable and, for a row whose literals do not arrive in name order, a sort of its runs
   by name (black-hole 16, rows of 2 000 Boolean selectors, 12.6 % of the run under `Q`,
   D-0355 section 4).

   What it changes: nothing in a row or a proof (the form is the one [compute] would make,
   BAGUETTE_DEBUG makes it again at every use and compares). Only rows of [kept_min]
   terms or more are kept, and at most [kept_cap] segments in all; past it the table is
   emptied and filled again, so its memory is bounded whatever the run. *)
let kept_min = 32
let kept_cap = 1 lsl 19

let form_segs = function
  | K_plain r -> Array.length r.Learned.Irow.segs + 1
  | K_bits sp ->
      Array.length sp.bs_others.Learned.Irow.segs + List.length sp.bs_blocks + 1
  | K_list -> 1

let same_form a b =
  let module I = Learned.Irow in
  match (a, b) with
  | K_plain x, K_plain y -> Learned.equal (I.expand x) (I.expand y)
  | K_bits x, K_bits y ->
      Learned.equal (I.expand x.bs_others) (I.expand y.bs_others)
      && x.bs_blocks = y.bs_blocks
  | K_list, K_list -> true
  | _ -> false

(* [split_bits]: what of a row with a bits term does not depend on the position ([bsplit],
   defined with the analysis's memory above). It answers [None] for every row that is not
   made of clean blocks, and for a row whose coefficients sum past 2^50 (so that no sum
   the list path makes in another order can overflow where this one does not, and the
   reverse). *)
let big v = v > 1 lsl 50 || v < -(1 lsl 50)

let split_bits ~(bits : Ladder.bits) ~(var_of : string -> int) (r : Propagator.pb_row) :
    bsplit option =
  let module I = Learned.Irow in
  let exception Decline in
  try
    (* One pass: the bits terms, sign-normalised as [Learned.make] does, the others kept
       as the propagator gave them ([Irow.of_raw] normalises those itself). *)
    let d = ref r.Propagator.r_degree and others = ref [] and bitst = ref [] in
    let mass = ref 0 in
    List.iter
      (fun ((c, (l : Lit.t)) as t) ->
        if big c then raise Decline;
        mass := !mass + abs c;
        if big !mass then raise Decline;
        match l.Lit.v with
        | Lit.Bit (x, i) ->
            if c > 0 then bitst := (x, i, c, l.Lit.positive) :: !bitst
            else if c < 0 then (
              d := Checked.sub !d c;
              bitst := (x, i, Checked.neg c, not l.Lit.positive) :: !bitst)
        | Lit.Eq _ -> raise Decline
        | Lit.Ge _ -> others := t :: !others)
      r.Propagator.r_terms;
    if big !d then raise Decline;
    let by_name (x1, i1, _, _) (x2, i2, _, _) =
      let c = if x1 == x2 then 0 else String.compare x1 x2 in
      if c <> 0 then c else Int.compare i1 i2
    in
    let bitst = List.sort by_name !bitst in
    let rec blocks acc = function
      | [] -> List.rev acc
      | (x, 0, a, pos) :: rest ->
          let lo, hi, n =
            match bits.Ladder.bits_var x with Some b -> b | None -> raise Decline
          in
          let rec take i = function
            | (y, j, c, p) :: rest when y == x || String.equal y x ->
                if j <> i || p <> pos || c <> Checked.mul a (1 lsl i) then raise Decline;
                take (i + 1) rest
            | rest -> (i, rest)
          in
          let m, rest = take 1 rest in
          if m <> n then raise Decline;
          let xv = var_of x in
          if xv < 0 then raise Decline;
          blocks ((x, a, pos, lo, hi, n, xv) :: acc) rest
      | _ -> raise Decline
    in
    let bs_blocks = blocks [] bitst in
    Some { bs_others = I.of_raw ~var_of (List.rev !others) !d; bs_blocks }
  with Decline | Checked.Overflow _ -> None

(* The instantiation at the position [q], with [pivot]: each block's line (its atom, or
   the declared bound row), the atom's term and what it adds to the degree, read before
   anything is minted; then the lines minted in block order, as [Ladder.instantiate]'s
   [List.map block blocks]. *)
let instantiate_split ~(bits : Ladder.bits) store ~q ~(pivot : Lit.t option) (sp : bsplit)
    : binst option =
  let module I = Learned.Irow in
  let exception Decline in
  try
    let planned =
      List.map
        (fun (x, a, pos, lo, hi, n, xv) ->
          let at_pivot =
            match pivot with
            | Some ({ Lit.v = Lit.Ge (y, v); _ } as p)
              when String.equal x y && Bool.equal p.Lit.positive pos ->
                if v <= lo || v > hi then raise Decline;
                Some v
            | _ -> None
          in
          let atom =
            match at_pivot with
            | Some _ -> at_pivot
            | None ->
                let l, h = bounds_at store xv q in
                if pos then
                  let u = Int.min hi (Int.max lo h) in
                  if u >= hi then None else Some (u + 1)
                else
                  let l = Int.min hi (Int.max lo l) in
                  if l <= lo then None else Some l
          in
          let full = (1 lsl n) - 1 in
          let coef, deg =
            match (pos, atom) with
            | true, Some v -> ((1 lsl n) - (v - lo), (1 lsl n) - (v - lo))
            | true, None -> (0, full - (hi - lo))
            | false, Some v -> (v - lo, v - lo)
            | false, None -> (0, 0)
          in
          let ac = Checked.mul a coef and ad = Checked.mul a deg in
          let af = Checked.mul a full in
          if big af || big ad || big ac then raise Decline;
          (x, a, pos, lo, hi, n, atom, ac, Checked.sub ad af))
        sp.bs_blocks
    in
    let gain =
      List.fold_left (fun g (_, _, _, _, _, _, _, _, dg) -> Checked.add g dg) 0 planned
    in
    if big gain || big (sp.bs_others.I.degree + gain) then raise Decline;
    let added =
      List.map
        (fun (x, a, pos, _, _, _, atom, _, _) ->
          let cid =
            match (pos, atom) with
            | true, Some v -> snd (bits.Ladder.bridge x v)
            | true, None -> snd (bits.Ladder.bound_rows x)
            | false, Some v -> fst (bits.Ladder.bridge x v)
            | false, None -> fst (bits.Ladder.bound_rows x)
          in
          (a, cid))
        planned
    in
    let atoms =
      List.filter_map
        (fun (x, _, pos, _, _, _, atom, ac, _) ->
          match atom with
          | None -> None
          | Some v ->
              let l = Lit.ge x v in
              Some (ac, if pos then l else Lit.negate l))
        planned
    in
    let var_of_atoms =
      let xs = List.map (fun (x, _, _, _, _, _, xv) -> (x, xv)) sp.bs_blocks in
      fun name ->
        match List.assq_opt name xs with
        | Some xv -> xv
        | None -> ( match List.assoc_opt name xs with Some xv -> xv | None -> -1)
    in
    let row = I.combine sp.bs_others 1 (I.of_raw ~var_of:var_of_atoms atoms gain) 1 in
    let bi_rows () =
      List.map2
        (fun (x, _, pos, lo, hi, n, atom, _, _) (_, cid) ->
          ( cid,
            match (pos, atom) with
            | true, Some v -> Ladder.b2_row x ~lo ~n v
            | true, None -> Ladder.ub_row x ~lo ~hi ~n
            | false, Some v -> Ladder.b1_row x ~lo ~n v
            | false, None -> Ladder.lb_row x ~n ))
        planned added
    in
    Some { bi_row = row; bi_added = added; bi_rows }
  with Decline | Checked.Overflow _ -> None

(* The derivation of the instantiated row from the reason's own, as
   [Ladder.derive_instantiated]: one `pol` adding the lines at their multipliers. *)
let derive_binst (added : (int * int) list) (e : Explanation.t) : Explanation.t =
  match added with
  | [] -> e
  | _ ->
      Explanation.combine
        (Explanation.term 1 e
        :: List.map (fun (m, cid) -> Explanation.term m (Explanation.model_row cid)) added
        )
        1

let no_summands () = []

(* D-0380: the minimisation phase's counts ([minimise_then_finish] in [analyse_int]): rows
   minimised (at least one step) and their steps, rows with nothing to remove, phases given
   up. Printed under BAGUETTE_DIAG with the PB analysis's counts. *)
let min_rows = ref 0
let min_steps = ref 0
let min_none = ref 0
let min_aborted = ref 0

let () =
  if diag_on then
    at_exit (fun () ->
        if !min_rows + !min_none + !min_aborted > 0 then
          Printf.eprintf "diag: pb-minimise rows=%d steps=%d nothing=%d given_up=%d\n%!"
            !min_rows !min_steps !min_none !min_aborted)

let analyse_int ?(stop = fun () -> false) ?(bits = Ladder.no_bits) ?(proof = true)
    ?(row_static = fun _ -> false) ?(entry_clause = fun ~at:_ ~pivot:_ -> None)
    ?(conflict_clause = fun () -> None) ?minimise store (c : Store.conflict)
    ~(row_of : ?query:Propagator.row_query -> int -> Propagator.pb_row option)
    ~(name_of : int -> string) ~(ladder_id : string -> int -> int option)
    ~(break_ladder : bool) ~(reduction : Reduce.t) : result =
  let module I = Learned.Irow in
  let conflict_level = Store.level store in
  let max_steps = Store.trail_length store + 1 in
  let budget = !budget_setting in
  let keep =
    if reduction == Reduce.division then fun ~divisor:_ _ -> false
    else fun ~divisor a -> a mod divisor = 0
  in
  let premises_wanted = !report_derived_premises || Debug.enabled in
  (* What a step keeps for the derivation (D-0348): its summands only when the row will be
     stated ([proof], or BAGUETTE_DEBUG, whose checks read the derivation), its premises
     only when they are wanted. See "WHAT AN ANALYSIS KEEPS" above [analyse_int]. *)
  let summands_wanted = proof || Debug.enabled in
  Vread.start ();
  let var_named = var_named_last store in
  let var_of name = match var_named name with Some v -> Var.to_int v | None -> -1 in
  (* The first trail position of the conflict level. *)
  let q_cl = Store.trail_mark_at store (conflict_level - 1) in
  Debug.check "D-0337: the conflict level starts at its trail mark" (fun () ->
      q_cl >= Store.trail_length store || Store.level_of_index store q_cl = conflict_level);
  (* [row_of] under BAGUETTE_PB_BUDGET, as in [analyse_core]. D-0358: a row whose form is
     kept is not fetched ([frow]); the budget counts its length all the same. Under
     BAGUETTE_DEBUG every row is fetched, so that [form_of] checks the kept form against it. *)
  let mem = memory_of store in
  let spent = ref 0 in
  let spend n =
    spent := !spent + n;
    if budget > 0 && !spent > budget then raise (Give_up (Over_budget !spent))
  in
  let engine_row_of = row_of in
  let kept_frow ~query id =
    if Debug.enabled || not (row_static id) then None
    else
      match Hashtbl.find_opt mem.kept id with
      | Some k when k.k_nobase ->
          Some
            {
              f_row =
                lazy
                  (match engine_row_of ~query id with
                  | Some r -> r
                  | None -> invalid_arg "Pb_analysis: a kept row has no row (D-0358)");
              f_cid = k.k_cid;
              f_len = k.k_len;
              f_base = false;
            }
      | _ -> None
  in
  let row_of ~query id =
    (if budget > 0 then
       match Hashtbl.find_opt mem.row_len id with
       | Some n when n >= 0 && !spent + n > budget ->
           raise (Give_up (Over_budget (!spent + n)))
       | _ -> ());
    match kept_frow ~query id with
    | Some f ->
        Hashtbl.replace mem.row_len id f.f_len;
        spend f.f_len;
        Some f
    | None -> (
        match engine_row_of ~query id with
        | None ->
            Hashtbl.replace mem.row_len id (-1);
            None
        | Some r ->
            let f = frow_of r in
            Hashtbl.replace mem.row_len id f.f_len;
            spend f.f_len;
            Some f)
  in
  let nsteps = ref 0 and work = ref 0 in
  let base_of (f : frow) =
    if not f.f_base then Explanation.model_row f.f_cid
    else
      match (Lazy.force f.f_row).Propagator.r_base with
      | Some b -> b.Propagator.b_expl
      | None -> Explanation.model_row f.f_cid
  in
  (* The premises a row brings, for [antecedent_rows], built only when wanted. *)
  let premises_of (f : frow) r0 =
    let r = Lazy.force f.f_row in
    match r.Propagator.r_base with
    | None -> [ (r.Propagator.r_cid, r0) ]
    | Some b ->
        List.map
          (fun (pr : Propagator.pb_row) -> (pr.Propagator.r_cid, Learned.of_pb_row pr))
          (Lazy.force b.Propagator.b_premises)
  in
  let has_bit (r : Propagator.pb_row) =
    List.exists
      (fun (_, (l : Lit.t)) -> match l.Lit.v with Lit.Bit _ -> true | _ -> false)
      r.Propagator.r_terms
  in
  (* A row's form on segments, kept for instance [id] when [row_static id] ("THE REASON
     ROWS KEPT ON SEGMENTS", D-0355). *)
  let form_of ?id (f : frow) =
    let compute () =
      let r = Lazy.force f.f_row in
      if has_bit r then
        match timed ph_instantiate (fun () -> split_bits ~bits ~var_of r) with
        | None -> K_list
        | Some sp -> K_bits sp
      else
        K_plain
          (timed ph_reason_row (fun () ->
               I.of_raw ~var_of r.Propagator.r_terms r.Propagator.r_degree))
    in
    match id with
    | Some id when row_static id -> (
        let len = f.f_len in
        match Hashtbl.find_opt mem.kept id with
        | Some k when k.k_cid = f.f_cid && k.k_len = len ->
            Debug.check "D-0355: a kept form is its row's form" (fun () ->
                same_form k.k_form (compute ()));
            k.k_form
        | old ->
            let fm = compute () in
            if len >= kept_min then (
              (match old with
              | Some k -> mem.kept_segs <- mem.kept_segs - form_segs k.k_form
              | None -> ());
              let n = form_segs fm in
              if mem.kept_segs + n > kept_cap then (
                Hashtbl.reset mem.kept;
                mem.kept_segs <- 0);
              Hashtbl.replace mem.kept id
                { k_cid = f.f_cid; k_len = len; k_form = fm; k_nobase = not f.f_base };
              mem.kept_segs <- mem.kept_segs + n);
            fm)
    | _ -> compute ()
  in
  (* A reason, prepared: reduced on [pivot] under the assignment just before [at] (just
     after it for a clause, as [analyse_core]'s [prepare]), as segments, with the summand
     the derivation adds for it at coefficient 1 (a closure: built when the row is
     stated) and its premises (a closure). Over segments, a row with a bits term
     instantiated on segments first ([instantiate_split], D-0355); the list rule on its
     expansion only for a bits row that function does not recognise, or under
     BAGUETTE_PB_LIFT=on. *)
  let prepare ?(clause = false) ?id (f : frow) ~at ~(pivot : Lit.t) =
    let q = if clause then at + 1 else at in
    let base = base_of f in
    let list_path () =
      let r = Lazy.force f.f_row in
      if diag_on then (
        incr rs_list;
        rs_list_terms := !rs_list_terms + f.f_len;
        rs_list_bits :=
          !rs_list_bits
          + List.length
              (List.filter
                 (fun (_, (l : Lit.t)) -> Lit.is_bit l.Lit.v)
                 r.Propagator.r_terms));
      let falsified_at_prop = falsified_before store ~at:q in
      let r0 = Learned.of_pb_row r in
      let rr, base, bridge_rows =
        if not (Ladder.has_bits r0) then (r0, base, [])
        else
          match
            timed ph_instantiate (fun () ->
                Ladder.instantiate ~bits ~row:r0 ~pivot:(Some pivot)
                  ~falsified:falsified_at_prop)
          with
          | Error m -> raise (Give_up (Mixed_row m))
          | Ok i ->
              ( i.Ladder.inst,
                Ladder.derive_instantiated i base,
                List.map (fun (_, id, r) -> (id, r)) i.Ladder.added )
      in
      let falsified = row_memo_bool (lits_array rr) falsified_at_prop in
      if coeff_of rr pivot = None then raise (Give_up Pivot_not_in_reason);
      let o, wrap, lift =
        reduce_or_lift ~stop ~ladder_id ~break_ladder ~reduction rr pivot falsified
      in
      if vk_weak_on then (
        let kept = Hashtbl.create 16 in
        List.iter
          (fun (tm : Learned.term) -> Hashtbl.replace kept tm.Learned.lit ())
          (Learned.terms o.Reduce.reduced);
        List.iter
          (fun (tm : Learned.term) ->
            let l = tm.Learned.lit in
            match l.Lit.v with
            | Lit.Ge (n, k) when not (Hashtbl.mem kept l) -> (
                match Store.var_named store n with
                | Some v -> vk_note_weak (Var.to_int v) l.Lit.positive (k - 1) k
                | None -> ())
            | Lit.Ge _ | Lit.Eq _ | Lit.Bit _ -> ())
          (Learned.terms rr));
      if diag_on then (
        incr rs_list_ok;
        if Option.is_some lift then incr rs_list_lifted);
      let derive () = o.Reduce.derive (wrap base) in
      let prem =
        if not premises_wanted then fun () -> []
        else fun () ->
          premises_of f r0 @ bridge_rows
          @ match lift with None -> [] | Some lt -> lt.Ladder.rows
      in
      (I.of_learned ~var_of o.Reduce.reduced, derive, prem)
    in
    (* A reason over segments: [ri], derived from the reason's own derivation by [base ()]
       (the reason itself, or its bits blocks instantiated), with [extra0] the lines that
       derivation adds beyond the reason (premises only). Reduced over segments, with the
       ladder lift as the retry. *)
    let on_segments (ri : I.t) (base : unit -> Explanation.t) extra0 =
      (* A reduction that holds, with the derivation of the row it reduced from [base]
         ([wrap]) and that row's premises beyond the reason's own ([extra]). *)
      let finish (rr : I.t) wrap extra (reduced, pieces, watoms, d) =
        Debug.check "D-0337: the reduction over segments equals Reduce's on the expansion"
          (fun () ->
            let falsified = falsified_before store ~at:q in
            let v = { Reduce.row = I.expand rr; pivot; falsified } in
            if !lift_setting then
              (* D-0341's lift weakens falsified rungs [Reduce] keeps: the postcondition
                 is checked on its own, the pivot at 1 and the slack 0 *)
              let e = I.expand reduced in
              coeff_of e pivot = Some 1
              && Checked.sub
                   (List.fold_left
                      (fun a (tm : Learned.term) ->
                        if falsified tm.Learned.lit then a else a + tm.Learned.coeff)
                      0 (Learned.terms e))
                   (Learned.degree e)
                 = 0
            else
              match reduction.Reduce.reduce v with
              | None -> false
              | Some o ->
                  Learned.equal o.Reduce.reduced (I.expand reduced)
                  && Reduce.postcondition_holds reduction v o);
        if vk_weak_on then
          List.iter (fun ((sg : I.seg), u, v) -> vk_note_weak sg.I.x sg.I.pos u v) pieces;
        let derive () =
          Reduce.derivation ~weakened:(weakened_axioms pieces watoms) ~divisor:d (wrap ())
        in
        let prem =
          if not premises_wanted then fun () -> []
          else fun () ->
            premises_of f (Learned.of_pb_row (Lazy.force f.f_row)) @ extra0 () @ extra ()
        in
        (reduced, derive, prem)
      in
      match timed ph_reduce (fun () -> reduce_int store ~keep ri ~pivot ~q) with
      | Ok res -> finish ri base (fun () -> []) res
      | Error (Pivot_not_in_reason as f) -> raise (Give_up f)
      | Error e0 -> (
          (* THE LADDER LIFT over segments (M2-L11, [Ladder.lift] a range at once): the
             reason's rungs of the pivot's variable and polarity that are not falsified
             and entail the pivot are carried onto it by the ladder rows, and the
             reduction is tried again. The original failure is reported when it does not
             help, as [reduce_or_lift] reports it. *)
          let lifted =
            timed ph_lift (fun () ->
                match pivot.Lit.v with
                | Lit.Eq _ | Lit.Bit _ -> None
                | Lit.Ge (name, k) -> (
                    let pp = pivot.Lit.positive and x = var_of name in
                    if x < 0 then None
                    else
                      let lo, hi = bounds_at store x q in
                      let lo, hi = if pp then (k, hi) else (lo, k - 1) in
                      if lo >= hi then None
                      else
                        let lifted, pieces, _ =
                          I.move ri ~name ~x ~pos:pp ~lo ~hi ~onto:k
                        in
                        match ladder_chain ~ladder_id ~name ~pos:pp ~onto:k pieces with
                        | None -> None
                        | Some rows -> Some (lifted, name, rows)))
          in
          match lifted with
          | None -> raise (Give_up e0)
          | Some (lifted, name, rows) -> (
              match
                timed ph_reduce (fun () -> reduce_int store ~keep lifted ~pivot ~q)
              with
              | Error _ -> raise (Give_up e0)
              | Ok res ->
                  (* [Ladder.derive], the break lane included *)
                  let wrap () =
                    let bump = ref break_ladder in
                    Explanation.combine
                      (Explanation.term 1 (base ())
                      :: List.map
                           (fun (_, m, cid) ->
                             let m =
                               if !bump then (
                                 bump := false;
                                 m + 1)
                               else m
                             in
                             Explanation.term m (Explanation.model_row cid))
                           (rows ()))
                      1
                  in
                  finish lifted wrap
                    (fun () ->
                      List.map
                        (fun (v, _, cid) -> (cid, Ladder.ladder_row ~name v))
                        (rows ()))
                    res))
    in
    match form_of ?id f with
    | K_list -> list_path ()
    | K_bits _ when !lift_setting -> list_path ()
    | K_bits sp -> (
        match
          timed ph_instantiate (fun () ->
              instantiate_split ~bits store ~q ~pivot:(Some pivot) sp)
        with
        | None -> list_path ()
        | Some bi ->
            Debug.check "D-0355: the bits arm on segments is Ladder.instantiate's"
              (fun () ->
                match
                  Ladder.instantiate ~bits
                    ~row:(Learned.of_pb_row (Lazy.force f.f_row))
                    ~pivot:(Some pivot)
                    ~falsified:(falsified_before store ~at:q)
                with
                | Error _ -> false
                | Ok i ->
                    Learned.equal i.Ladder.inst (I.expand bi.bi_row)
                    && List.map (fun (m, cid, _) -> (m, cid)) i.Ladder.added = bi.bi_added);
            if diag_on then (
              incr rs_bits_int;
              rs_int_terms := !rs_int_terms + f.f_len);
            on_segments bi.bi_row
              (fun () -> derive_binst bi.bi_added base)
              (if premises_wanted then bi.bi_rows else fun () -> []))
    | K_plain ri ->
        if diag_on then (
          incr rs_int;
          rs_int_terms := !rs_int_terms + f.f_len);
        on_segments ri (fun () -> base) (fun () -> [])
  in
  (* --------------------------------------------------------------- the scan *)
  let scan (w : I.t) ~steps =
    let sum = ref 0 and largest = ref 0 and free = ref 0 and best = ref None in
    let glargest = ref 0 in
    let n = Array.length w.I.segs in
    let i = ref 0 in
    while !i < n do
      let s0 = w.I.segs.(!i) in
      let j = I.run_end w ~from:!i in
      let x = s0.I.x in
      (* this variable's reads, once per analysis ([Vread], D-0344) *)
      if x >= 0 then Vread.fill store ~q:q_cl x;
      let lo = if x < 0 then min_int else Array.unsafe_get !Vread.lo x
      and hi = if x < 0 then max_int else Array.unsafe_get !Vread.hi x in
      let up_movers = if x < 0 then [] else Array.unsafe_get !Vread.up x
      and lo_movers = if x < 0 then [] else Array.unsafe_get !Vread.dn x in
      (* D-0341, the stop read through the ladder: the variable's bounds before the
         conflict level, and the mass of each of its two groups (its positive rungs, its
         negative ones) unassigned there, the rungs [lb < k <= hb] of either polarity. *)
      let ladder = steps >= 1 && x >= 0 && !ladder_stop_setting in
      let lb = if not ladder then 0 else Array.unsafe_get !Vread.lb x
      and hb = if not ladder then 0 else Array.unsafe_get !Vread.hb x in
      let gpos = ref 0 and gneg = ref 0 in
      for k = !i to j - 1 do
        Baguette_proof.Deadline.poll 1;
        let s = w.I.segs.(k) in
        let c = s.I.c in
        let count u v = if v > u then v - u else 0 in
        let nf, ncl, cand =
          if s.I.pos then
            (* [x>=k]: falsified iff k > hi *)
            let nf = count s.I.a (Int.min s.I.b hi) in
            let mv = up_movers in
            match mv with
            | [] -> (nf, 0, None)
            | _ ->
                let h_before = Array.unsafe_get !Vread.hb x in
                let ncl = count (Int.max s.I.a hi) (Int.min s.I.b h_before) in
                let cand =
                  if ncl = 0 then None
                  else
                    List.find_map
                      (fun (p, (e : Store.entry)) ->
                        let nh = Domain.hi e.Store.now and oh = Domain.hi e.Store.old in
                        let u = Int.max s.I.a nh and v = Int.min s.I.b oh in
                        if
                          u < v
                          && ((not (Reason.is_empty e.Store.reason))
                             || Int.max u (nh + 1) < v)
                        then Some p
                        else None)
                      mv
                in
                (nf, ncl, cand)
          else
            (* ~[x>=k]: falsified iff k <= lo *)
            let nf = count (Int.max s.I.a lo) s.I.b in
            let mv = lo_movers in
            match mv with
            | [] -> (nf, 0, None)
            | _ ->
                let l_before = Array.unsafe_get !Vread.lb x in
                let ncl = count (Int.max s.I.a l_before) (Int.min s.I.b lo) in
                let cand =
                  if ncl = 0 then None
                  else
                    List.find_map
                      (fun (p, (e : Store.entry)) ->
                        let nl = Domain.lo e.Store.now and ol = Domain.lo e.Store.old in
                        let u = Int.max s.I.a ol and v = Int.min s.I.b nl in
                        if
                          u < v
                          && ((not (Reason.is_empty e.Store.reason))
                             || u < Int.min v (nl - 1))
                        then Some p
                        else None)
                      mv
                in
                (nf, ncl, cand)
        in
        if nf > 0 then (
          let m = Checked.mul c nf in
          free := Checked.add !free m;
          if steps >= 1 then (
            sum := Checked.add !sum m;
            if c > !largest then largest := c));
        if ncl > 0 && steps >= 1 then (
          sum := Checked.add !sum (Checked.mul c ncl);
          if c > !largest then largest := c);
        (if ladder then
           let u = count (Int.max s.I.a lb) (Int.min s.I.b hb) in
           if u > 0 then
             (* not through an alias of the two refs, which would put them on the heap *)
             if s.I.pos then gpos := Checked.add !gpos (Checked.mul c u)
             else gneg := Checked.add !gneg (Checked.mul c u));
        match cand with
        | Some p -> (
            match !best with
            | Some b when b.i_at >= p -> ()
            | _ -> best := Some { i_at = p; i_name = s.I.name; i_x = x; i_pos = s.I.pos })
        | None -> ()
      done;
      if !gpos > !glargest then glargest := !gpos;
      if !gneg > !glargest then glargest := !gneg;
      i := j
    done;
    List.iter
      (fun (tm : Learned.term) ->
        free := Checked.add !free tm.Learned.coeff;
        if steps >= 1 then (
          sum := Checked.add !sum tm.Learned.coeff;
          if tm.Learned.coeff > !largest then largest := tm.Learned.coeff))
      w.I.atoms;
    if not (Checked.sub !free w.I.degree < 0) then raise (Give_up Not_conflicting);
    if diag_on then (
      let m = Array.length w.I.segs + List.length w.I.atoms in
      work := !work + m;
      pd.Counters.pd_terms <- pd.Counters.pd_terms + m);
    (!best, !sum, !largest, !glargest)
  in
  (* The working row's operations (D-0346): the dense row's, or [Irow]'s on segments, the
     dense row read back and the operation made on segments when it cannot ("THE DENSE
     WORKING ROW"). Under BAGUETTE_DEBUG each dense one is compared with the segment one. *)
  let wlen = function Wd -> Drow.length () | Wi r -> I.length r in
  let same_best (a : icand option) (b : icand option) =
    match (a, b) with
    | None, None -> true
    | Some a, Some b ->
        a.i_at = b.i_at && a.i_x = b.i_x && a.i_pos = b.i_pos
        && String.equal a.i_name b.i_name
    | _ -> false
  in
  let wscan w ~steps =
    match w with
    | Wi r -> (w, scan r ~steps)
    | Wd -> (
        match Drow.scan store ~q_cl ~steps with
        | (best, sum, largest, glargest) as res ->
            if diag_on then (
              let m = Drow.nsegs () in
              work := !work + m;
              pd.Counters.pd_terms <- pd.Counters.pd_terms + m);
            Debug.check "D-0346: the dense scan is the segment scan" (fun () ->
                let b', s', l', g' = scan (Drow.to_irow ()) ~steps in
                same_best best b' && sum = s' && largest = l' && glargest = g');
            (Wd, res)
        | exception Checked.Overflow _ ->
            let r = Drow.to_irow () in
            (Wi r, scan r ~steps))
  in
  let wmove w ~name ~x ~pos ~lo ~hi ~onto =
    match w with
    | Wi r ->
        let r', pieces, mass = I.move r ~name ~x ~pos ~lo ~hi ~onto in
        (Wi r', pieces, mass)
    | Wd -> (
        let before = if Debug.enabled then Some (Drow.to_irow ()) else None in
        match Drow.move ~x ~name ~pos ~lo ~hi ~onto with
        | pieces, mass ->
            Debug.check "D-0346: the dense move is Irow.move" (fun () ->
                let r', p', m' = I.move (Option.get before) ~name ~x ~pos ~lo ~hi ~onto in
                Learned.equal (I.expand (Drow.to_irow ())) (I.expand r')
                && pieces = p' && mass = m');
            (Wd, pieces, mass)
        | exception Checked.Overflow _ ->
            let r', pieces, mass = I.move (Drow.to_irow ()) ~name ~x ~pos ~lo ~hi ~onto in
            (Wi r', pieces, mass))
  in
  let wcoeff w ~name ~x ~pos k =
    match w with Wd -> Drow.coeff ~x ~pos k | Wi r -> I.coeff r ~name ~x ~pos k
  in
  let wcombine w (reduced : I.t) a =
    match w with
    | Wi r -> Wi (I.combine r 1 reduced a)
    | Wd -> (
        let before = if Debug.enabled then Some (Drow.to_irow ()) else None in
        match Drow.add reduced a with
        | () ->
            Debug.check "D-0346: the dense combination is Irow.combine" (fun () ->
                Learned.equal
                  (I.expand (Drow.to_irow ()))
                  (I.expand (I.combine (Option.get before) 1 reduced a)));
            Wd
        | exception (Drow.Bail | Checked.Overflow _) ->
            Wi (I.combine (Drow.to_irow ()) 1 reduced a))
  in
  (* ----------------------------------------------------------------- a step *)
  (* What a step adds to the derivation, kept as closures until the row is stated: the
     summands after [term 1 (the row so far)], and the premises. *)
  let step ?(force_clause = false) (w : wrow) (cd : icand) =
    let e = Store.trail_entry store cd.i_at in
    let name = cd.i_name and x = cd.i_x and pos = cd.i_pos in
    let onto, lo, hi =
      if pos then
        let h = Domain.hi e.Store.now in
        (h + 1, h + 1, Domain.hi e.Store.old)
      else
        let l = Domain.lo e.Store.now in
        (l, Domain.lo e.Store.old, l - 1)
    in
    (* 1. the move *)
    let wb = if Debug.enabled then wirow w else I.empty in
    if diag_on then (
      Array.fill gu_last 0 7 0;
      gu_last.(0) <- wlen w);
    let w1, pieces, _mass =
      timed ph_combine (fun () -> wmove w ~name ~x ~pos ~lo ~hi ~onto)
    in
    if diag_on then (
      gu_last.(1) <- wlen w1;
      gu_last.(6) <- gu_last.(1));
    let move_summands, move_premises =
      match pieces with
      | [] -> ((fun () -> []), fun () -> [])
      | _ -> (
          match ladder_chain ~ladder_id ~name ~pos ~onto pieces with
          | Some rows ->
              Debug.check "D-0337: the move equals the sum of its ladder rows" (fun () ->
                  Learned.equal
                    (I.expand (wirow w1))
                    (Learned.add_multiples (I.expand wb)
                       (List.map
                          (fun (v, m, _) -> (m, Ladder.ladder_row ~name v))
                          (rows ()))));
              ( (fun () ->
                  List.map
                    (fun (_, m, cid) -> Explanation.term m (Explanation.model_row cid))
                    (rows ())),
                fun () ->
                  List.map (fun (v, _, cid) -> (cid, Ladder.ladder_row ~name v)) (rows ())
              )
          | None ->
              (* the ladder clauses of D-0328, one per moved rung, written now *)
              let clauses =
                List.concat_map
                  (fun (a, b, c) ->
                    List.init (b - a) (fun i ->
                        let lit = { Lit.v = Lit.Ge (name, a + 1 + i); positive = pos } in
                        match entry_clause ~at:cd.i_at ~pivot:(Lit.negate lit) with
                        | Some r -> (c, r)
                        | None -> raise (Give_up (No_row (name_of e.Store.prop)))))
                  pieces
              in
              let ids =
                List.map
                  (fun (c, (r : Propagator.pb_row)) -> (c, r.Propagator.r_cid))
                  clauses
              in
              ( (fun () ->
                  List.map
                    (fun (c, cid) -> Explanation.term c (Explanation.model_row cid))
                    ids),
                if not premises_wanted then fun () -> []
                else fun () ->
                  List.map
                    (fun (_, (r : Propagator.pb_row)) ->
                      (r.Propagator.r_cid, Learned.of_pb_row r))
                    clauses ))
    in
    (* 2. the resolution of [onto] *)
    let lit_onto = { Lit.v = Lit.Ge (name, onto); positive = pos } in
    let a = wcoeff w1 ~name ~x ~pos onto in
    if Reason.is_empty e.Store.reason || a = 0 then
      (w1, lit_onto, move_summands, move_premises)
    else
      let p = Lit.negate lit_onto in
      let as_clause f =
        match entry_clause ~at:cd.i_at ~pivot:p with
        | Some r -> prepare ~clause:true (frow_of r) ~at:cd.i_at ~pivot:p
        | None -> raise (Give_up f)
      in
      let reduced, derive, prem =
        match
          if force_clause then None
          else
            timed ph_reason_row (fun () ->
                row_of
                  ~query:{ Propagator.q_at = cd.i_at; q_pivot = Some p; q_pb_only = true }
                  e.Store.prop)
        with
        | Some r -> (
            let derived = r.f_base in
            if diag_on then gu_last.(2) <- r.f_len;
            if derived then incr derived_offered;
            try
              let prepared = prepare ~id:e.Store.prop r ~at:cd.i_at ~pivot:p in
              if derived then incr derived_used;
              prepared
            with
            | Give_up
                (( Postcondition_failed _ | Reduction_declined | Pivot_not_in_reason
                 | Mixed_row _ ) as f)
            ->
              as_clause f)
        | None -> as_clause (No_row (name_of e.Store.prop))
      in
      let w2 =
        try timed ph_combine (fun () -> wcombine w1 reduced a)
        with Checked.Overflow m -> raise (Give_up (Overflow m))
      in
      if budget > 0 then spend (wlen w2);
      if diag_on then (
        let f, nf = gu_reason_split store reduced ~q:cd.i_at in
        gu_last.(3) <- I.length reduced;
        gu_last.(4) <- f;
        gu_last.(5) <- nf;
        gu_last.(6) <- wlen w2);
      ( w2,
        lit_onto,
        (fun () -> move_summands () @ [ Explanation.term a (derive ()) ]),
        fun () -> move_premises () @ prem () )
  in
  (* ------------------------------------------------- the row kept short (D-0379) *)
  (* BAGUETTE_PB_SHORT: the working row over the cap shortened, with what the step adds to
     the derivation for it (literal axioms, ladder rows) and its premises. *)
  let shorten (w : wrow) =
    let r0 = wirow w in
    let r = ref r0 and moves = ref [] and nm = ref 0 in
    (if !short_setting.s_level then
       (* each variable and polarity of the row once, in the row's order *)
       let seen = Hashtbl.create 16 in
       Array.iter
         (fun (s : I.seg) ->
           let x = s.I.x in
           if x >= 0 && not (Hashtbl.mem seen (x, s.I.pos)) then (
             Hashtbl.replace seen (x, s.I.pos) ();
             let name = s.I.name and pos = s.I.pos in
             List.iter
               (fun (_, u, v) ->
                 (* the present rungs of (u, v] at this polarity *)
                 let ks = ref [] in
                 Array.iter
                   (fun (t : I.seg) ->
                     if t.I.pos = pos && I.same_var t s then
                       for k = Int.max t.I.a u + 1 to Int.min t.I.b v do
                         ks := k :: !ks
                       done)
                   !r.I.segs;
                 match !ks with
                 | [] | [ _ ] -> ()
                 | ks -> (
                     let kmin = List.fold_left Int.min max_int ks
                     and kmax = List.fold_left Int.max min_int ks in
                     let lo, hi, onto =
                       if pos then (kmin, kmax, kmin) else (kmin - 1, kmax - 1, kmax)
                     in
                     let r', pieces, _ = I.move !r ~name ~x ~pos ~lo ~hi ~onto in
                     match ladder_chain ~ladder_id ~name ~pos ~onto pieces with
                     | None -> ()
                     | Some rows ->
                         Debug.check "D-0379: the level move equals its ladder rows"
                           (fun () ->
                             Learned.equal (I.expand r')
                               (Learned.add_multiples (I.expand !r)
                                  (List.map
                                     (fun (v, m, _) -> (m, Ladder.ladder_row ~name v))
                                     (rows ()))));
                         nm := !nm + List.length ks - 1;
                         moves := (name, rows) :: !moves;
                         r := r'))
               (level_intervals store x ~upper:pos)))
         r0.I.segs);
    let r, ws, nw =
      match !short_setting.s_weaken with
      | Sw_none -> (!r, [], 0)
      | Sw_all -> weaken_unfalsified store !r
      | Sw_needed ->
          let n = I.length !r in
          if n > !max_terms then weaken_needed store !r ~excess:(n - !max_terms)
          else (!r, [], 0)
    in
    let moves = List.rev !moves in
    let summands () =
      (match ws with [] -> [] | _ -> [ Explanation.weaken ws ])
      @ List.concat_map
          (fun (_, rows) ->
            List.map
              (fun (_, m, cid) -> Explanation.term m (Explanation.model_row cid))
              (rows ()))
          moves
    and prem =
      if not premises_wanted then fun () -> []
      else fun () ->
        List.concat_map
          (fun (name, rows) ->
            List.map (fun (v, _, cid) -> (cid, Ladder.ladder_row ~name v)) (rows ()))
          moves
    in
    Debug.check "D-0379: the shortened row's slack is the row's" (fun () ->
        let sl (t : I.t) =
          let e = I.expand t in
          Checked.sub
            (List.fold_left
               (fun a (tm : Learned.term) ->
                 if falsified_now store tm.Learned.lit then a else a + tm.Learned.coeff)
               0 (Learned.terms e))
            (Learned.degree e)
        in
        sl r = sl r0);
    if diag_on then (
      incr sh_calls;
      sh_weakened := !sh_weakened + nw;
      sh_moved := !sh_moved + !nm;
      if I.length r <= !max_terms then incr sh_fit);
    let w' =
      if !dense_setting then
        try
          Drow.of_irow r;
          Wd
        with Drow.Bail -> Wi r
      else Wi r
    in
    (w', summands, prem)
  in
  (* ----------------------------------------------------------------- the loop *)
  try
    let conflict_row, expl0, conflict_id =
      timed ph_conflict_row (fun () ->
          match
            row_of
              ~query:{ Propagator.q_at = -1; q_pivot = None; q_pb_only = true }
              c.Store.c_prop
          with
          | None -> (
              match conflict_clause () with
              | Some r ->
                  let f = frow_of r in
                  (f, base_of f, None)
              | None ->
                  pd.Counters.pd_norow_conflict <- pd.Counters.pd_norow_conflict + 1;
                  raise (Give_up (No_row (name_of c.Store.c_prop))))
          | Some f
            when !long_conflict_clause && !max_terms > 0
                 && List.length (Lazy.force f.f_row).Propagator.r_terms > !max_terms -> (
              (* D-0398, BAGUETTE_PB_LONG_CONFLICT=clause: see [long_conflict_clause]. *)
              match conflict_clause () with
              | Some r ->
                  incr long_conflicts_clause;
                  let f = frow_of r in
                  (f, base_of f, None)
              | None ->
                  if f.f_base then incr derived_conflicts;
                  (f, base_of f, Some c.Store.c_prop))
          | Some f ->
              if f.f_base then incr derived_conflicts;
              (f, base_of f, Some c.Store.c_prop))
    in
    (* A conflict row with a bits term is instantiated at the bounds in force (D-0153). *)
    let w0, expl0, prem0 =
      let list_path () =
        let r0 = Learned.of_pb_row (Lazy.force conflict_row.f_row) in
        match
          timed ph_instantiate (fun () ->
              Ladder.instantiate ~bits ~row:r0 ~pivot:None
                ~falsified:(falsified_before store ~at:(Store.trail_length store)))
        with
        | Error m -> raise (Give_up (Mixed_row m))
        | Ok i ->
            ( I.of_learned ~var_of i.Ladder.inst,
              Ladder.derive_instantiated i expl0,
              fun () ->
                premises_of conflict_row r0
                @ List.map (fun (_, id, r) -> (id, r)) i.Ladder.added )
      in
      match form_of ?id:conflict_id conflict_row with
      | K_plain w ->
          ( w,
            expl0,
            fun () ->
              premises_of conflict_row (Learned.of_pb_row (Lazy.force conflict_row.f_row))
          )
      | K_list -> list_path ()
      | K_bits _ when !lift_setting -> list_path ()
      | K_bits sp -> (
          (* D-0355: on segments, the list path for a row it does not recognise *)
          let q = Store.trail_length store in
          match
            timed ph_instantiate (fun () ->
                instantiate_split ~bits store ~q ~pivot:None sp)
          with
          | None -> list_path ()
          | Some bi ->
              Debug.check "D-0355: the conflict row's bits arm on segments" (fun () ->
                  match
                    Ladder.instantiate ~bits
                      ~row:(Learned.of_pb_row (Lazy.force conflict_row.f_row))
                      ~pivot:None
                      ~falsified:(falsified_before store ~at:q)
                  with
                  | Error _ -> false
                  | Ok i ->
                      Learned.equal i.Ladder.inst (I.expand bi.bi_row)
                      && List.map (fun (m, cid, _) -> (m, cid)) i.Ladder.added
                         = bi.bi_added);
              ( bi.bi_row,
                derive_binst bi.bi_added expl0,
                fun () ->
                  premises_of conflict_row
                    (Learned.of_pb_row (Lazy.force conflict_row.f_row))
                  @ bi.bi_rows () ))
    in
    if diag_on then
      pd.Counters.pd_conflict_terms <- pd.Counters.pd_conflict_terms + I.length w0;
    let w0 =
      if !dense_setting then
        try
          Drow.of_irow w0;
          Wd
        with Drow.Bail -> Wi w0
      else Wi w0
    in
    (* [steps_rev]: what each step adds to the derivation, newest first. *)
    let shortened = ref false in
    (* The row at the stop, stated: the derivation, the premises, the levels. *)
    let finish ?(minimised = false) w steps pivots steps_rev =
      timed ph_finish @@ fun () ->
      let row = I.expand (wirow w) in
      let steps_in_order = List.rev steps_rev in
      let derivation =
        Explanation.deferred (fun () ->
            List.fold_left
              (fun e (summands, _) ->
                match summands () with
                | [] -> e
                | ss -> Explanation.combine (Explanation.term 1 e :: ss) 1)
              expl0 steps_in_order)
      in
      let antecedents, antecedent_rows =
        if not premises_wanted then ([], [])
        else
          let seen = Int_tbl.create 16 in
          let acc = ref [] in
          List.iter
            (fun (cid, r) ->
              if not (Int_tbl.mem seen cid) then (
                Int_tbl.replace seen cid ();
                acc := (cid, r) :: !acc))
            (prem0 () @ List.concat_map (fun (_, pr) -> pr ()) steps_in_order);
          List.split (List.rev !acc)
      in
      (* The levels, from the expansion and the frozen view, as [analyse_core] reads
         them under the true slack. *)
      let fat = Lit_tbl.create 64 in
      let falsified_at l =
        match Lit_tbl.find_opt fat l with
        | Some i -> i
        | None ->
            let i = falsified_at_with ~var_named store l in
            Lit_tbl.add fat l i;
            i
      in
      let at_of_row = row_memo (lits_array row) falsified_at in
      let v =
        {
          c_row = row;
          c_conflict_level = conflict_level;
          c_steps = steps;
          c_level_of =
            (fun l ->
              let at = at_of_row l in
              if at = Store.no_support then max_int else Store.level_of_index store at);
        }
      in
      if diag_on && !shortened then (
        incr sh_rows;
        sh_terms := !sh_terms + List.length (Learned.terms row);
        let d = Learned.degree row in
        if
          List.exists
            (fun (tm : Learned.term) -> tm.Learned.coeff < d)
            (Learned.terms row)
        then incr sh_richer);
      Debug.check "D-0337: the integer scan's criterion agrees with the list criterion"
        (fun () ->
          minimised || assertive_slack.stop v
          || !ladder_stop_setting
             && ladder_asserts_reference store ~q:q_cl ~lvl:(conflict_level - 1)
                  ~level_of:v.c_level_of row);
      Learned_row
        {
          row;
          derivation;
          steps;
          pivots = List.rev pivots;
          reduction_name = reduction.Reduce.name;
          criterion_name = assertive_slack.crit_name;
          antecedents;
          antecedent_rows;
          ladder_rungs = 0;
          bits_bridges = 0;
          levels = row_levels v;
          asserting_level = asserting_level v;
          conflict_level;
        }
    in
    (* D-0380, BAGUETTE_PB_IMPLIES=minimise (off by default): THE ROW MINIMISED AS THE CLAUSE
       IS. [groups] says, of a (variable index, polarity) group, whether the clause loop's
       minimised 1UIP clause of this conflict has a literal on it ([in_c]) and whether the
       1UIP cut before the minimisation's rules had one ([in_raw]); the walk is made before
       this analysis under BAGUETTE_PB_CLAUSE=loop. At the stop, the analysis goes on: the
       latest-falsified term above level 0 on a group the clause lacks, that the cut had
       (the minimisation removed it: it is implied by the clause's literals through the
       trail's reasons) or that a step of this phase brought or that sits at the conflict
       level (the row stopped before the 1UIP cut), is resolved away by the step of the
       loop with its trail entry's reason taken AS A CLAUSE (the facts the clause walk
       and its minimisation read, [entry_clause]), until no such term is left. A term on a
       variable neither the clause nor the cut name (the row's own) is kept. D-0380
       section 2: of the rows that do not imply the clause, 0.86 imply the cut before the
       minimisation; this phase removes from them what the minimisation removed from the
       cut, so that they imply the clause. Each step is the loop's (a move along the
       ladder, a combination with a clause), so the derivation is the loop's and every
       line is the same `pol`. Given up, and the row at the stop learned as without this
       phase, when a step meets a decision or a level-0 entry, gives up, passes the term
       cap, or after [min_budget] steps. The criterion's check at the finish is skipped
       for a minimised row: it may assert lower than at the stop, and the search reads its
       jump ([Search.pb_row_jump]). *)
    let min_budget = 200 in
    let minimise_then_finish (in_c, in_raw) w steps pivots steps_rev =
      let r0 = wirow w in
      let stop_groups = Hashtbl.create 16 in
      Array.iter
        (fun (sg : I.seg) -> Hashtbl.replace stop_groups (sg.I.x, sg.I.pos) ())
        r0.I.segs;
      let eliminable g lvl =
        (not (in_c g))
        && (lvl = conflict_level || in_raw g || not (Hashtbl.mem stop_groups g))
      in
      let candidate w =
        List.fold_left
          (fun best (tm : Learned.term) ->
            let l = tm.Learned.lit in
            match l.Lit.v with
            | Lit.Ge (name, _) -> (
                let p = falsified_at_with ~var_named store l in
                if p = Store.no_support then best
                else
                  let lvl = Store.level_of_index store p in
                  let g = (var_of name, l.Lit.positive) in
                  if lvl < 1 || not (eliminable g lvl) then best
                  else
                    match best with
                    | Some b when b.i_at >= p -> best
                    | _ -> Some { i_at = p; i_name = name; i_x = fst g; i_pos = snd g })
            | Lit.Eq _ | Lit.Bit _ -> best)
          None
          (Learned.terms (I.expand (wirow w)))
      in
      let rec mloop w steps pivots steps_rev n =
        match candidate w with
        | None -> Some (w, steps, pivots, steps_rev, n)
        | Some cd -> (
            if
              n >= min_budget || stop ()
              || Reason.is_empty (Store.trail_entry store cd.i_at).Store.reason
            then None
            else
              match step ~force_clause:true w cd with
              | exception Give_up _ -> None
              | exception Checked.Overflow _ -> None
              | w', lit, summands, prem ->
                  if !max_terms > 0 && wlen w' > !max_terms then None
                  else
                    let summands = if summands_wanted then summands else no_summands in
                    mloop w' (steps + 1) (lit :: pivots)
                      ((summands, prem) :: steps_rev)
                      (n + 1))
      in
      let w0 = Wi r0 in
      (* a row that says no more than a clause gives way to the 1UIP clause under
         BAGUETTE_PB_CLAUSE=loop: nothing to minimise *)
      let d0 = r0.I.degree in
      if
        not
          (Array.exists (fun (sg : I.seg) -> sg.I.c < d0) r0.I.segs
          || List.exists (fun (tm : Learned.term) -> tm.Learned.coeff < d0) r0.I.atoms)
      then finish w0 steps pivots steps_rev
      else
        match mloop w0 steps pivots steps_rev 0 with
        | Some (w, steps', pivots, steps_rev, n) ->
            if n > 0 then (
              incr min_rows;
              min_steps := !min_steps + n)
            else incr min_none;
            nsteps := steps';
            finish ~minimised:(n > 0) w steps' pivots steps_rev
        | None ->
            incr min_aborted;
            finish w0 steps pivots steps_rev
    in
    let rec loop w steps pivots steps_rev =
      let w, steps_rev =
        if !max_terms > 0 && !short_setting.s_on && wlen w > !max_terms then (
          let w', summands, prem = shorten w in
          shortened := true;
          let summands = if summands_wanted then summands else no_summands in
          (w', (summands, prem) :: steps_rev))
        else (w, steps_rev)
      in
      (if !max_terms > 0 then
         let n = wlen w in
         if n > !max_terms then (
           if diag_on then gu_profile store ~conflict_level ~steps (wirow w);
           raise (Give_up (Too_long n))));
      let w, (best, sum, largest, glargest) =
        timed ph_criterion (fun () -> wscan w ~steps)
      in
      let stops =
        steps >= 1
        &&
        let s =
          Checked.sub sum (match w with Wd -> !Drow.degree | Wi r -> r.I.degree)
        in
        s < 0 || largest > s
        || glargest > s
           &&
           (incr ladder_stops;
            true)
      in
      if stops then
        match minimise with
        | Some groups when steps >= 1 ->
            minimise_then_finish groups w steps pivots steps_rev
        | Some _ | None -> finish w steps pivots steps_rev
      else
        match best with
        | None -> raise (Give_up No_pivot)
        | Some cd ->
            if steps >= max_steps then raise (Give_up (Diverged steps))
            else if stop () then raise (Give_up Stopped)
            else
              let w', lit, summands, prem = step w cd in
              nsteps := steps + 1;
              let summands = if summands_wanted then summands else no_summands in
              loop w' (steps + 1) (lit :: pivots) ((summands, prem) :: steps_rev)
    in
    loop w0 0 [] []
  with
  | Give_up f ->
      pd.Counters.pd_steps_wasted <- pd.Counters.pd_steps_wasted + !nsteps;
      pd.Counters.pd_terms_wasted <- pd.Counters.pd_terms_wasted + !work;
      Fallback f
  | Checked.Overflow m -> Fallback (Overflow m)

(* Does the row say more than a clause: has it a coefficient below its degree? A row
   without one is satisfied by any single literal of it. *)
let more_than_a_clause (row : Learned.t) =
  let d = Learned.degree row in
  List.exists (fun (tm : Learned.term) -> tm.Learned.coeff < d) (Learned.terms row)

(* D-0341: the clause a row that says no more than a clause IS, one literal per
   (variable, polarity) group: the weakest rung of each group (the smallest threshold of a
   positive group, the largest of a negative one), which every stronger rung of the group
   implies through the ladder, so the disjunction is the row's. A value or bit literal is
   kept as it is. lib/core/prop/clause.ml's learned clause takes one literal per group. *)
let clause_lits (row : Learned.t) : Lit.t list =
  let best = Hashtbl.create 16 and order = ref [] and others = ref [] in
  List.iter
    (fun (tm : Learned.term) ->
      let l = tm.Learned.lit in
      match l.Lit.v with
      | Lit.Ge (n, k) -> (
          let key = (n, l.Lit.positive) in
          match Hashtbl.find_opt best key with
          | None ->
              Hashtbl.replace best key k;
              order := key :: !order
          | Some k0 ->
              if (l.Lit.positive && k < k0) || ((not l.Lit.positive) && k > k0) then
                Hashtbl.replace best key k)
      | Lit.Eq _ | Lit.Bit _ ->
          if not (List.exists (Lit.equal l) !others) then others := l :: !others)
    (Learned.terms row);
  List.rev_map
    (fun ((n, pos) as key) ->
      { Lit.v = Lit.Ge (n, Hashtbl.find best key); positive = pos })
    !order
  @ List.rev !others

let clause_lbd store (row : Learned.t) : int option =
  let d = Learned.degree row in
  if
    (not clause_lbd_setting)
    || List.exists (fun (tm : Learned.term) -> tm.Learned.coeff < d) (Learned.terms row)
  then None
  else
    let top = Hashtbl.create 16 in
    List.iter
      (fun (tm : Learned.term) ->
        let l = tm.Learned.lit in
        let at = falsified_at store l in
        let lvl =
          if at = Store.no_support then max_int else Store.level_of_index store at
        in
        let key = (Lit.owner l.Lit.v, l.Lit.positive) in
        match Hashtbl.find_opt top key with
        | Some v when v >= lvl -> ()
        | _ -> Hashtbl.replace top key lvl)
      (Learned.terms row);
    let levels =
      Hashtbl.fold (fun _ v acc -> if v > 0 && v < max_int then v :: acc else acc) top []
    in
    Some (List.length (List.sort_uniq Int.compare levels))

(* The learned rows of the single PB analysis (BAGUETTE_PB_ONLY) and those of them that say
   more than a clause (a coefficient below the degree), counted always and printed at exit
   under BAGUETTE_CDCL_STATS=1 as one `pb-rows:` line on stderr, for the campaigns
   (D-0338): two increments and a scan of the row a learned row, where BAGUETTE_DIAG's
   `genuine` costs a clock read a phase. *)
let rows_learned = ref 0
let rows_richer = ref 0

let () =
  match Sys.getenv_opt "BAGUETTE_CDCL_STATS" with
  | Some ("1" | "on") ->
      at_exit (fun () ->
          Printf.eprintf
            "pb-rows: learned=%d richer=%d ladder_stops=%d uip_taken=%d lifted=%d \
             as_clause=%d%s\n\
             %!"
            !rows_learned !rows_richer !ladder_stops !uip_taken !lifted_mass
            !rows_as_clauses
            (if !long_conflict_clause then
               Printf.sprintf " long_conflict_clause=%d" !long_conflicts_clause
             else ""))
  | _ -> ()

(* ---------------------------------------------- the 1UIP clause beside the row (D-0341)

   BAGUETTE_PB_VS_CLAUSE=1 (or [dump:N]), a diagnostic that changes no decision: under
   BAGUETTE_PB_ONLY, [Search] also runs the clause path's 1UIP walk at each conflict
   ([Learn.at_conflict], which writes nothing and learns nothing) and hands its clause
   here with the learned row. [vs_clause] classifies the pair as constraints over the
   integer variables they name, each variable over its bounds at level 0 (holes are not
   read): the row implies the clause, the clause implies the row, both (equivalent), or
   neither. A row or a clause with a value or bit literal is not read ([Vs_unread]).

   Each variable's part of a row is piecewise constant in its value, with steps at the
   thresholds of its literals, so a maximum or a minimum over an interval is read at the
   interval's low end and at every threshold inside it. "The row implies the clause" is
   "no value that falsifies every literal of the clause reaches the row's degree", the
   largest sum of the row over those values summed variable by variable; "the clause
   implies the row" is, for each literal of the clause, "the smallest sum of the row with
   that literal true reaches the degree". Exact over the bounds, not over the holes. *)
type vs_clause =
  | Vs_equal
  | Vs_row_stronger
  | Vs_clause_stronger
  | Vs_incomparable
  | Vs_unread

let vs_clause_setting =
  match Sys.getenv_opt "BAGUETTE_PB_VS_CLAUSE" with
  | None | Some ("" | "0" | "off") -> -1
  | Some ("1" | "on") -> 0
  | Some v -> (
      match String.split_on_char ':' v with
      | [ "dump"; n ] -> (
          match int_of_string_opt n with
          | Some n -> n
          | None -> bad_switch "BAGUETTE_PB_VS_CLAUSE" v)
      | _ -> bad_switch "BAGUETTE_PB_VS_CLAUSE" v)

let vs_clause store ~(row : Learned.t) ~(clause : Lit.t list) : vs_clause =
  let q0 = Store.trail_mark_at store 0 in
  let tbl = Hashtbl.create 16 in
  let readable (l : Lit.t) =
    match l.Lit.v with
    | Lit.Ge (n, _) -> Store.var_named store n <> None
    | Lit.Eq (n, _) -> Lit.interval_parts n = None && Store.var_named store n <> None
    | Lit.Bit _ -> false
  in
  let terms = Learned.terms row in
  if
    not
      (List.for_all (fun (tm : Learned.term) -> readable tm.Learned.lit) terms
      && List.for_all readable clause)
  then Vs_unread
  else
    let owner (l : Lit.t) = Lit.owner l.Lit.v in
    let holds (l : Lit.t) v =
      match l.Lit.v with
      | Lit.Ge (_, k) -> v >= k = l.Lit.positive
      | Lit.Eq (_, b) -> v = b = l.Lit.positive
      | Lit.Bit _ -> false
    in
    let add n (l : Lit.t) c =
      let rs, cs = match Hashtbl.find_opt tbl n with Some p -> p | None -> ([], []) in
      Hashtbl.replace tbl n
        (match c with Some c -> ((c, l) :: rs, cs) | None -> (rs, l :: cs))
    in
    List.iter
      (fun (tm : Learned.term) ->
        add (owner tm.Learned.lit) tm.Learned.lit (Some tm.Learned.coeff))
      terms;
    List.iter (fun l -> add (owner l) l None) clause;
    (* each variable: its level-0 interval and the points its pieces start at *)
    let info =
      Hashtbl.fold
        (fun n (rs, cs) acc ->
          let x =
            match Store.var_named store n with Some v -> Var.to_int v | None -> -1
          in
          let lo, hi = bounds_at store x q0 in
          let pts = ref [ lo ] in
          let pt v = if v > lo && v <= hi then pts := v :: !pts in
          List.iter
            (fun (l : Lit.t) ->
              match l.Lit.v with
              | Lit.Ge (_, k) -> pt k
              | Lit.Eq (_, b) ->
                  pt b;
                  pt (b + 1)
              | Lit.Bit _ -> ())
            (List.map snd rs @ cs);
          (n, List.sort_uniq Int.compare !pts, rs, cs) :: acc)
        tbl []
    in
    let part rs v =
      List.fold_left (fun a (c, l) -> if holds l v then a + c else a) 0 rs
    in
    let degree = Learned.degree row in
    (* the row implies the clause *)
    let row_implies =
      let tautology = ref false in
      let mx =
        List.fold_left
          (fun acc (_, pts, rs, cs) ->
            let ok =
              List.filter (fun v -> List.for_all (fun l -> not (holds l v)) cs) pts
            in
            if ok = [] then (
              tautology := true;
              acc)
            else acc + List.fold_left (fun m v -> Int.max m (part rs v)) 0 ok)
          0 info
      in
      !tautology || mx < degree
    in
    let clause_implies =
      List.for_all
        (fun l ->
          let n = owner l in
          let mn, possible =
            List.fold_left
              (fun (acc, poss) (n', pts, rs, _) ->
                let ok = if String.equal n n' then List.filter (holds l) pts else pts in
                if ok = [] then (acc, false)
                else
                  ( acc + List.fold_left (fun m v -> Int.min m (part rs v)) max_int ok,
                    poss ))
              (0, true) info
          in
          (not possible) || mn >= degree)
        clause
    in
    match (row_implies, clause_implies) with
    | true, true -> Vs_equal
    | true, false -> Vs_row_stronger
    | false, true -> Vs_clause_stronger
    | false, false -> Vs_incomparable

(* The counts, printed at exit as one `pb-vs-clause:` line on stderr. [vc_n] pairs; the
   five classes; the jumps (the row's [pb_row_jump] against the clause's asserting level:
   lower is a longer jump); the LBDs; the rows that are clauses ([more_than_a_clause]
   false) and, among them, those the clause is strictly stronger than. *)
let vc = Array.make 16 0

let vc_names =
  [|
    "n";
    "equal";
    "row_stronger";
    "clause_stronger";
    "incomparable";
    "unread";
    "jump_row_lower";
    "jump_same";
    "jump_row_higher";
    "row_nojump";
    "row_clause";
    "row_clause_weaker";
    "lbd_row_lower";
    "lbd_same";
    "lbd_row_higher";
    "row_clause_same_lits";
  |]

let () =
  if vs_clause_setting >= 0 then
    at_exit (fun () ->
        Printf.eprintf "pb-vs-clause: %s\n%!"
          (String.concat " "
             (Array.to_list
                (Array.mapi (fun i n -> Printf.sprintf "%s=%d" n vc.(i)) vc_names))))

let vc_dumped = ref 0

(* ------------------------------------------ why a row does not imply the clause (D-0380)

   Under BAGUETTE_PB_VS_CLAUSE (D-0341's diagnostic, which changes no decision), each
   learned row that does NOT imply the conflict's 1UIP clause (the clause strictly
   stronger, or the two incomparable) is classed further, and the classes are printed at
   exit as one `pb-vs-cause:` line on stderr ([vk_names]):
   - the implication read three more ways: [raw_implies] over the 1UIP CUT before the
     minimisation's rules (the row implies the clause the walk found, and what separates
     it from the learned clause is the minimisation); [b_implies] over the bounds at the
     clause's ASSERTING level b (the row does what the clause does under every trail that
     keeps level b: the difference shows only once the search goes below b);
     [holes_implies] over the level-0 DOMAINS, holes read ([vs_clause] reads the bounds);
   - at the jump: the row's jump against b, and when they are equal whether the row
     forces the clause's asserting literal at b (its loss when that literal is false
     exceeds its slack there, lib/core/prop/pb.ml's group rule);
   - the stop against the 1UIP cut, by the trail positions of the row's terms falsified at
     the conflict level against the UIP's (the clause's literal at that level): only on
     the UIP's (variable, polarity) group ([stop_at]); one on another group falsified
     after the UIP ([stop_before]: the row stopped before the cut, it holds a literal the
     walk resolved); none on the UIP's group, all before it ([stop_past]: the analysis
     resolved past the UIP); on the UIP's group and others before it ([stop_mixed]); none
     at the conflict level ([stop_none]); a clause without one literal at that level
     ([stop_unknown]);
   - the clause's literals in the row: a literal whose group the row lacks ([missing]),
     of those one this analysis weakened away ([missing_weakened]: a reduction weakened
     that very rung, [vk_weak]); a group the row has with a rung WEAKER than the clause's
     literal ([weaker_threshold]); the row's terms on variables the clause lacks, on a
     variable the cut had before the minimisation ([minimised_away]) or not ([extra]); a
     term not falsified at the conflict ([nonfalsified]);
   - ONE cause per row, in this order ([cause_*], shares that sum to the rows): the
     minimisation ([raw_implies]); the holes ([holes_implies]); the stop (not [stop_at]);
     a missing literal; a weaker threshold; extra terms (minimised away or not); other. *)

let vk_names =
  [|
    "not_implying";
    "raw_implies";
    "b_implies";
    "holes_implies";
    "jump_lower";
    "jump_same_forces";
    "jump_same_not";
    "jump_higher";
    "jump_none";
    "stop_at";
    "stop_before";
    "stop_past";
    "stop_mixed";
    "stop_none";
    "stop_unknown";
    "missing";
    "missing_weakened";
    "weaker_threshold";
    "minimised_away";
    "extra";
    "nonfalsified";
    "cause_min";
    "cause_holes";
    "cause_stop";
    "cause_missing";
    "cause_threshold";
    "cause_extra";
    "cause_other";
    "implying";
  |]

let vk = Array.make (Array.length vk_names) 0

let vk_index name =
  let rec go i = if String.equal vk_names.(i) name then i else go (i + 1) in
  go 0

let () =
  if vs_clause_setting >= 0 then
    at_exit (fun () ->
        Printf.eprintf "pb-vs-cause: %s\n%!"
          (String.concat " "
             (Array.to_list
                (Array.mapi (fun i n -> Printf.sprintf "%s=%d" n vk.(i)) vk_names))))

(* [vs_clause]'s first test ("the row implies the clause") with each variable's bounds read
   by [bounds] (its store index) and a piece of its values [a, b] kept only when
   [reach x a b] (some value of the piece is in its domain). [None] for a pair [vs_clause]
   does not read. *)
let row_implies_over store ~(bounds : int -> int * int)
    ~(reach : int -> int -> int -> bool) (row : Learned.t) (clause : Lit.t list) :
    bool option =
  let readable (l : Lit.t) =
    match l.Lit.v with
    | Lit.Ge (n, _) -> Store.var_named store n <> None
    | Lit.Eq (n, _) -> Lit.interval_parts n = None && Store.var_named store n <> None
    | Lit.Bit _ -> false
  in
  let terms = Learned.terms row in
  if
    not
      (List.for_all (fun (tm : Learned.term) -> readable tm.Learned.lit) terms
      && List.for_all readable clause)
  then None
  else
    let holds (l : Lit.t) v =
      match l.Lit.v with
      | Lit.Ge (_, k) -> v >= k = l.Lit.positive
      | Lit.Eq (_, b) -> v = b = l.Lit.positive
      | Lit.Bit _ -> false
    in
    let tbl = Hashtbl.create 16 in
    let add n (l : Lit.t) c =
      let rs, cs = match Hashtbl.find_opt tbl n with Some p -> p | None -> ([], []) in
      Hashtbl.replace tbl n
        (match c with Some c -> ((c, l) :: rs, cs) | None -> (rs, l :: cs))
    in
    List.iter
      (fun (tm : Learned.term) ->
        add (Lit.owner tm.Learned.lit.Lit.v) tm.Learned.lit (Some tm.Learned.coeff))
      terms;
    List.iter (fun (l : Lit.t) -> add (Lit.owner l.Lit.v) l None) clause;
    let tautology = ref false in
    let mx =
      Hashtbl.fold
        (fun n (rs, cs) acc ->
          let x =
            match Store.var_named store n with Some v -> Var.to_int v | None -> -1
          in
          let lo, hi = bounds x in
          let pts = ref [ lo ] in
          let pt v = if v > lo && v <= hi then pts := v :: !pts in
          List.iter
            (fun (l : Lit.t) ->
              match l.Lit.v with
              | Lit.Ge (_, k) -> pt k
              | Lit.Eq (_, b) ->
                  pt b;
                  pt (b + 1)
              | Lit.Bit _ -> ())
            (List.map snd rs @ cs);
          let rec pieces = function
            | [] -> []
            | [ p ] -> if reach x p hi then [ p ] else []
            | p :: (q :: _ as rest) ->
                if reach x p (q - 1) then p :: pieces rest else pieces rest
          in
          let ok =
            List.filter
              (fun v -> List.for_all (fun l -> not (holds l v)) cs)
              (pieces (List.sort_uniq Int.compare !pts))
          in
          if ok = [] then (
            tautology := true;
            acc)
          else
            acc
            + List.fold_left
                (fun m v ->
                  Int.max m
                    (List.fold_left (fun a (c, l) -> if holds l v then a + c else a) 0 rs))
                0 ok)
        tbl 0
    in
    Some (!tautology || mx < Learned.degree row)

(* One row that does not imply its 1UIP clause, classed ([vk_names]). [clause] and [raw]
   are the minimised clause and the cut before the minimisation's rules, each literal with
   its level; [clause_jump] the clause's asserting level; [row_jump] the row's. *)
let record_vs_cause store ~(t : t) ~(clause : (Lit.t * int) list)
    ~(raw : (Lit.t * int) list) ~clause_jump ~(row_jump : int option) =
  let inc name =
    let i = vk_index name in
    vk.(i) <- vk.(i) + 1
  in
  inc "not_implying";
  let row = t.row in
  let terms = Learned.terms row in
  let lits = List.map fst clause in
  let q0 = Store.trail_mark_at store 0 in
  let qb = Store.trail_mark_at store clause_jump in
  let x_of n = match Store.var_named store n with Some v -> Var.to_int v | None -> -1 in
  let b0 x = bounds_at store x q0 in
  let any _ _ _ = true in
  let yes = function Some true -> true | Some false | None -> false in
  let raw_imp =
    yes (row_implies_over store ~bounds:b0 ~reach:any row (List.map fst raw))
  in
  if raw_imp then inc "raw_implies";
  if
    yes
      (row_implies_over store ~bounds:(fun x -> bounds_at store x qb) ~reach:any row lits)
  then inc "b_implies";
  let len = Store.trail_length store in
  let in0 x v =
    let var = Var.of_int x in
    Domain.mem (Store.get store var) v
    || Store.remover store ~before:len ~var v <> None
       && Store.remover store ~before:q0 ~var v = None
  in
  let reach x a b =
    let rec go v n = v <= b && (n = 0 || in0 x v || go (v + 1) (n - 1)) in
    go a 64
  in
  let holes_imp = yes (row_implies_over store ~bounds:b0 ~reach row lits) in
  if holes_imp then inc "holes_implies";
  let d = t.conflict_level in
  let uip = List.filter (fun (_, lv) -> lv = d) clause in
  let group (l : Lit.t) = (Lit.owner l.Lit.v, l.Lit.positive) in
  (* falsified at the end of level b *)
  let false_b (l : Lit.t) =
    match l.Lit.v with
    | Lit.Ge (m, k) ->
        let x = x_of m in
        x >= 0
        &&
        let lb, hb = bounds_at store x qb in
        if l.Lit.positive then k > hb else k <= lb
    | Lit.Eq _ | Lit.Bit _ -> false
  in
  (match row_jump with
  | None -> inc "jump_none"
  | Some j when j < clause_jump -> inc "jump_lower"
  | Some j when j > clause_jump -> inc "jump_higher"
  | Some _ ->
      let forces =
        match uip with
        | [ (u, _) ] -> (
            match u.Lit.v with
            | Lit.Ge (_, k) ->
                let slack =
                  List.fold_left
                    (fun a (tm : Learned.term) ->
                      if false_b tm.Learned.lit then a else a + tm.Learned.coeff)
                    0 terms
                  - Learned.degree row
                in
                let gu = group u in
                let loss =
                  List.fold_left
                    (fun a (tm : Learned.term) ->
                      let l = tm.Learned.lit in
                      match l.Lit.v with
                      | Lit.Ge (_, k') when group l = gu && not (false_b l) ->
                          if
                            (u.Lit.positive && k' >= k)
                            || ((not u.Lit.positive) && k' <= k)
                          then a + tm.Learned.coeff
                          else a
                      | Lit.Ge _ | Lit.Eq _ | Lit.Bit _ -> a)
                    0 terms
                in
                slack >= 0 && loss > slack
            | Lit.Eq _ | Lit.Bit _ -> false)
        | _ -> false
      in
      inc (if forces then "jump_same_forces" else "jump_same_not"));
  let stop =
    match uip with
    | [ (u, _) ] ->
        let pu = falsified_at store u in
        let gu = group u in
        let at_d =
          List.filter_map
            (fun (tm : Learned.term) ->
              let l = tm.Learned.lit in
              let p = falsified_at store l in
              if p <> Store.no_support && Store.level_of_index store p = d then
                Some (group l, p)
              else None)
            terms
        in
        if at_d = [] then "stop_none"
        else
          let on_u = List.exists (fun (g, _) -> g = gu) at_d in
          if List.exists (fun (g, p) -> g <> gu && p > pu) at_d then "stop_before"
          else if not on_u then "stop_past"
          else if List.exists (fun (g, _) -> g <> gu) at_d then "stop_mixed"
          else "stop_at"
    | _ -> "stop_unknown"
  in
  inc stop;
  let groups = Hashtbl.create 16 and vars = Hashtbl.create 16 in
  List.iter
    (fun (tm : Learned.term) ->
      let l = tm.Learned.lit in
      Hashtbl.replace vars (Lit.owner l.Lit.v) ();
      match l.Lit.v with
      | Lit.Ge (_, k) ->
          let g = group l in
          Hashtbl.replace groups g
            (k :: Option.value (Hashtbl.find_opt groups g) ~default:[])
      | Lit.Eq _ | Lit.Bit _ -> ())
    terms;
  let missing = ref false and missing_w = ref false and weaker = ref false in
  List.iter
    (fun (l : Lit.t) ->
      match l.Lit.v with
      | Lit.Ge (m, k) -> (
          match Hashtbl.find_opt groups (group l) with
          | None ->
              missing := true;
              let x = x_of m in
              if
                List.exists
                  (fun (a, b) -> a < k && k <= b)
                  (Option.value
                     (Hashtbl.find_opt vk_weak (x, l.Lit.positive))
                     ~default:[])
              then missing_w := true
          | Some ks ->
              if List.exists (fun k' -> if l.Lit.positive then k' < k else k' > k) ks then
                weaker := true)
      | Lit.Eq _ | Lit.Bit _ ->
          if not (Hashtbl.mem vars (Lit.owner l.Lit.v)) then missing := true)
    lits;
  if !missing then inc "missing";
  if !missing_w then inc "missing_weakened";
  if !weaker then inc "weaker_threshold";
  let cvars = Hashtbl.create 16 and rvars = Hashtbl.create 16 in
  List.iter (fun (l : Lit.t) -> Hashtbl.replace cvars (Lit.owner l.Lit.v) ()) lits;
  List.iter (fun ((l : Lit.t), _) -> Hashtbl.replace rvars (Lit.owner l.Lit.v) ()) raw;
  let min_away = ref false and extra = ref false and nonfals = ref false in
  List.iter
    (fun (tm : Learned.term) ->
      let l = tm.Learned.lit in
      let o = Lit.owner l.Lit.v in
      if falsified_at store l = Store.no_support then nonfals := true;
      if not (Hashtbl.mem cvars o) then
        if Hashtbl.mem rvars o then min_away := true else extra := true)
    terms;
  if !min_away then inc "minimised_away";
  if !extra then inc "extra";
  if !nonfals then inc "nonfalsified";
  inc
    (if raw_imp then "cause_min"
     else if holes_imp then "cause_holes"
     else if not (String.equal stop "stop_at") then "cause_stop"
     else if !missing then "cause_missing"
     else if !weaker then "cause_threshold"
     else if !min_away || !extra then "cause_extra"
     else "cause_other")

(* One conflict's pair, recorded (and printed while BAGUETTE_PB_VS_CLAUSE=dump:N has not
   printed N pairs that are not equivalent). [clause] is the 1UIP clause with each
   literal's level; [clause_jump] its asserting level; [row_jump] the row's
   ([None]: no level below the conflict's). *)
let record_vs_clause ?raw store ~(t : t) ~(clause : (Lit.t * int) list) ~clause_jump
    ~(row_jump : int option) =
  let inc i = vc.(i) <- vc.(i) + 1 in
  inc 0;
  let k = vs_clause store ~row:t.row ~clause:(List.map fst clause) in
  (* D-0380: [raw] (the cut before the minimisation's rules) asks for the causes *)
  (match (k, raw) with
  | (Vs_clause_stronger | Vs_incomparable), Some raw ->
      record_vs_cause store ~t ~clause ~raw ~clause_jump ~row_jump
  | (Vs_equal | Vs_row_stronger), Some _ ->
      vk.(vk_index "implying") <- vk.(vk_index "implying") + 1
  | (Vs_clause_stronger | Vs_incomparable | Vs_equal | Vs_row_stronger | Vs_unread), _ ->
      ());
  inc
    (match k with
    | Vs_equal -> 1
    | Vs_row_stronger -> 2
    | Vs_clause_stronger -> 3
    | Vs_incomparable -> 4
    | Vs_unread -> 5);
  (match row_jump with
  | None -> inc 9
  | Some l -> inc (if l < clause_jump then 6 else if l = clause_jump then 7 else 8));
  let is_clause = not (more_than_a_clause t.row) in
  if is_clause then (
    inc 10;
    (match k with Vs_clause_stronger | Vs_incomparable -> inc 11 | _ -> ());
    let sort ls = List.sort_uniq compare ls in
    if
      sort (List.map (fun (tm : Learned.term) -> tm.Learned.lit) (Learned.terms t.row))
      = sort (List.map fst clause)
    then inc 15);
  let lbd_c =
    List.length
      (List.sort_uniq Int.compare (List.filter (fun l -> l > 0) (List.map snd clause)))
  in
  let lbd_r =
    match clause_lbd store t.row with Some b -> b | None -> List.length t.levels
  in
  inc (if lbd_r < lbd_c then 12 else if lbd_r = lbd_c then 13 else 14);
  if vs_clause_setting > 0 && !vc_dumped < vs_clause_setting && k <> Vs_equal then (
    incr vc_dumped;
    let lvl l =
      let at = falsified_at store l in
      if at = Store.no_support then -1 else Store.level_of_index store at
    in
    Printf.eprintf
      "pb-vs-clause pair %d: %s, conflict level %d, row steps %d, row jump %s, clause \
       jump %d\n\
      \  clause:" vc.(0)
      (match k with
      | Vs_equal -> "equal"
      | Vs_row_stronger -> "row stronger"
      | Vs_clause_stronger -> "clause stronger"
      | Vs_incomparable -> "incomparable"
      | Vs_unread -> "unread")
      t.conflict_level t.steps
      (match row_jump with Some l -> string_of_int l | None -> "none")
      clause_jump;
    List.iter (fun (l, v) -> Printf.eprintf " %s@%d" (Lit.to_string l) v) clause;
    Printf.eprintf "\n  row (>= %d):" (Learned.degree t.row);
    List.iter
      (fun (tm : Learned.term) ->
        Printf.eprintf " %d %s@%d" tm.Learned.coeff
          (Lit.to_string tm.Learned.lit)
          (lvl tm.Learned.lit))
      (Learned.terms t.row);
    Printf.eprintf "\n  pivots:";
    List.iter (fun l -> Printf.eprintf " %s" (Lit.to_string l)) t.pivots;
    Printf.eprintf "\n%!")

(* [analyse_core] with the diagnosis's counts around it. *)
let analyse ?stop ?bits ?proof ?row_static ?entry_clause ?conflict_clause ?pb_only
    ?minimise store c ~row_of ~name_of ~ladder_id ~break_ladder ~reduction ~criterion :
    result =
  let t0 = if diag_on then Sys.time () else 0. in
  if vk_weak_on then Hashtbl.reset vk_weak;
  let run_body () =
    (* D-0337: the integer loop, under BAGUETTE_PB_ONLY unless BAGUETTE_PB_TERMS=lits, for
       the criterion and the reductions it is written for, above level 0. *)
    if
      !terms_setting && pb_only = Some true && criterion == assertive_slack
      && (reduction == Reduce.round_to_one || reduction == Reduce.division)
      && Store.level store >= 1
    then
      analyse_int ?stop ?bits ?proof ?row_static ?entry_clause ?conflict_clause ?minimise
        store c ~row_of ~name_of ~ladder_id ~break_ladder ~reduction
    else
      analyse_core ?stop ?bits ?entry_clause ?conflict_clause ?pb_only store c ~row_of
        ~name_of ~ladder_id ~break_ladder ~reduction ~criterion
  in
  (* D-0394: the mover cache keeps nothing past the analysis, however it ends. *)
  let run () = Fun.protect ~finally:Vread.release run_body in
  let r =
    match !gate_setting with
    | Always -> run ()
    | Backoff { per_instance; after; cap; down; any_row; all_conflicts } ->
        (* A LEAKY COUNT of the analyses that gave nothing, [f]: one more at each, [down]
           fewer at each that gave a row (all of it when [down] is 0), never above the
           value at which the skip reaches [cap]. While [f >= after], an analysis is
           followed by [2 ^ (f - after)] conflicts that are not analysed, [cap] at most.
           With [down >= 1] the count drifts up exactly when fewer than one analysis in
           [1 + down] gives a row, so [down] is a threshold on that share, and [cap] is the
           floor: one conflict in [cap + 1] is analysed whatever happened before. Counters
           only, no clock.

           WHAT IS COUNTED. A conflict whose instance has no row falls back at once and
           for nothing: it is neither skipped nor counted (unless [all_conflicts]), so the
           share is taken over the analyses that read a row. And a row that says no more
           than a clause counts as nothing given (unless [any_row]): the clause path has
           learned this conflict's clause already. *)
        let mem = memory_of store in
        let id = c.Store.c_prop in
        let no_row () = Hashtbl.find_opt mem.row_len id = Some (-1) in
        if (not all_conflicts) && no_row () then run ()
        else
          let key = if per_instance then id else -1 in
          let get tbl = Option.value (Hashtbl.find_opt tbl key) ~default:0 in
          let skip = get mem.skip in
          if skip > 0 then (
            Hashtbl.replace mem.skip key (skip - 1);
            Fallback Gated)
          else
            let r = run () in
            (* An instance seen for the first time may turn out to have no row. *)
            if all_conflicts || not (no_row ()) then (
              let rec bits b = if 1 lsl b >= cap then b else bits (b + 1) in
              let f = get mem.fails in
              let f =
                match r with
                | Fallback Stopped -> f
                | Fallback _ -> min (after + bits 0) (f + 1)
                | Learned_row t when (not any_row) && not (more_than_a_clause t.row) ->
                    min (after + bits 0) (f + 1)
                | Learned_row _ -> if down = 0 then 0 else max 0 (f - down)
              in
              Hashtbl.replace mem.fails key f;
              Hashtbl.replace mem.skip key
                (if f >= after then min cap (1 lsl (f - after)) else 0));
            r
  in
  let open Counters in
  pd.pd_calls <- pd.pd_calls + 1;
  let dt = if diag_on then Sys.time () -. t0 else 0. in
  (match r with
  | Fallback f ->
      let i = fallback_index f in
      pd.pd_fb.(i) <- pd.pd_fb.(i) + 1;
      pd.pd_cpu_fallback <- pd.pd_cpu_fallback +. dt
  | Learned_row t ->
      if pb_only = Some true then (
        incr rows_learned;
        if more_than_a_clause t.row then incr rows_richer);
      pd.pd_learned <- pd.pd_learned + 1;
      pd.pd_steps <- pd.pd_steps + t.steps;
      pd.pd_lifts <- (pd.pd_lifts + if t.ladder_rungs > 0 then 1 else 0);
      pd.pd_cpu_learned <- pd.pd_cpu_learned +. dt;
      if diag_on then (
        let n = List.length (Learned.terms t.row) in
        pd.pd_row_terms <- pd.pd_row_terms + n;
        if n > pd.pd_row_max then pd.pd_row_max <- n;
        if n > 50 then incr long_over_50;
        if n > 100 then incr long_over_100;
        if more_than_a_clause t.row then pd.pd_genuine <- pd.pd_genuine + 1));
  r

(* ------------------------------------------------------- the proof side *)

(* What [analyse] is told about the bits encoding (D-0153), read off the context the
   proof is written through. [Ladder.no_bits] when no variable is on bits,
   which is every run at [--bits-above none], so the closure below is never built there.
   [bridge] is [Encoding.ensure_atom]: it MINTS the atom's `red` pair at level 0 the first
   time the atom is named (lib/core/ladder.ml, "It MINTS, unlike [lift]"). *)
let bits_of_ctx (ctx : Justify.ctx) : Ladder.bits =
  let enc = ctx.Justify.encoding and w = ctx.Justify.writer in
  if Encoding.n_bits_vars enc = 0 then Ladder.no_bits
  else
    {
      Ladder.bits_var =
        (fun x ->
          if not (Encoding.is_declared enc x) then None
          else
            match Encoding.bits_n enc x with
            | None -> None
            | Some n ->
                let lo, hi = Encoding.domain enc x in
                Some (lo, hi, n));
      bridge = (fun x v -> Encoding.ensure_atom enc w x v);
      bound_rows = (fun x -> Encoding.bound_lines enc w x);
    }

(* Put the learned PB row on the page and hand back its id.

   AT LEVEL 0 and STATING WHAT IT DERIVES, and both halves matter:

     - level 0, for exactly the reason lib/core/learned.ml's [introduce] gives: a
       constraint derived at the conflict level is deleted by the backjump that follows,
       and the checker then rejects the next line that cites it -- "Trying to access
       constraint with ID 3 that has already been deleted". [Justify.with_level] moves the
       level for real, in the proof, rather than only in our own table.
     - stating, through [Justify.emit_stating], because a bare [pol] derives whatever the
       cutting-planes expression evaluates to and says nothing about what we THINK it
       derived. With the claim on the page the checker's `ia` compares the two, so a
       disagreement between [Learned.combine]'s arithmetic and the checker's surfaces
       here, as a rejected line, instead of propagating silently into whatever cites this
       row. That is this row's own arithmetic being checked by the proof rather than by a
       test, and it is available only because the learned object is a [pol] -- the clause
       path's [rup] has nothing to state.

   I-X2: the id handed back is an id the caller must delete (lib/core/retention.ml does).
   Nothing else will, because no backjump's deletions reach level 0. *)
let introduce ?(flat = false) ctx (t : t) : Writer.cid =
  timed ph_introduce (fun () ->
      Justify.with_level ctx 0 (fun () ->
          if flat then
            Justify.emit_stating_flat ctx ~claim:(Learned.to_opb t.row) t.derivation
          else Justify.emit_stating ctx ~claim:(Learned.to_opb t.row) t.derivation))

(* D-0344: the single PB analysis's rows are stated as ONE `pol` each
   ([Justify.emit_stating_flat], whose header has the measurement), which is what
   [Search.pb_analyse_and_record] asks under BAGUETTE_PB_ONLY; BAGUETTE_PB_PROOF=steps
   writes them a line per step, as before, for the measurement. The rows learned beside
   the clause (the default search) keep [emit_stating]. *)
let flat_setting =
  match Sys.getenv_opt "BAGUETTE_PB_PROOF" with
  | None | Some ("" | "flat") -> true
  | Some "steps" -> false
  | Some v -> bad_switch "BAGUETTE_PB_PROOF" v

let to_string (t : t) =
  Printf.sprintf "[%s/%s] %s | %d step(s), pivots %s | cites %s" t.criterion_name
    t.reduction_name (Learned.to_string t.row) t.steps
    (String.concat " " (List.map Lit.to_string t.pivots))
    (String.concat "," (List.map string_of_int t.antecedents))

(* ---------------------------------------------------------------------------
   What is left on the PB row: one strength not taken, two questions answered
   ---------------------------------------------------------------------------

   This note was written for whoever took M2-L7 (saturation as a second reduction, since
   closed unbuilt) or the next PB task. Item 1 is still open; items 2 and 3 are answered
   and say how.

   1. PARTIAL WEAKENING, per Koops et al. section 3 (see the header). A third [Reduce.t],
      not a change here: weaken a non-falsified literal's coefficient DOWN to the largest
      multiple of the divisor instead of removing the literal, so it survives the division
      at [floor (a / d)] instead of vanishing. It is free by the same slack argument
      lib/core/reduce.ml gives -- dropping [a mod d] from a non-falsified term removes it
      from both the slack sum and the degree -- and it dominates [round_to_one] as
      [round_to_one] dominates [division].
   2. A RUNTIME INSTANCE for the learned row. **DONE, M2-L13, and not the way this said.**
      It read "[Learned.instance] already builds one when [to_linear_row] accepts". That
      was the plan D-0054 rejected: [to_linear_row] is an algebraic identity over the
      DECLARED box, a proof-side test standing in for a solving-side one, and gating
      propagation on it means propagating only the rows the proof pipeline happens to
      emit in a convertible shape. [Learned.instance] is gone; [Learned.pb_instance]
      builds a lib/core/prop/pb.ml slack propagator over the order literals the row
      already names, which always exists, and [Search.register_learned_pb] registers it
      with the retention citation M2-L4's policy needs.
   3. BACKJUMPING ON THE PB ROW. **ANSWERED, M2-L15, and the answer is that the decision
      closure is RIGHT and not merely safe.** This note used to hand the question on,
      because M2-L13 made a PB row propagate and "that would change the calculation" had
      stopped being hypothetical. It did change the calculation -- just not on this side
      of it. See lib/core/search.ml's [pb_level_verdict], which has the argument in full;
      the decision record is D-0056 (the backjump rests on the decision closure, and a PB
      row cannot supply one).

      The quantity this module can offer is [levels] and [asserting_level] above, and
      neither is in the currency the backjump is stated in. lib/core/search.ml's backjump
      in the default DFS loop is not "undo to level B and resume": it is a FILTER on the
      branch nogood, and the
      nogood is a clause over DECISION literals that the checker RUP-verifies. Dropping a
      level from it is claiming the conflict does not rest on that decision, which is a
      claim about the decision closure and about nothing else. A PB row's [levels] answers
      a different question -- at which levels its literals became falsified -- and
      [asserting_level] answers a third, which is the one Le Berre et al. warn carries no
      backjump guarantee at all.

      What M2-L13 DID change is the closure, and it changed it in the right direction
      without anyone writing code: a learned PB instance's pruning is a trail entry with
      reason facts, so [Analysis.analyse ~scope:Everywhere] resolves straight through it
      and the closure it returns already accounts for the row's antecedents. The
      calculation was redone by the walk, not by this module.

      MEASURED, not argued (M2-L15 test (a)), over the 44 models on 2026-09-21: 103
      conflicts reach both analyses, the two level sets AGREE on 26 and differ on 77, and
      on **76 of those 77 the PB set is a STRICT SUBSET of the closure's** -- it names
      fewer decisions, so filtering the branch nogood by it drops literals the conflict
      genuinely rests on and licenses a jump that is not justified. Three of the 76 are
      the empty contradiction, whose [levels] is [[]]: filtering by it leaves the EMPTY
      CLAUSE. Exactly one conflict goes the other way (width_sat_depth: the closure names
      one level, {26}, and the row names all 26 -- harmless as a backjump, and the
      clearest single picture of the currency mismatch there is).

      And the CDCL instinct has a number too: on 76 of the 103, [asserting_level] is below
      EVERY level the closure names, i.e. the row would resume beneath every decision the
      conflict rests on. That is Le Berre et al.'s warning as a measurement.

      [Search.backjump_on_pb] is the break that takes the narrower set. On the php scene
      it gets a SMALLER TREE (20 nodes against 35) and still answers UNSAT -- a wrong
      backjump looks like an improvement from everywhere except the proof -- and veripb
      3.0.2 rejects its nogood. test/unit/test_pb.ml runs it and asserts the whole
      sentence of the rejection. *)
