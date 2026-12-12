(* global_cardinality(x, cover, counts): for each i, [counts.(i)] is the number of
   variables of [x] taking the value [cover.(i)].  The cover is a list of CONSTANTS; the
   counts are VIEWS -- a variable, or a constant (M7-T18, which stopped refusing constant
   counts) -- and a fixed cardinality is the degenerate case of the arithmetic, not a
   different shape.  See "Constant counts" below.

   WHICH CALLS ARRIVE HERE.  mznlib/fzn_global_cardinality.mzn hands a plain
   `global_cardinality` to this propagator only when every count is fixed.  A call with
   a variable count goes to std's per-value `count` decomposition instead, plus std's
   implied row `length(x) >= sum(counts)` (M18-coverage-T14, D-0247): this module does
   not propagate BETWEEN counts (a count's upper bound from the others' lower bounds),
   and that row does.  The closed forms (mznlib/fzn_global_cardinality_closed.mzn, which
   adds `sum(counts) = |x|` as a linear row) and `global_cardinality_low_up` (its counts
   declared on [max(0, lbound), min(|x|, ubound)]) still arrive here with variable
   counts, so everything below about variable counts is live.  The front end is
   [post_global_cardinality] in lib/flatzinc/compile.ml.

   TWO PRECONDITIONS THE FRONT END ESTABLISHES.  No variable occurs twice in the scope
   (lib/flatzinc/builder.ml's [split_gcc_repeats], D-0146) and NO VALUE OCCURS TWICE IN
   THE COVER ([merge_gcc_cover_repeats], D-0260).  The second matters because this module
   keys rule A's capacity table ([cover_at] in [pass]) and the memo of HIGH rows
   ([high_row_shared]) on the cover VALUE: with two counts for one value the memo handed
   the second count the first count's derivation, the reason named the second count's
   bound, and veripb rejected the `rup` that followed.  compile.ml refuses both shapes.

   gcc is all_different's generalisation -- all_different is gcc with every count in
   {0, 1} -- so this module is shaped on lib/core/prop/alldiff.ml and its rule A below
   IS alldiff's Hall rule with the capacities set to one.  Read alldiff.ml's header
   first; this one states what is DIFFERENT, and the differences are large enough to be
   worth the reading.

   ---------------------------------------------------------------------------
   Consistency level, and why the declaration is [Checking]
   ---------------------------------------------------------------------------

   The filtering is bounds-level REASONING -- it reads lo/hi and writes lo/hi -- with ONE
   exception since M7-T24 (gcc's two single-value rules): rule (a) writes an interior
   hole for a saturated value, and
   rule (b) reads [Domain.mem] to refuse a candidate whose window holds the value around
   a hole (see "The two single-value rules" below).  The tag is [Propagator.Checking],
   which is the level the M2-T10 oracle (BAGUETTE_CONSISTENCY=1, per-node consistency
   checking against a brute-force oracle) holds a propagator to.  That is not
   modesty for its own sake:

     - bounds consistency for gcc is Quimper/Katriel's algorithm, not the capacity-Hall
       rules here, and with VARIABLE counts it additionally has to reach a fixpoint
       between the count bounds and the interval capacities.  Nothing below proves that
       it does;
     - alldiff could declare [Bounds] at stage 1 because Hall intervals ARE bounds
       consistency for all_different (Puget).  There is no such theorem for what is
       written here;
     - a declaration the oracle falsifies is worse than a modest one: the oracle raises
       [Weaker_than_declared] at a search node, which is a crash, not a warning.

   So the tag says what is PROVED, this header says what is IMPLEMENTED, and bounds
   consistency by Quimper's algorithm -- then domain consistency by Regin's flow -- is a
   later row, exactly as stage 2 was for all_different.  What [Checking] does oblige,
   and what rule C delivers, is that a TOTAL assignment violating the cardinalities is
   refused: with every x fixed, [must_v] = [may_v] = the true tally and rule C pushes
   both of the count's bounds onto it, so a count fixed anywhere else empties.

   ---------------------------------------------------------------------------
   The model rows, and the one thing that shapes this whole module
   ---------------------------------------------------------------------------

   The tally `how many x take the value v` looks like a sum over the DIRECT encoding,
   which is what all_different's Hall derivation counts over.  It is not available here,
   and the reason is structural rather than incidental: **the direct encoding does not
   exist when the .opb is written.**  It is introduced lazily, with `red`, by
   [Encoding.start_proof] (PROOF-FORMAT section 3), so a model row over `x_eq_v` is a
   row over variables the model file has never heard of.  all_different does not hit
   this because its model rows are pairwise disequalities over ORDER literals; a gcc
   counting row has nowhere to hide.

   The way out is an identity, and it costs nothing:

     [x = v]  =  x_ge_v - x_ge_(v+1)

   -- the order encoding's own indicator.  So the counting row is linear in the
   literals the .opb already has, and lib/flatzinc/compile.ml posts, per cover value v
   with count variable c,

     sum_{i in D_v} (x_i_ge_v - x_i_ge_(v+1))  =  c - const_v

   as an [Encoding.add_equality], where D_v is the x whose DECLARED domain holds v and
   const_v counts the x that are fixed to v outright (a constant operand, or a variable
   declared on one value -- they have no order literal at that end either, so they are
   folded into the row's right-hand side).  [ge_cid] is the `>=` half ("the tally is at
   least the count") and [le_cid] the `<=` half.

   Three consequences, and each of them is a simplification:

     1. **This propagator requests no direct encoding at all.**  No `x_eq_v` variables,
        no channelling clauses, no at-least-one line -- none of the width-proportional
        machinery D-0028 charges for (a justification's size grows with the declared
        domain width).  all_different pays for all of it.
     2. **"x takes a value in [a, b]" telescopes.**  Summing the indicator over an
        interval leaves `x_ge_a - x_ge_(b+1)`, so the at-least-one line a Hall argument
        needs is not derived from the channelling: it IS the variable's two bound facts,
        cited with [Explanation.defining] (D-0064's per-bound root test: a bound that
        has not moved since the root is cited by its defining constraint id) or, where
        a decision moved the bound, as [Explanation.clause] with the facts carried into
        the pruning's [Reason] (alldiff's [Gone_hole] shape; I-P5, every change carries
        its facts, now part of I-P4).
     3. **The pruning needs no channelling telescope either.**  What the counting leaves
        is already a statement about order literals, so turning it into a bound is one
        more bound fact rather than alldiff's per-value forward-clause sum.

   ---------------------------------------------------------------------------
   Rule A -- interval capacity.  The generalisation of the Hall interval, and the
   reason this row exists
   ---------------------------------------------------------------------------

   For an interval [a, b] every value of which is in the cover, write

     cap  = sum_{v in [a,b]} (hi(c_v) - const_v)      the values' capacity for the
                                                      MOVABLE variables
     H    = { i : [lo_i, hi_i] is inside [a, b] }     the variables confined to it

     |H| > cap   ->  Conflict;
     |H| = cap   ->  for every OTHER y,  lo(y) in [a,b] => lo(y) := b + 1
                                         hi(y) in [a,b] => hi(y) := a - 1.

   With every capacity 1 this IS all_different's Hall rule.  With capacities above 1 it
   is strictly stronger than anything the per-value decomposition can see, and the
   reason is worth stating exactly, because it is this row's whole thesis: the
   decomposition's rows are ONE PER VALUE (`sum_i (x_i = v) = c_v`), and this argument
   is a sum ACROSS values.  No single row of the decomposition mentions two cover values
   at once, so no amount of propagation over them separately reaches it.

   THE DERIVATION, as cutting planes.  Write I_i for the indicator `x_i lands in
   [a, b]`, which by the telescope above is `x_i_ge_a' - x_i_ge_(b'+1)` over that
   variable's own clipped interval [a', b'] = [a, b] intersected with its declared
   range.  The lines are

     ALO_i    I_i >= 1                        one per i in H       [alo_line]
              (its two bound facts: lo_i >= a' and hi_i <= b', each a unit line)
     HIGH_v   - sum_{i in D_v} (x_i_ge_v - x_i_ge_(v+1))  >=  const_v - hi(c_v)
              one per v in [a, b]              [high_row]
              (the model row [le_cid] with the count's own ladder cleared -- see there)

   Add them all.  Summing HIGH_v over v in [a, b] telescopes each variable's terms into
   exactly -I_i, so every i in H cancels against its own ALO_i and the degree is
   |H| - cap.  What survives is

     - sum_{i in D \ H} I_i  >=  |H| - cap

   With |H| = cap the degree is 0 and every variable but the target y is dropped by
   adding `I_i >= 0`, which is FREE -- it is the ladder itself, the rung chain from a'
   to b'+1 ([drop_line]).  The row is then

     x_y_ge_(b'+1) - x_y_ge_a'  >=  0

   -- "y is past b, or y is below a" -- and one bound fact of y's own turns it into the
   push: cite `y >= a'` and what is left is `y >= b + 1`; cite `y <= b'` and what is
   left is `y <= a - 1`.

   THE EMPTYING PUSH NEEDS ONE MORE LINE, and this is alldiff's [overshoot_cancel] under
   another name.  The conflict arm pushes a CONFINED variable past its own upper bound,
   so the residue `y_ge_(b+1)` has to become a contradiction rather than a valid bound.
   It does so for nothing when b is at or above y's DECLARED top -- the literal is the
   constant false and is simply not there -- and that is the case every model reaches
   first, which is exactly how alldiff shipped the same defect latent (the note of
   M4-T2, alldiff's domain-consistent stage).
   When y's declared top is HIGHER than b and only its CURRENT top is inside, the
   literal is real, the row derives the perfectly valid `y >= b + 1`, and 3.0.2 answers
   "the constraint with ID n is not contradicting".  Measured here on the first model
   whose confined variables were narrowed by a linear row rather than declared narrow.
   What closes it is y's own upper bound: `y <= b'` cancels the residue exactly.  The
   test is `b + 1 > hi(y)`, which is not a heuristic -- in the |H| = cap arm the pushed
   variable is NOT confined, so its upper bound is strictly above b and the residue IS
   the pruning and must stay.

   With |H| > cap the degree is |H| - cap >= 1 and the row is contradicting.  It is
   REPORTED the way all_different reports its pigeonhole.  AT THE ROOT, by pushing one
   surplus confined variable out of the interval it is confined to, so [Store.apply]'s
   [Failed] arm pairs the derivation with [Reason.none] and no `rup` conflict line claims
   a counting argument as reverse unit propagation (I-X10: every trace line is RUP
   against the .opb plus the lines before it; D-0040: a counting global needs its
   derivation written explicitly).  UNDER A DECISION, since M18-coverage-T11 (D-0234),
   the same push is the conflict itself, with its facts
   and its derivation written ahead of `rup ~facts >= 1`, so 1UIP learns from it -- and so
   is every other push of this module that would empty its target (rule C's shortfall
   and surplus included).  See "a conflict carries its facts" above [pass].

   ---------------------------------------------------------------------------
   Rule C -- the count variables' own bounds
   ---------------------------------------------------------------------------

     may_v  = const_v + |{ i movable : v in [lo_i, hi_i] }|     possible takers
     must_v = const_v + |{ i movable : lo_i = hi_i = v }|       certain takers
     hi(c_v) := may_v      and      lo(c_v) := must_v

   This is the rule that makes the propagator a CHECKER, and it is also how a shortfall
   becomes a refutation: when fewer variables can take v than the count demands, the
   upper push empties c_v's domain and the conflict is the emptying, as in rule A.

   THE UPPER DERIVATION starts from [ge_cid] and clears the x terms in the two ways
   their status allows -- `- e_i >= 0` for an x that CANNOT take v ([zero_e], free, from
   the bound that excludes v) and `- e_i >= -1` for one that can ([cost_e], two literal
   axioms, one unit of degree each, and there are may_v - const_v of them).  What is
   left is `- sum_k c_ge_k >= cdlo - may_v`, the count's ladder bounded by a number, and
   [ladder_at_most] turns it into the single literal ~c_ge_(may_v+1): add, for each j in
   (cdlo, may_v], the rung chain c_ge_j -> c_ge_(may_v+1), weaken the ladder above away
   for free, and ONE DIVISION by may_v - cdlo + 1 rounds the degree up to 1.  That
   division is the only place in this module where [Combine]'s divisor does real work,
   and it is what a [Cut] could not have expressed.

   THE LOWER DERIVATION is its mirror over [le_cid]: every x FIXED to v hands the row
   `e_i >= 1` ([unit_e], its two bound facts again) to gain a unit of degree from, every
   other term clears for free ([free_e], one ladder rung), and [ladder_at_least] does
   the same division the other way up.

   THE TWO ARE NOT ALIKE ON THE PAGE (M7-T21, D-0084: a derivation one propagator
   embeds in another was behind 26 corpus rejections). The upper push's trace line is
   RUP against [ge_cid] alone; the lower push's is NOT, because those free ladder rungs
   are second constraints unit propagation cannot sum. So the lower push is made under
   [Store.deriving_ahead] and its derivation is written ahead of its line, as rule A's
   is -- see the comment at [apply] in [pass].

   ---------------------------------------------------------------------------
   What is NOT here, and why
   ---------------------------------------------------------------------------

   1. **No flow.**  Domain-consistent gcc is Regin's flow argument and is a separate
      row, as stage 2 was for all_different.

   2. **No interval LOWER-capacity rule.**  Its per-value case -- when the number of
      possible takers of v equals the count's lower bound, every one of them must take v
      -- IS here since M7-T24, as rule (b).  This sentence used to say it was the
      decomposition's job, but a call routed to gcc has no decomposition row left to do
      it.  M7-T24 added it, with rule (a), after D-0097 measured the one-value `count`
      route to gcc losing to std's decomposition and withdrew that route (mznlib has no
      such route today).  Its interval case still is not, and needs
      one line this module does not build: `one variable takes at most one value of
      [a, b]`.  Over the order encoding that line is free as well (the indicators over
      [a, b] telescope to x_ge_a - x_ge_(b+1) <= 1, which is two literal axioms), so the
      next stage starts from a sentence rather than from zero.  It is not built because
      nothing in this row needs it.

   3. **NO NEW [Explanation] CONSTRUCTOR.**  Everything above is
      [Combine]/[Weaken]/[Model_row]/[Defining] and, for a bound a decision moved,
      [Clause].  D-0044's bet, that the existing constructors suffice and no new
      [Explanation] constructor is needed, is not spent here.

   ---------------------------------------------------------------------------
   Constant counts (M7-T18, D-0082)
   ---------------------------------------------------------------------------

   M7-T16 refused `fzn_global_cardinality(xs, cover, [2, 1])` and asked the model to
   declare `var 2..2: n` instead.  That is the COMMON case of the constraint -- every
   closed form and `global_cardinality_low_up` with equal bounds flattens to it -- and
   the wave-30 corpus run lost nine instances to the refusal (D-0079, that run's record).

   A constant count k is [View.const k] (D-0058: a view is a rendering onto its base's
   literals, with no PB variable of its own), and the argument that it changes
   NOTHING in either artefact is one observation applied twice: everything here reads a
   count only through [cdlo], [cdhi], its current bounds and its ladder
   `c_ge_(cdlo+1) .. c_ge_cdhi`, and a constant is the one-value variable `var k..k: c`
   with those four things identical -- [cdlo = cdhi = k], current bounds k, and an EMPTY
   ladder.

     - THE .opb ROW.  compile.ml's row is `sum (x indicators) - sum (c's ladder) =
       cdlo - ones - const_v`.  For a one-value variable the ladder sum is empty and the
       row reads `sum (x indicators) = k - ones - const_v`: k is a literal constant on the
       DEGREE side, which is the second of the two forms the task named, and it is not a
       new row shape -- it is byte-for-byte the row the one-value variable already got,
       which every M7-T16 model lane was built on.  No PB variable is declared for the
       constant, so the .opb has none of its own (a view has no PB variables, D-0058).
     - THE DERIVATIONS.  Every place a count enters a derivation is a [range (cdlo+1) ..]
       over its ladder ([high_row], [ladder_at_most], [ladder_at_least]), empty here, or a
       bound fact guarded by `k_hi < cdhi` / `k_lo > cdlo`, false here.  So [high_row] is
       [le_cid] cited alone -- `- tally >= const_v - k`, exact -- and rule A's capacity
       `hi(c) - const_v` is `k - const_v`.  Rule C's two tests `may < hi(c)` and
       `must > lo(c)` can then only fire as a SHORTFALL or a SURPLUS, and both
       derivations take the "0 >= cdlo - may" / "must > cdhi" arm, which needs no ladder
       either.  The pruning attempt goes through [View.set_hi]/[View.set_lo], whose
       [Const] arm reports [View.fail]: [Store.unattributed_conflict], the same value
       [Store.apply]'s [Failed] arm returns for the one-value variable, derivation
       included.
     - THE REASONS.  A one-value variable's facts are all at its declared bounds, so
       [Reason.lits] already drops every one of them; for a constant [count_named] names
       none at all, because there is no name to put in a reason's scope.  The trace
       lines are therefore the same lines.

   So a constant count and `var k..k` give the same .opb rows and the same proof lines.
   MEASURED (D-0082): `gcc_const_counts_sat`/`_unsat` and their one-value-variable twins
   write byte-identical .opb and .pbp files apart from comment lines -- the twin's
   one-value variables have no order literal, so not even a name differs -- and
   test/unit/test_compile.ml pins the .opb half as a check.

   ---------------------------------------------------------------------------
   Snapshotting and I-X6
   ---------------------------------------------------------------------------

   As in alldiff: every number a derivation reads is frozen into a [snap]/[csnap] at the
   moment of the pruning and the thunk reads nothing from the store afterwards, which is
   I-X6 (a deferred explanation closes over a snapshot and never reads live state).  The
   [Encoding] ids it reads live are written once, by [Encoding.start_proof], before the
   first decision, and never move.

   Since D-0275 (M21-memory-T3) a push KEEPS neither its facts nor the pass's snapshot
   list: both are read back, when asked, from the trail cut the pass took with its
   snapshot ([snap_at], a [Reason.Rebuilt] reason), which answers every bound and root
   flag the snapshot held for as long as the push's entry is on the trail.

   ---------------------------------------------------------------------------
   Cost of a pass (M16-file-review-T2, D-0190, the file-by-file review of the
   propagators)
   ---------------------------------------------------------------------------

   Rule C and rules (a) and (b) are O(sum over the v cover values of the variables that
   declare each): per value, those variables, listed once at [make] ([declaring], since a
   declared range never moves), then COUNTS; the lists and the facts a push names are
   built from the same snapshot by the same filters, only for a push. Rule A walks the run
   of cover values that starts at each lower end once, sums the capacities of its
   prefixes, and per (lower, upper) pair COUNTS the confined variables, O(P n) for P
   pairs; the lists are built only for an interval with a capacity >= 0 and at least that
   many confined variables, the intervals that can push. Most of a pass's values and
   intervals push nothing, and the counting is what they cost. Two quadratic steps are
   left, both per PUSH and so bounded by the prunings they pay for: a push's facts test
   each variable against every value of [a, b] ([in_scope_of], O(n (b - a))), and a
   saturated interval's arm looks each candidate up by name in the confined set (O(n
   cap)). *)

module Lit = Baguette_proof.Lit
module Encoding = Baguette_proof.Encoding

(* --------------------------------------------------------------------- the instance *)

(* A MOVABLE x of the scope: one whose declared domain holds more than one value, so it
   has order literals for the derivation to talk about.  Anything fixed is folded into
   [cconst] by lib/flatzinc/compile.ml and never reaches this array. *)
type term = { x : Var.t; name : string; decl_lo : int; decl_hi : int }

type cover = {
  cv : int;
  (* The count, as a VIEW (D-0058): [View.of_var c] for a count variable, [View.const k]
     for a constant count (M7-T18).  A constant is the one-value variable's arithmetic
     with no store slot behind it -- [cdlo = cdhi = k], an empty ladder, and a narrowing
     that excludes [k] reported as [View.fail]'s conflict, which is the value
     [Store.apply]'s [Failed] arm returns for the one-value variable.  See "Constant
     counts" in the header. *)
  cx : View.t;
  (* The count's FlatZinc name, for its order literals.  For a constant it is never
     rendered: every ladder range below is [cdlo+1 .. cdhi], empty when the two agree,
     and [count_facts] names no fact for a constant. *)
  cname : string;
  cdlo : int;
  cdhi : int;
  (* How many x of the scope are FIXED to [cv] -- a constant operand, or a variable
     declared on one value.  They have no order literal at [cv] either way, so the
     model row leaves them out and subtracts them from its right-hand side instead.
     Every count below adds them back, so the two agree by construction. *)
  cconst : int;
  ge_cid : int; (* the tally of D_v is at least c_v - const_v *)
  le_cid : int; (* ... and at most *)
}

type t = {
  terms : term array;
  cov : cover array;
  enc : Encoding.t;
  (* The HIGH_v row of a cover value, one [Explanation.t] VALUE per (value, upper bound of
     its count, whether that bound is a root one) -- the three things [high_row] reads.
     Every rule-A and rule-(a) derivation that sums the same row hands [Justify] the same
     value, so its memo (M6-T10, keyed on physical identity) writes the row once per
     level instead of once per push (M7-T24, D-0099, which found the proof volume was in
     the reasons, not the derivations).  [deferred],
     because the rungs it cites exist only once the proof has started. *)
  hrows : (int * int * bool, Explanation.t) Hashtbl.t;
  (* Per cover value (by its index in [cov]), the indices of the terms whose DECLARED
     range holds it, ascending. [declares] reads only the declared bounds, which never
     move, so this list is computed once at [make]; every pass used to filter it out of
     the scope once per value and per rule (M16-file-review-T2, D-0190). *)
  declaring : int array array;
  (* D-0332: what each rule A push and capacity conflict read, for [pb_row]. *)
  log : log;
}

(* D-0332, THE LOG OF THE CAPACITY PUSHES for [pb_row], as all_different's: [at.(i)] is the
   interval and the target of the rule A push (or rule (a)'s, the interval of one value)
   that wrote trail entry [i], checked against the entry before it is used; [failed] the
   interval of the capacity conflict this instance reported last (rule A's, or rule C's
   surplus or shortfall on one value), with the trail's length then, cleared at every
   call. *)
and pushed = { p_a : int; p_b : int; p_var : Var.t; p_name : string; p_lower : bool }

(* [failed]: the trail's length, the interval, and whether the conflict was rule C's
   SHORTFALL (fewer takers of [a] = [b] than its count), whose row is the `>=` half. *)
and log = {
  mutable at : pushed option array;
  mutable failed : (int * int * int * bool) option;
}

let name = "global_cardinality"
let consistency = Propagator.Checking

let vars t =
  Array.to_list (Array.map (fun tm -> tm.x) t.terms)
  @ List.concat_map (fun c -> View.vars c.cx) (Array.to_list t.cov)

let make store enc ~cover vars_x =
  let terms =
    Array.of_list
      (List.map
         (fun x ->
           let d = Store.get store x in
           { x; name = Store.name store x; decl_lo = Domain.lo d; decl_hi = Domain.hi d })
         vars_x)
  in
  let cov =
    Array.of_list
      (List.map
         (fun (cv, cx, cconst, ge_cid, le_cid) ->
           {
             cv;
             cx;
             cname =
               (match View.base_var cx with Some b -> Store.name store b | None -> "");
             cdlo = View.lo store cx;
             cdhi = View.hi store cx;
             cconst;
             ge_cid;
             le_cid;
           })
         cover)
  in
  let declaring =
    Array.map
      (fun c ->
        let ids = ref [] in
        for i = Array.length terms - 1 downto 0 do
          if terms.(i).decl_lo <= c.cv && c.cv <= terms.(i).decl_hi then ids := i :: !ids
        done;
        Array.of_list !ids)
      cov
  in
  {
    terms;
    cov;
    enc;
    hrows = Hashtbl.create 16;
    declaring;
    log = { at = [||]; failed = None };
  }

(* ------------------------------------------------------------------------ snapshots *)

type snap = {
  s_var : Var.t;
  s_name : string;
  s_dlo : int;
  s_dhi : int;
  s_lo : int;
  s_hi : int;
  (* Whether each current bound was established AT THE ROOT -- the trail entry
     supporting it belongs to level 0, or it has never moved.  A root-established bound
     is a consequence of the model and its unit line is citable however deep the search
     has gone; one a decision set is not, and the derivation then cites the implication
     instead and carries the facts in the [Reason] (D-0064, and alldiff's [Gone_hole]). *)
  s_lo_root : bool;
  s_hi_root : bool;
}

type csnap = { k_cov : cover; k_lo : int; k_hi : int; k_lo_root : bool; k_hi_root : bool }

(* Whether a bound is established at the root: its support entry is at level 0, or it
   has none. [Store.at_root] is one comparison, where [Store.level_of_index sup = 0] was
   a binary search over the open levels (D-0214, from M20-pernode-T2's per-node work).
   The answer is the same by I-T2 (the level marks are monotone, so an entry is at level
   0 iff it precedes the first mark), and it is the move alldiff.ml made in D-0161
   (request 1 of the --no-proof audit). Asked twice per variable per snapshot, as in
   cumulative.ml, where the search was 12 % of that module's samples on rcpsp (the
   per-node profile of D-0207). *)
let established_at_root store v ~lower =
  let sup = if lower then Store.lo_support store v else Store.hi_support store v in
  sup = Store.no_support || Store.at_root store sup

let range a b = List.init (Int.max 0 (b - a + 1)) (fun i -> a + i)

module Int_tbl = Hashtbl.Make (Int)

let snap_of store tm =
  let d = Store.get store tm.x in
  {
    s_var = tm.x;
    s_name = tm.name;
    s_dlo = tm.decl_lo;
    s_dhi = tm.decl_hi;
    s_lo = Domain.lo d;
    s_hi = Domain.hi d;
    s_lo_root = established_at_root store tm.x ~lower:true;
    s_hi_root = established_at_root store tm.x ~lower:false;
  }

(* A constant count never moves: both bounds are its declared ones, established "at the
   root" in [established_at_root]'s sense (no support entry), with nothing behind them. *)
let csnap_of store c =
  match View.base_var c.cx with
  | None ->
      { k_cov = c; k_lo = c.cdlo; k_hi = c.cdhi; k_lo_root = true; k_hi_root = true }
  | Some x ->
      let d = Store.get store x in
      {
        k_cov = c;
        k_lo = Domain.lo d;
        k_hi = Domain.hi d;
        k_lo_root = established_at_root store x ~lower:true;
        k_hi_root = established_at_root store x ~lower:false;
      }

(* THE SNAPSHOT READ BACK FROM THE TRAIL (D-0275, M21-memory-T3). [snap_at h tm] is the
   [snap_of store tm] a pass took, for [h] the trail cut ([Store.history]) taken at the
   same moment: the bound at the cut is the bound of the support entry below it
   ([Store.lo_at]), and "established at the root" is that support's position against the
   first level mark ([Store.at_root_at]), which is what [established_at_root] asked of
   the live store then. While a push's entry is on the trail every position below the cut
   holds what it held (I-T1), so the two agree value for value; BAGUETTE_DEBUG compares
   them at every push ([rebuilt_because]).

   What it buys. A push's reason names every variable of its scope (D-0234: the variables
   it weakens, by a fact with no literal) and its derivation reads the pass's snapshot, so
   an entry used to keep a list of 3 300 facts and the pass's snapshot list: 160 KB to
   800 KB per entry, 2.2 to 2.5 GB of the trail on the warehouse instances (D-0275 section
   2). Both are now rebuilt from the cut when they are asked for -- the reason by the trace
   and by conflict analysis, the derivation when the trace writes it -- and the entry keeps
   the cut and the indices of its scope. *)
let snap_at h tm =
  let root sup = sup = Store.no_support || Store.at_root_at h sup in
  {
    s_var = tm.x;
    s_name = tm.name;
    s_dlo = tm.decl_lo;
    s_dhi = tm.decl_hi;
    s_lo = Store.lo_at h tm.x;
    s_hi = Store.hi_at h tm.x;
    s_lo_root = root (Store.lo_support_at h tm.x);
    s_hi_root = root (Store.hi_support_at h tm.x);
  }

(* The bounds alone, for a reason: no fact reads a root flag, so [bounds_at] leaves them
   false and spares the two lookups [snap_at] makes for them. *)
let bounds_at h tm =
  {
    s_var = tm.x;
    s_name = tm.name;
    s_dlo = tm.decl_lo;
    s_dhi = tm.decl_hi;
    s_lo = Store.lo_at h tm.x;
    s_hi = Store.hi_at h tm.x;
    s_lo_root = false;
    s_hi_root = false;
  }

let bounds_of_ids h t ids =
  Array.fold_right (fun i acc -> bounds_at h t.terms.(i) :: acc) ids []

(* The snapshots of the terms [ids] names, in that order. *)
let snaps_of_ids h t ids =
  Array.fold_right (fun i acc -> snap_at h t.terms.(i) :: acc) ids []

(* ---------------------------------------------------------------------- explanations *)

let cid_of what = function
  | Some id -> id
  | None ->
      invalid_arg
        (Printf.sprintf
           "Gcc: %s has no constraint id. Every line this module names is a ladder rung \
            or one of the two counting rows lib/flatzinc/compile.ml posted; a [None] \
            here means the propagator and the .opb have drifted apart."
           what)

let cite id = Explanation.term 1 (Explanation.model_row id)

(* The ladder chain `x_ge_j - x_ge_m >= 0` for j < m, as a plain sum of the consistency
   rows: [Encoding.consistency_id x u] is `x_ge_u - x_ge_(u+1) >= 0`, so summing
   u = j .. m-1 telescopes.  Every key it asks for is strictly inside the declared
   range, which is exactly where the rung exists. *)
let rung_summands t x ~from_ ~to_ =
  Explanation.cite_rows
    (fun u -> cid_of "ladder rung" (Encoding.consistency_id t.enc x u))
    from_ (to_ - 1)

let rung_line t x ~from_ ~to_ = Explanation.combine (rung_summands t x ~from_ ~to_) 1

(* A SUM OF CHAINS, as one weighted list of rungs (M7-T24, D-0099).  Several derivations
   below add one chain per rung of a ladder -- `x_ge_k - x_ge_m >= 0` for every k of a
   range -- and they used to do it as one nested [rung_line] per k, which is one more
   [pol] line per k and O(width^2) ids in all.  The sum is linear, so it is the same
   constraint when every rung u is cited ONCE with the number of chains that contain it,
   [weight u]: O(width) ids, no intermediate line.  A weight below 1 cites nothing. *)
let rung_weighted t x ~from_ ~to_ ~weight =
  List.filter_map
    (fun u ->
      let w = weight u in
      if w < 1 then None
      else
        Some
          (Explanation.term w
             (Explanation.model_row
                (cid_of "ladder rung" (Encoding.consistency_id t.enc x u)))))
    (range from_ (to_ - 1))

(* A bound fact the derivation LEANS ON, cancelled where it can be and left in the row
   where it cannot.

   This is the single most important thing to understand about every derivation below,
   and it is alldiff.ml's rule restated for the order encoding.  A statement like "x
   lands in [a, b]" is worth two units of degree and NOTHING in the proof gives them
   away: a decision is not an assumption in this format, so a bound a decision moved has
   no unit line and none is derivable (measured -- veripb 3.0.2 refuses the minted
   `rup ~n_ge_1 >= 1` with "not implied by reverse unit propagation").

   So the derivation does not ask for one.  It sums LADDER CHAINS, which are globally
   valid and free, and the bound literal is simply left in the row: what comes out is

     <the pruning>  \/  ~<the bounds it read>

   -- the [Ne] shape, sound at any level -- and the pruning's [Reason] carries those
   same bounds, which is what makes the trace line true (I-P5) and RUP.  [bound_cancels]
   then removes a literal where, and only where, the bound was established AT THE ROOT,
   because a root bound is a consequence of the model and its unit line is citable
   however deep the search has gone (D-0064, per bound, not per solver level).  That
   matters for one case and it is the important one: a ROOT conflict must derive 0 >= 1,
   and a row with literals left in it is not contradicting. *)
let bound_cancels ~lo_of ~hi_of snaps =
  List.concat_map
    (fun s ->
      let below = lo_of s and above = hi_of s in
      (if below > 0 && s.s_lo > s.s_dlo && s.s_lo_root then
         [ Explanation.defining below (Lit.ge s.s_name s.s_lo) ]
       else [])
      @
      if above > 0 && s.s_hi < s.s_dhi && s.s_hi_root then
        [ Explanation.defining above (Lit.le s.s_name s.s_hi) ]
      else [])
    snaps

(* HIGH_v: the model row [le_cid] with the count's ladder cleared, leaving

     - sum_{i in D_v} (x_i_ge_v - x_i_ge_(v+1))  >=  const_v - hi(c_v).

   [le_cid] is that sum with `+ sum_{k = cdlo+1}^{cdhi} c_ge_k >= const_v - cdlo`.  Each
   c_ge_k at or below hi(c) is cleared by the literal axiom ~c_ge_k -- cancelling a
   POSITIVE term, so it costs the unit of degree that walks the right-hand side down
   from const_v - cdlo to const_v - hi(c), and it needs no fact at all.  Each above it is
   cleared by the chain from hi(c)+1, which leaves one copy of c_ge_(hi(c)+1) per rung
   cleared -- the count's own upper bound, cancelled by [bound_cancels]' rule where it
   was established at the root and carried in the [Reason] where it was not. *)
let high_row t k =
  let c = k.k_cov in
  let above = c.cdhi - k.k_hi in
  (* A constant count (cdlo = cdhi: an empty ladder) clears nothing and the row IS
     [le_cid]: cite it rather than restate it as a one-id [pol] line (M7-T24, measured
     on the first saturation scene). *)
  if c.cdlo = c.cdhi then Explanation.model_row c.le_cid
  else
    Explanation.combine
      (cite c.le_cid
       :: List.map
            (fun kk -> Explanation.weaken [ (1, Lit.negate (Lit.ge c.cname kk)) ])
            (range (c.cdlo + 1) k.k_hi)
      @ List.concat_map
          (fun kk -> rung_summands t c.cname ~from_:(k.k_hi + 1) ~to_:kk)
          (range (k.k_hi + 1) c.cdhi)
      @
      if above > 0 && k.k_hi < c.cdhi && k.k_hi_root then
        [ Explanation.defining above (Lit.le c.cname k.k_hi) ]
      else [])
      1

let high_row_shared t k =
  let key = (k.k_cov.cv, k.k_hi, k.k_hi_root) in
  match Hashtbl.find_opt t.hrows key with
  | Some e -> e
  | None ->
      let e = Explanation.deferred (fun () -> high_row t k) in
      Hashtbl.replace t.hrows key e;
      e

(* ------------------------------------------------------------------- rule A: capacity *)

let declares s v = s.s_dlo <= v && v <= s.s_dhi
let clip_lo s ~a = Int.max a s.s_dlo
let clip_hi s ~b = Int.min b s.s_dhi

(* The confined variable's share of the counting: `I_i >= 1`, as far as the ladder can
   take it.  The chains a' -> lo(i) and hi(i)+1 -> b'+1 are globally valid and free, and
   what they leave in the row is exactly ~x_ge_lo(i) and x_ge_(hi(i)+1) -- the variable's
   own two bounds, which is what confines it to [a, b] in the first place.  A clipped end
   that IS the declared end contributes a constant instead, which the model row folded
   into its right-hand side already, so there is nothing to cite and nothing left over. *)
let alo_summands t s ~a ~b =
  let a' = clip_lo s ~a and b' = clip_hi s ~b in
  (if a' > s.s_dlo then rung_summands t s.s_name ~from_:a' ~to_:s.s_lo else [])
  @
  if b' < s.s_dhi then rung_summands t s.s_name ~from_:(s.s_hi + 1) ~to_:(b' + 1) else []

let alo_leftovers s ~a ~b =
  ((if clip_lo s ~a > s.s_dlo then 1 else 0), if clip_hi s ~b < s.s_dhi then 1 else 0)

(* `I_i >= 0` for a variable the pruning does not care about: free, because it is the
   ladder.  The two degenerate ends are literal axioms rather than a chain, for the same
   reason [alo_summands] has two guards. *)
let drop_summands t (tm : term) ~a ~b =
  let a' = Int.max a tm.decl_lo and b' = Int.min b tm.decl_hi in
  if a' > tm.decl_lo && b' < tm.decl_hi then
    rung_summands t tm.name ~from_:a' ~to_:(b' + 1)
  else if a' <= tm.decl_lo && b' < tm.decl_hi then
    [ Explanation.weaken [ (1, Lit.le tm.name b') ] ]
  else if a' > tm.decl_lo && b' >= tm.decl_hi then
    [ Explanation.weaken [ (1, Lit.ge tm.name a') ] ]
  else []

(* The counting argument: one at-least-one per confined variable, one HIGH row per
   value, and a free ladder line for every other variable's indicator.  [extra] is the
   variable being pruned, whose terms are what the row is left holding.

   The free lines read only what a variable DECLARES (its name and declared range), so
   they walk [t.terms] in term order, the order of the pass's snapshot list they walked
   until D-0275: a derivation forced later needs no snapshot of the variables it frees. *)
let cap_summands t ~a ~b ~halls ~caps ~extra =
  let named (tm : term) =
    List.exists (fun h -> String.equal h.s_name tm.name) halls
    || match extra with Some y -> String.equal y.s_name tm.name | None -> false
  in
  let in_scope (tm : term) =
    List.exists (fun v -> tm.decl_lo <= v && v <= tm.decl_hi) (range a b)
  in
  List.concat_map (fun s -> alo_summands t s ~a ~b) halls
  @ List.map (fun k -> Explanation.term 1 (high_row_shared t k)) caps
  @ List.concat_map
      (fun tm -> if named tm || not (in_scope tm) then [] else drop_summands t tm ~a ~b)
      (Array.to_list t.terms)

(* D-0010's CURRENCY (a bound fact is a chain of order literals, not one literal), and
   gcc is the first global that had to pay it.

   What the counting leaves is a single order literal -- `y_ge_(b+1) >= 1` for a lower
   push.  That is a true and sufficient statement of the new bound, and it is NOT what
   another propagator can combine with.  lib/core/prop/order_reason.ml's header says why
   in one sentence: an order literal is 0/1, so `a * y_ge_b` tops out at `a` and not at
   `a * b`; a bound is worth its whole prefix of the ladder, `sum_{k = dlo+1}^{b} y_ge_k`,
   which is the substitution lib/proof/encoding.ml performs on the model side.  A
   [Linear] row summed against the single literal is short by exactly the rungs beneath
   it, and 3.0.2 answers "the constraint with ID n is not contradicting".

   MEASURED, and it is the defect this module shipped first: a gcc capacity push of `u` to
   5 consumed by `int_lin_le([1],[u],4)` at the ROOT. all_different does not show it for a
   reason that is luck rather than design -- its derivations still reach
   [Explanation.clause] often enough that lib/core/search.ml's [rests_on_a_clause] routes
   those root conflicts the D-0022 way (a root conflict is its own contradiction only if
   its derivation is numeric), where the empty clause is cited and the arithmetic is never
   evaluated. gcc's derivation is [Defining] all the way down, so the numeric route is the
   one it takes, and the numeric route is where the currency matters.

   The lift is the same shape both ways: take W copies of the single-literal derivation
   and add, for every rung beneath (above) the pushed bound, the chain that relates it to
   that bound.  The lower rungs' coefficients come out at 1, the pushed literal's excess
   cancels, and the right-hand side is W -- which is the ladder statement
   [Order_reason.weaken_declared] would have built.

   Only for a push that MOVES a bound.  An emptying push already derives 0 >= 1 and a
   contradiction is in no currency at all. *)
let ladder_lift t ~y ~lower ~bound base =
  if lower then
    let w = bound - y.s_dlo in
    if w < 2 then base
    else
      (* The chains k -> bound for k = dlo+1 .. bound-1: rung u lies in u - dlo of
         them. *)
      Explanation.combine
        (Explanation.term w base
        :: rung_weighted t y.s_name ~from_:(y.s_dlo + 1) ~to_:bound ~weight:(fun u ->
               u - y.s_dlo))
        1
  else
    let w = y.s_dhi - bound in
    if w < 2 then base
    else
      (* The chains bound+1 -> k for k = bound+2 .. dhi: rung u lies in dhi - u of
         them. *)
      Explanation.combine
        (Explanation.term w base
        :: rung_weighted t y.s_name ~from_:(bound + 1) ~to_:y.s_dhi ~weight:(fun u ->
               y.s_dhi - u))
        1

(* The push.  After the counting the row is `y_ge_(b'+1) - y_ge_a' >= 0` -- "y is past b,
   or y is below a" -- and turning it into a bound is the same ladder move once more:
   the chain a' -> lo(y) replaces ~y_ge_a' by ~y_ge_lo(y), which [bound_cancels] then
   removes where the bound is a root one, and what is left is `y >= b + 1`.  The upper
   push is its mirror.

   THE EMPTYING PUSH NEEDS ONE MORE CHAIN, and this is alldiff's [overshoot_cancel] under
   another name.  The conflict arm pushes a CONFINED variable past its own upper bound,
   so the residue y_ge_(b+1) has to become a contradiction rather than a valid bound.  It
   does so for nothing when b is at or above y's DECLARED top -- the literal is the
   constant false and is simply not there -- and that is the case every model reaches
   first, which is how alldiff shipped the same defect latent (M4-T2's note).  When y's
   declared top is higher than b and only its CURRENT top is inside, the literal is real,
   the row derives the perfectly valid `y >= b + 1`, and 3.0.2 answers "the constraint
   with ID n is not contradicting".  Measured here on the first model whose confined
   variables were narrowed by a linear row rather than declared narrow.  The test is
   `b + 1 > hi(y)`, which is not a heuristic: in the |H| = cap arm the pushed variable is
   NOT confined, so its upper bound is strictly above b and the residue IS the pruning
   and must stay. *)
let prune_expl t ~a ~b ~halls ~caps ~y ~lower ~bound =
  let moves = if lower then bound <= y.s_hi else bound >= y.s_lo in
  Explanation.deferred (fun () ->
      let finish e = if moves then ladder_lift t ~y ~lower ~bound e else e in
      let a' = clip_lo y ~a and b' = clip_hi y ~b in
      let low_side = a' > y.s_dlo and high_side = b' < y.s_dhi in
      let want_low = lower || a - 1 < y.s_lo in
      let want_high = (not lower) || b + 1 > y.s_hi in
      let y_low =
        if low_side && want_low then rung_summands t y.s_name ~from_:a' ~to_:y.s_lo
        else []
      in
      let y_high =
        if high_side && want_high then
          rung_summands t y.s_name ~from_:(y.s_hi + 1) ~to_:(b' + 1)
        else []
      in
      finish
      @@ Explanation.combine
           (cap_summands t ~a ~b ~halls ~caps ~extra:(Some y)
           @ bound_cancels
               ~lo_of:(fun s -> fst (alo_leftovers s ~a ~b))
               ~hi_of:(fun s -> snd (alo_leftovers s ~a ~b))
               halls
           @ y_low @ y_high
           @ bound_cancels
               ~lo_of:(fun _ -> if low_side && want_low then 1 else 0)
               ~hi_of:(fun _ -> if high_side && want_high then 1 else 0)
               [ y ])
           1)

(* ---------------------------- the capacity row for PB conflict analysis (D-0332)

   all_different's Hall row (lib/core/prop/alldiff.ml, "the Hall row for PB conflict
   analysis") for rule A, and cheaper here, because gcc's counting rows are over the order
   encoding already. For an interval [a, b] of cover values, the sum of the `<=` halves of
   their counting rows ([le_cid]) telescopes each variable's indicators into one, and with
   L_x = ~x_ge_a, U_x = x_ge_(b+1) (each absent at a declared end, as in the model row) it
   reads

     sum_{x in P} (L_x + U_x)  +  sum_{v in [a, b]} sum_{k = cdlo_v+1}^{cdhi_v} c_v_ge_k
         >=  |P| + sum_v (const_v - cdlo_v)

   over P, the variables whose declared domain meets [a, b]: "the variables in [a, b] are
   at most the counts' total", the capacity row rule A sums. A count variable's ladder is
   in it as the model has it: under the bounds just before a push its rungs above hi(c) are
   false and the others count hi(c) - cdlo in the slack, which is the capacity rule A read.
   So, with the STRADDLERS cleared by their ladder chains ([drop_summands], rule A's own
   "I_i >= 0" line), the row propagates the push with slack exactly 0, and at a capacity
   conflict it is below 0. The pivot is walked along y's ladder as all_different's is.
   Its derivation is the [le_cid] rows, the chains and the walk's rungs, every one an .opb
   row, so the premises are real rows. Same switch values, BAGUETTE_GCC_ROW, and the same
   default, [off] (D-0332 section 6). *)

type row_setting = Scope | Tight | Hall_set | Row_off | Row_auto

let row_setting =
  ref
    (match Sys.getenv_opt "BAGUETTE_GCC_ROW" with
    | Some "scope" -> Scope
    | Some "tight" -> Tight
    | Some "hall" -> Hall_set
    | Some "off" -> Row_off
    | Some "auto" -> Row_auto
    | None -> Row_off
    | Some v ->
        Printf.eprintf "baguette: BAGUETTE_GCC_ROW=%S is not a setting.\n%!" v;
        exit 2)

(* As all_different's: [rows_asked] (D-0359) is every question, whatever the setting. *)
let rows_asked = ref 0
let rows_pushes = ref 0
let rows_conflicts = ref 0
let rows_declined = ref 0

let () =
  match Sys.getenv_opt "BAGUETTE_DIAG" with
  | Some ("1" | "on") ->
      at_exit (fun () ->
          if !rows_asked + !rows_pushes + !rows_conflicts + !rows_declined > 0 then
            Printf.eprintf
              "diag: gcc-rows asked=%d pushes=%d conflicts=%d declined=%d\n%!" !rows_asked
              !rows_pushes !rows_conflicts !rows_declined)
  | _ -> ()

let log_push t pos record =
  let n = Array.length t.log.at in
  if pos >= n then (
    let grown = Array.make (Int.max 64 (2 * (pos + 1))) None in
    Array.blit t.log.at 0 grown 0 n;
    t.log.at <- grown);
  t.log.at.(pos) <- Some record

(* all_different's [held]: the analysis's own predicate for a bound before [at]. *)
let held store ~at v ~lower k =
  let d = Store.get store v in
  (if lower then Domain.lo d >= k else Domain.hi d <= k)
  &&
  let p = Store.var_support store v ~is_lower:lower ~value:k in
  p = Store.no_support || p < at

let valid_push (e : Store.entry) p =
  Var.equal e.Store.var p.p_var
  &&
  if p.p_lower then
    let lo = Domain.lo e.Store.old in
    p.p_a <= lo && lo <= p.p_b && Domain.lo e.Store.now > p.p_b
  else
    let hi = Domain.hi e.Store.old in
    p.p_a <= hi && hi <= p.p_b && Domain.hi e.Store.now < p.p_a

(* The `<=` half of value [c]'s counting row, in `>=` form, as compile.ml posts it. *)
let le_row t j : Propagator.pb_row =
  let c = t.cov.(j) in
  let v = c.cv in
  let ones = ref 0 in
  let terms =
    Array.fold_right
      (fun i acc ->
        let tm = t.terms.(i) in
        if tm.decl_lo = v then incr ones;
        (if v > tm.decl_lo then [ (-1, Lit.ge tm.name v) ] else [])
        @ (if v + 1 <= tm.decl_hi then [ (1, Lit.ge tm.name (v + 1)) ] else [])
        @ acc)
      t.declaring.(j) []
  in
  {
    Propagator.r_terms =
      terms @ List.map (fun k -> (1, Lit.ge c.cname k)) (range (c.cdlo + 1) c.cdhi);
    r_degree = !ones + c.cconst - c.cdlo;
    r_cid = c.le_cid;
    r_base = None;
  }

(* The `>=` half, likewise. *)
let ge_row t j : Propagator.pb_row =
  let c = t.cov.(j) in
  let le = le_row t j in
  {
    Propagator.r_terms = List.map (fun (k, l) -> (-k, l)) le.Propagator.r_terms;
    r_degree = -le.Propagator.r_degree;
    r_cid = c.ge_cid;
    r_base = None;
  }

let rung_row t name u : Propagator.pb_row =
  {
    Propagator.r_terms = [ (1, Lit.ge name u); (1, Lit.negate (Lit.ge name (u + 1))) ];
    r_degree = 1;
    r_cid = cid_of "ladder rung" (Encoding.consistency_id t.enc name u);
    r_base = None;
  }

let pb_row t store (q : Propagator.row_query) : Propagator.pb_row option =
  incr rows_asked;
  let setting =
    match !row_setting with
    | Row_auto -> if q.Propagator.q_pb_only then Scope else Row_off
    | s -> s
  in
  let record =
    if setting = Row_off then None
    else if q.Propagator.q_at < 0 then
      match t.log.failed with
      | Some (len, a, b, false) when len = Store.trail_length store ->
          Some (a, b, None, len)
      | _ -> None
    else if q.Propagator.q_at >= Array.length t.log.at then None
    else
      match t.log.at.(q.Propagator.q_at) with
      | Some p when valid_push (Store.trail_entry store q.Propagator.q_at) p ->
          Some (p.p_a, p.p_b, Some p, q.Propagator.q_at)
      | _ -> None
  in
  let decline () =
    incr rows_declined;
    None
  in
  let cover_of v =
    let r = ref None in
    Array.iteri (fun j c -> if c.cv = v then r := Some j) t.cov;
    !r
  in
  match record with
  | None -> (
      match t.log.failed with
      | Some (len, v, _, true)
        when setting <> Row_off && q.Propagator.q_at < 0 && len = Store.trail_length store
        -> (
          (* Rule C's shortfall: the `>=` half of [v]'s counting row as the .opb has it is
             conflicting under the bounds at the conflict (its slack is the number of
             possible takers minus what the count demands), so it is handed as it is. *)
          match cover_of v with
          | Some j when setting = Tight ->
              (* [tight]: each variable that cannot take [v] keeps its falsified literal
                 (the fact) and loses its TRUE one, by a literal axiom. *)
              incr rows_conflicts;
              let at = len in
              let c = t.cov.(j) in
              let ge = ge_row t j in
              let drops =
                Array.fold_right
                  (fun i acc ->
                    let tm = t.terms.(i) in
                    if v < tm.decl_hi && held store ~at tm.x ~lower:false (v - 1) then
                      Lit.ge tm.name (v + 1) :: acc
                    else if v > tm.decl_lo && held store ~at tm.x ~lower:true (v + 1) then
                      Lit.negate (Lit.ge tm.name v) :: acc
                    else acc)
                  t.declaring.(j) []
              in
              let dropped l =
                List.exists (fun d -> Lit.equal d l || Lit.equal d (Lit.negate l)) drops
              in
              let n_neg = List.length (List.filter (fun d -> not d.Lit.positive) drops) in
              Some
                {
                  Propagator.r_terms =
                    List.filter (fun (_, l) -> not (dropped l)) ge.Propagator.r_terms;
                  r_degree = ge.Propagator.r_degree - n_neg;
                  r_cid = c.ge_cid;
                  r_base =
                    Some
                      {
                        Propagator.b_expl =
                          Explanation.deferred (fun () ->
                              match drops with
                              | [] -> Explanation.model_row c.ge_cid
                              | _ ->
                                  Explanation.combine
                                    [
                                      cite c.ge_cid;
                                      Explanation.weaken
                                        (List.map (fun d -> (1, d)) drops);
                                    ]
                                    1);
                        b_premises = lazy [ ge ];
                      };
                }
          | Some j ->
              incr rows_conflicts;
              Some (ge_row t j)
          | None -> decline ())
      | _ -> if setting = Row_off then None else decline ())
  | Some (a, b, push, at) -> (
      let covs = List.filter_map cover_of (range a b) in
      let y = match push with Some p -> Some p.p_var | None -> None in
      let kept = ref [] and cleared = ref [] in
      Array.iter
        (fun tm ->
          if tm.decl_hi >= a && tm.decl_lo <= b then
            let has_l = a > tm.decl_lo and has_u = b < tm.decl_hi in
            let open_l = has_l && not (held store ~at tm.x ~lower:true a) in
            let open_u = has_u && not (held store ~at tm.x ~lower:false b) in
            let keep =
              y = Some tm.x
              ||
              match setting with
              | Hall_set -> (not open_l) && not open_u
              | Tight ->
                  ((not open_l) && not open_u)
                  || open_l <> open_u
                     && not
                          (if open_l then held store ~at tm.x ~lower:false (a - 1)
                           else held store ~at tm.x ~lower:true (b + 1))
              | Scope | Row_off | Row_auto -> not (open_l && open_u)
            in
            if keep then kept := (tm, has_l, has_u) :: !kept
            else cleared := tm :: !cleared)
        t.terms;
      let kept = List.rev !kept and cleared = List.rev !cleared in
      let degree =
        List.length kept
        + List.fold_left (fun acc j -> acc + t.cov.(j).cconst - t.cov.(j).cdlo) 0 covs
      in
      (* The pivot on y's ladder, as all_different's [pb_row] walks it. *)
      let walk =
        match (push, q.Propagator.q_pivot) with
        | None, _ | _, None -> Some None
        | Some p, Some { Lit.v = Lit.Ge (nm, c); positive } ->
            let e = Store.trail_entry store at in
            if not (String.equal nm p.p_name) then None
            else if p.p_lower && positive then
              if c = b + 1 then Some None
              else if c > Domain.lo e.Store.old && c <= b then
                Some (Some (c, b + 1, Lit.ge nm c))
              else None
            else if (not p.p_lower) && not positive then
              if c = a then Some None
              else if c > a && c <= Domain.hi e.Store.old then
                Some (Some (a, c, Lit.negate (Lit.ge nm c)))
              else None
            else None
        | Some _, Some _ -> None
      in
      match walk with
      | None -> decline ()
      | Some _ when List.length covs <> b - a + 1 || degree <= 0 -> decline ()
      | Some walk ->
          if push = None then incr rows_conflicts else incr rows_pushes;
          let lits ((tm : term), has_l, has_u) =
            let l = Lit.negate (Lit.ge tm.name a) and u = Lit.ge tm.name (b + 1) in
            let l, u =
              match (walk, push) with
              | Some (_, _, lit), Some p when Var.equal p.p_var tm.x ->
                  if p.p_lower then (l, lit) else (lit, u)
              | _ -> (l, u)
            in
            (if has_l then [ (1, l) ] else []) @ if has_u then [ (1, u) ] else []
          in
          let counts =
            List.concat_map
              (fun j ->
                let c = t.cov.(j) in
                List.map (fun k -> (1, Lit.ge c.cname k)) (range (c.cdlo + 1) c.cdhi))
              covs
          in
          let walk_rungs =
            match (walk, push) with
            | Some (from_, to_, _), Some p ->
                List.map (fun u -> (p.p_name, u)) (range from_ (to_ - 1))
            | _ -> []
          in
          let clear_rungs =
            List.concat_map
              (fun tm ->
                let a' = Int.max a tm.decl_lo and b' = Int.min b tm.decl_hi in
                if a' > tm.decl_lo && b' < tm.decl_hi then
                  List.map (fun u -> (tm.name, u)) (range a' b')
                else [])
              cleared
          in
          let expl =
            Explanation.deferred (fun () ->
                Explanation.combine
                  (List.map (fun j -> cite t.cov.(j).le_cid) covs
                  @ List.concat_map (fun tm -> drop_summands t tm ~a ~b) cleared
                  @
                  match (walk, push) with
                  | Some (from_, to_, _), Some p -> rung_summands t p.p_name ~from_ ~to_
                  | _ -> [])
                  1)
          in
          let premises =
            lazy
              (List.map (le_row t) covs
              @ List.map (fun (nm, u) -> rung_row t nm u) (clear_rungs @ walk_rungs))
          in
          Some
            {
              Propagator.r_terms = List.concat_map lits kept @ counts;
              r_degree = degree;
              r_cid = t.cov.(List.hd covs).le_cid;
              r_base = Some { Propagator.b_expl = expl; b_premises = premises };
            })

(* The variables the counting READ are named, and only those (M7-T24, D-0099).

   Rule A's top level weakens the indicator of every x that is neither confined nor the
   target, so D-0026's reverse agreement check ([Explanation.top_weaken_owners]: since
   D-0026 made reasons declarative data, every variable a derivation weakens at its top
   level must be named in the reason) requires the reason to name every x the HIGH rows
   mention -- the x that DECLARE a value of [a, b], [in_scope_of] below. An x that
   declares no value of the interval appears in no row the derivation cites, and naming it
   only made the trace line weaker and longer. The counts are named at their upper bound,
   which is the only one rule A reads.

   EACH FACT IS THE BOUND ITSELF, never the reason behind it.  Until M7-T24 this function
   also appended the trail reason of every bound that a decision-level entry had set
   ([s_lo_why]/[s_hi_why], taken from [Store.lo_support]), on the argument of a
   [fact_summand] that cited such a bound as the clause `l \/ ~why`.  Nothing called
   [fact_summand]: every derivation here leaves a non-root bound's literal in the row
   ([bound_cancels]), so the trace line needs the bound's own literal in its tail and
   nothing more.  What the appending did instead was unfold the implication DAG into a
   tree -- a gcc reason carried the reasons of the gcc prunings beneath it, which carried
   theirs -- and on 2015_roster (D-0097's routed flatten) that is where 1.81 GB of the
   proof went: 926 `rup` lines held 99.998 % of the bytes, the longest 168 MB, one literal
   repeated 854 545 times in it, and the 11.8 GB of RSS was the same lists being copied.
   [pol] lines were 30 KB in all.  See D-0099. *)
let in_scope_of ~a ~b s = List.exists (fun v -> declares s v) (range a b)

(* THE FACTS A DERIVATION LEAVES, and only those (M18-coverage-T11, D-0234).

   A reason must NAME every variable whose literal the derivation weakens at the top
   level (D-0026's reverse arm), but its FACTS need only be the bounds the derivation
   leaves in its row. A fact of a variable whose terms the derivation clears for free (a
   ladder chain, a literal axiom) is a fact the trace line does not need, and since gcc's
   conflicts reach 1UIP (M18-coverage-T11) every such fact is a literal 1UIP has to
   resolve away or keep. So each rule names its scope with three kinds of entry, from the
   same snapshot:

     - [both_bounds] for a variable whose two bound literals the derivation LEAVES in its
       row where a decision moved them -- rule A's confined variables and its target
       (their [alo_summands] / [prune_expl] chains), rule C's fixed takers
       ([fixed_leftovers]);
     - [excluding_bound] for a variable whose ONE bound clears the value -- rule C's and
       rule (b)'s [gone] ([zero_summands] leaves exactly that bound);
     - [named_only] for every other variable of the scope: its terms are cleared by a
       ladder chain ([drop_summands], [free_summands]) or by literal axioms
       ([cost_summands]), which read nothing, and it is NAMED, by the fact that it is
       at least its declared minimum -- a fact with no literal ([Reason.lit_of_fact]
       answers [None]), which costs the trace line and the learned clause nothing and
       keeps the reverse arm of D-0026 satisfied. That is how this module has always
       named a count (`at_least cdlo`, [count_named]).

   Until M18-coverage-T11 one function, [scope_facts], named every variable of the scope
   at BOTH its current bounds, and the counts at their upper one: the right scope and the
   wrong set of facts. Measured (D-0234, 60 s, no proof): with those facts on the
   conflicts, rws e-30-s-9 ran at 1 151 nodes/s and e-25-s-7 at 1 209; with the facts
   above, 1 636 and 1 406.

   The trace lines stay RUP where they were: the ahead lines (rule A, rule C's lower
   push, rule (a)'s hole) because every literal their derivation leaves is the negation of
   a fact still listed; the two that are RUP against one model row alone (rule C's upper
   push, rule (b)) because a variable that holds the value contributes at most 1 to that
   row's slack whether or not its bounds are asserted -- the argument their comments
   already make never used those bounds. *)
let named_only s = Reason.at_least ~name:s.s_name ~decl:s.s_dlo s.s_dlo

let both_bounds s =
  [
    Reason.at_least ~name:s.s_name ~decl:s.s_dlo s.s_lo;
    Reason.at_most ~name:s.s_name ~decl:s.s_dhi s.s_hi;
  ]

let excluding_bound s v =
  if v < s.s_lo then Reason.at_least ~name:s.s_name ~decl:s.s_dlo s.s_lo
  else Reason.at_most ~name:s.s_name ~decl:s.s_dhi s.s_hi

(* A count is named (at its declared minimum, no literal) and, where the rule reads it,
   at the one bound it reads. A constant has no name. *)
let count_named k ~read =
  if View.is_const k.k_cov.cx then []
  else
    Reason.at_least ~name:k.k_cov.cname ~decl:k.k_cov.cdlo k.k_cov.cdlo
    ::
    (match read with
    | `Hi -> [ Reason.at_most ~name:k.k_cov.cname ~decl:k.k_cov.cdhi k.k_hi ]
    | `Lo -> [ Reason.at_least ~name:k.k_cov.cname ~decl:k.k_cov.cdlo k.k_lo ]
    | `Nothing -> [])

(* Rule A and rule (a): the confined set and the target at both bounds, every other
   variable of the scope named, the counts at their upper bound. *)
let capacity_facts ~scope ~read ~caps =
  List.concat_map (fun s -> if read s then both_bounds s else [ named_only s ]) scope
  @ List.concat_map (fun k -> count_named k ~read:`Hi) caps

(* ----------------------------------------------------------- rule C: the count bounds *)

(* `- e_i^v >= 0` -- clearing the indicator of a value the variable CANNOT take, at no
   cost in degree, from the bound that excludes it.  Below the window: the literal axiom
   ~x_ge_v pays for the positive half, and the chain v+1 -> lo(x) walks the negative half
   up to the bound, which is what is left in the row.  Above it: the free axiom
   x_ge_(v+1) and the chain hi(x)+1 -> v, leaving x_ge_(hi+1).  Both leftovers are the
   variable's own bound and are [bound_cancels]' business. *)
let zero_summands t s v =
  if v < s.s_lo then
    (if v > s.s_dlo then [ Explanation.weaken [ (1, Lit.negate (Lit.ge s.s_name v)) ] ]
     else [])
    @ rung_summands t s.s_name ~from_:(v + 1) ~to_:s.s_lo
  else if v > s.s_hi then
    (if v < s.s_dhi then [ Explanation.weaken [ (1, Lit.ge s.s_name (v + 1)) ] ] else [])
    @ rung_summands t s.s_name ~from_:(s.s_hi + 1) ~to_:v
  else invalid_arg "Gcc.zero_summands: the value is inside the current window"

(* `- e_i^v >= -1` -- clearing the indicator of a value the variable CAN take, at the one
   unit of degree a literal axiom costs (D-0009: a bound fact in a [pol] needs a
   constraint id, so a bare literal enters only as an axiom). Two axioms, one per end, and
   no fact: this is the only clearing in the module that reads nothing. *)
let cost_summands s v =
  (if v > s.s_dlo then [ Explanation.weaken [ (1, Lit.negate (Lit.ge s.s_name v)) ] ]
   else [])
  @ if v < s.s_dhi then [ Explanation.weaken [ (1, Lit.ge s.s_name (v + 1)) ] ] else []

(* `e_i^v >= 0` -- clearing an indicator out of the LOWER row, where it appears
   negatively and so clears for free.  In the general case that is one ladder rung; at a
   declared end the rung does not exist and the constant makes a literal axiom do it. *)
let free_summands t s v =
  if v > s.s_dlo && v < s.s_dhi then
    [ cite (cid_of "ladder rung" (Encoding.consistency_id t.enc s.s_name v)) ]
  else if v <= s.s_dlo then
    [ Explanation.weaken [ (1, Lit.negate (Lit.ge s.s_name (v + 1))) ] ]
  else [ Explanation.weaken [ (1, Lit.ge s.s_name v) ] ]

(* A variable FIXED to v contributes `e_i^v >= 1` to the lower row, and it contributes it
   BY CONTRIBUTING NOTHING: its term is -x_ge_v + x_ge_(v+1), whose normalisation moves a
   whole unit onto the right-hand side and leaves exactly ~x_ge_v and x_ge_(v+1) -- which
   are its two bounds, since lo = hi = v.  So there is no line to build here at all, only
   the two leftovers for [bound_cancels], and the degree the lower rule needs is the
   arithmetic's own.  This function exists to say so; deleting it would leave the reader
   hunting for the missing summand. *)
let fixed_leftovers s v = ((if v > s.s_dlo then 1 else 0), if v < s.s_dhi then 1 else 0)

(* The ladder step both count rules end with, in its two directions.

   After the x terms are cleared the upper rule holds `- sum_k c_ge_k >= cdlo - may` and
   the lower one `sum_k c_ge_k >= must - cdlo`.  Neither is yet a literal about the
   bound.  Turning the first into ~c_ge_(may+1) and the second into c_ge_must is the
   same move twice: relate every other rung to the one wanted by a chain, weaken the
   rest away, and divide once.  The division is where the degree rounds UP to 1, and it
   is the only place in this module where [Combine]'s divisor does real work. *)
let ladder_at_most t ~c ~may =
  if may < c.cdlo then
    (* Fewer possible takers than the count's declared minimum.  Every rung clears for
       free -- the terms are negative -- and the row is 0 >= cdlo - may >= 1. *)
    ( List.map
        (fun kk -> Explanation.weaken [ (1, Lit.ge c.cname kk) ])
        (range (c.cdlo + 1) c.cdhi),
      1 )
  else
    ( (* The chains j -> may+1 for j = cdlo+1 .. may: rung u lies in u - cdlo. *)
      rung_weighted t c.cname ~from_:(c.cdlo + 1) ~to_:(may + 1) ~weight:(fun u ->
          u - c.cdlo)
      @ List.map
          (fun kk -> Explanation.weaken [ (1, Lit.ge c.cname kk) ])
          (range (may + 2) c.cdhi),
      may - c.cdlo + 1 )

let ladder_at_least t ~c ~must =
  if must > c.cdhi then
    ( List.map
        (fun kk -> Explanation.weaken [ (1, Lit.negate (Lit.ge c.cname kk)) ])
        (range (c.cdlo + 1) c.cdhi),
      1 )
  else
    ( List.map
        (fun kk -> Explanation.weaken [ (1, Lit.negate (Lit.ge c.cname kk)) ])
        (range (c.cdlo + 1) (must - 1))
      (* The chains must -> kk for kk = must+1 .. cdhi: rung u lies in cdhi - u. *)
      @ rung_weighted t c.cname ~from_:must ~to_:c.cdhi ~weight:(fun u -> c.cdhi - u),
      c.cdhi - must + 1 )

let c_upper_expl t ~k ~lists ~may =
  let c = k.k_cov in
  let v = c.cv in
  Explanation.deferred (fun () ->
      let poss, gone = lists () in
      let tail, divisor = ladder_at_most t ~c ~may in
      Explanation.combine
        ((cite c.ge_cid :: List.concat_map (fun s -> zero_summands t s v) gone)
        @ List.concat_map (fun s -> cost_summands s v) poss
        @ bound_cancels
            ~lo_of:(fun s -> if v < s.s_lo then 1 else 0)
            ~hi_of:(fun s -> if v > s.s_hi then 1 else 0)
            gone
        @ tail)
        divisor)

let c_lower_expl t ~k ~lists ~must =
  let c = k.k_cov in
  let v = c.cv in
  Explanation.deferred (fun () ->
      let fixed, others = lists () in
      let tail, divisor = ladder_at_least t ~c ~must in
      Explanation.combine
        ((cite c.le_cid :: List.concat_map (fun s -> free_summands t s v) others)
        @ bound_cancels
            ~lo_of:(fun s -> fst (fixed_leftovers s v))
            ~hi_of:(fun s -> snd (fixed_leftovers s v))
            fixed
        @ tail)
        divisor)

(* THE EMPTYING PUSH OF RULE C, and it is rule A's "one more line" again (M7-T21, D-0084).

   A rule C push that EMPTIES the count -- lo(c) := must above hi(c), or hi(c) := may
   below lo(c) -- is reported by [Store.apply]'s [Failed] arm with the push's own
   derivation, so that derivation must be CONTRADICTING. [ladder_at_least] and
   [ladder_at_most] only make it so when the bound overshoots the count's DECLARED range;
   when it overshoots only the CURRENT one, what they derive is the perfectly valid
   `c >= must` (resp. `c <= may`) and 3.0.2 answers "The constraint with ID n is not
   contradicting" (test/models/gcc_count_empty_root_unsat.fzn: a count that a SECOND gcc
   pinned to 0 at the root). What closes it is the count's own opposite bound, walked to
   by its rungs and cited as the unit line that states it -- [Explanation.defining], and
   only where that bound was established at the root, which is the only place the
   conflict must close (a deeper one leaves the literal in the row, which the nogood
   propagates on, exactly as [bound_cancels] already argues). [deferred] because the
   rung ids exist only once the proof has started; the root test was taken eagerly in
   the [csnap]. *)
let close_lower t ~k ~must expl =
  let c = k.k_cov in
  if must > k.k_hi && must <= c.cdhi && k.k_hi < c.cdhi && k.k_hi_root then
    Explanation.deferred (fun () ->
        Explanation.combine
          (Explanation.term 1 expl
           :: rung_summands t c.cname ~from_:(k.k_hi + 1) ~to_:must
          @ [ Explanation.defining 1 (Lit.le c.cname k.k_hi) ])
          1)
  else expl

let close_upper t ~k ~may expl =
  let c = k.k_cov in
  if may < k.k_lo && may >= c.cdlo && k.k_lo > c.cdlo && k.k_lo_root then
    Explanation.deferred (fun () ->
        Explanation.combine
          (Explanation.term 1 expl
           :: rung_summands t c.cname ~from_:(may + 1) ~to_:k.k_lo
          @ [ Explanation.defining 1 (Lit.ge c.cname k.k_lo) ])
          1)
  else expl

(* ------------------------------------------- the two single-value rules (M7-T24) *)

(* RULE (a) -- A SATURATED VALUE IS REMOVED FROM EVERYONE ELSE (M7-T24, D-0099).

   When the variables FIXED to v already number hi(c_v) - const_v, no other x may take v.
   This is rule A on the singleton interval [v, v]: its confined set H is exactly the x
   fixed to v, its capacity is hi(c_v) - const_v, and |H| = cap is the saturation.  Rule A
   already pushed a BOUND off v when v sat at one -- but only when both v in [los] and v
   in [his] made [v, v] a candidate interval, which a zero-capacity value nobody is fixed
   to never is -- and it never touched a v strictly INSIDE a window, which is the one
   inference D-0097 measured std's decomposition making and gcc not.

   So [pass] enumerates the singletons per cover value, and the outcome has two shapes and
   one derivation:

     - v at a bound of y: rule A's own push, [prune_expl] over [v, v], unchanged;
     - v strictly inside y's window: the same counting, STOPPED one step earlier.  After
       [cap_summands] over [v, v] with y as the extra variable the row is
         y_ge_(v+1) - y_ge_v >= 0,   i.e.   ~y_ge_v + y_ge_(v+1) >= 1
       -- which is precisely the ORDER clause D-0086 (b) makes the one convention for a
       hole (a hole has one currency, whoever states it), so the entry needs no currency
       bridge: an embedder citing this hole through [Store.remover] (D-0084 shape 1, a
       derivation one propagator embeds in another) gets the order clause it expects. Its
       non-root facts -- the fixed variables' bounds, the count's upper bound -- are
       literals left in the row, exactly as in rule A, and the reason names them.

   Not RUP alone (the free rungs that drop every other x are second constraints, as in
   rule C's lower push), so the removal is made under [Store.deriving_ahead]. *)
let hole_expl t ~v ~halls ~caps ~y =
  Explanation.deferred (fun () ->
      Explanation.combine
        (cap_summands t ~a:v ~b:v ~halls ~caps ~extra:(Some y)
        @ bound_cancels
            ~lo_of:(fun s -> fst (alo_leftovers s ~a:v ~b:v))
            ~hi_of:(fun s -> snd (alo_leftovers s ~a:v ~b:v))
            halls)
        1)

(* RULE (b) -- A FORCED VALUE FIXES ITS CANDIDATES (M7-T24, D-0099).

   When the x whose window still holds v number exactly lo(c_v) - const_v and some of them
   are not yet fixed to v, every one of them must take v.  The header's "What is NOT here"
   point 2 used to call this the decomposition's job, but a call routed to gcc has no
   decomposition row left to do it, and that is why it is here.  M7-T24 added it after
   D-0097 measured the one-value `count` route to gcc losing to std's decomposition and
   withdrew that route.

   THE DERIVATION is rule C's upper one with the target's indicator kept and the count's
   ladder paid for from BELOW instead of bounded:

     [ge_cid]       sum_{D_v} e_i - sum_{k = cdlo+1}^{cdhi} c_ge_k  >=  cdlo - const_v
     count, k <= lo(c):  the chains k -> lo(c) and lo(c) - cdlo copies of the fact
                         c_ge_lo(c), which adds back lo(c) - cdlo units of degree
     count, k > lo(c):   the free axiom c_ge_k >= 0
     x that cannot take v ([zero_summands]): free, from the bound that excludes it
     every other candidate ([cost_summands]): -e_i >= -1, one unit each

   leaving e_y >= lo(c) - const_v - (|candidates| - 1) = 1, i.e. y_ge_v + ~y_ge_(v+1) >=
   2: both bounds at once.  Each push keeps one of the two literals by adding the trivial
   axiom of the other ([Weaken]), and [ladder_lift] puts it in D-0010's currency as every
   other bound move of this module.  A candidate must still HOLD v: one whose window
   contains v around a hole would be fixed onto the hole, and the emptying would carry a
   derivation that is not contradicting, so the rule waits for rule C to see it.

   NOT made ahead, and for rule C's UPPER push's reason: the trace line is RUP against
   [ge_cid] alone.  Assume the push false and the facts true; the ladder sets every
   literal the bounds decide, the target's indicator falls to 0, and the row's slack is
   the other candidates' indicators at most 1 each -- one short.  Unlike rule (a), no
   indicator the row needs is held up by a rung unit propagation cannot sum, because every
   free one appears POSITIVELY.  The derivation is still written wherever a later [pol]
   consumes the push (a root conflict, test/models/gcc_forced_root_unsat.fzn). *)
let forced_expl t ~k ~v ~lists ~y ~lower =
  let c = k.k_cov in
  let lo = k.k_lo in
  Explanation.deferred (fun () ->
      let poss, gone = lists () in
      let others = List.filter (fun s -> not (String.equal s.s_name y.s_name)) poss in
      let keep_low = lower in
      let base =
        Explanation.combine
          (cite c.ge_cid
           :: rung_weighted t c.cname ~from_:(c.cdlo + 1) ~to_:lo ~weight:(fun u ->
                  u - c.cdlo)
          @ (if lo > c.cdlo && k.k_lo_root then
               [ Explanation.defining (lo - c.cdlo) (Lit.ge c.cname lo) ]
             else [])
          @ List.map
              (fun kk -> Explanation.weaken [ (1, Lit.ge c.cname kk) ])
              (range (lo + 1) c.cdhi)
          @ List.concat_map (fun s -> zero_summands t s v) gone
          @ bound_cancels
              ~lo_of:(fun s -> if v < s.s_lo then 1 else 0)
              ~hi_of:(fun s -> if v > s.s_hi then 1 else 0)
              gone
          @ List.concat_map (fun s -> cost_summands s v) others
          @
          if keep_low then
            if v < y.s_dhi then [ Explanation.weaken [ (1, Lit.ge y.s_name (v + 1)) ] ]
            else []
          else if v > y.s_dlo then
            [ Explanation.weaken [ (1, Lit.negate (Lit.ge y.s_name v)) ] ]
          else [])
          1
      in
      ladder_lift t ~y ~lower ~bound:v base)

(* ------------------------------------------------------------------------ propagation *)

exception Found of Store.conflict

(* ------------------------------------- a conflict carries its facts (M18-coverage-T11)

   THE RULE (D-0234), all_different's of M7-T33 (D-0156) restated once for every push of
   this module, in [pass]'s [apply]: a push whose bound crosses the LIVE opposite bound of
   its target is, under a decision, not made; it is reported as the conflict, under
   [Store.deriving_ahead], with the push's own facts plus that crossed bound
   ([conflict_facts]). [Trace.conflict_line] then writes the push's derivation first and
   `rup ~facts >= 1` after it (cumulative's arrangement, D-0096). So 1UIP clause learning
   gets a non-empty cut from every conflict of this module. The line is unit propagation
   against that one derivation, because every literal the derivation leaves in its row
   is the negation of a listed fact:

     - a bound of a variable or count the counting read, left where a decision moved it
       ([bound_cancels] cancels root ones only) -- the push's own facts, which state
       exactly those bounds ([capacity_facts], [both_bounds], [excluding_bound]);
     - the pushed target's residue. For rule A's pigeonhole it is [y_ge_(hi(y)+1)], left
       by [prune_expl]'s chain from the snapshot top, and y's snapshot top is already in
       [capacity_facts] (y is the target). For every other emptying push the derivation
       proves a VALID bound (`y >= b + 1`, `c <= may`, `c >= must`) that the live store
       contradicts, and the live opposite bound -- the crossed fact -- falsifies it
       through the ladder rungs, which unit propagation walks. That is the fact
       [Store.apply]'s [Failed] arm says a conflict line needs and a pruning's reason does
       not carry. A constant count has no literal and none is needed: its derivation takes
       the declared-range arm of [ladder_at_most] / [ladder_at_least], which is already
       contradicting.

   Before M18-coverage-T11 every conflict of this module -- rule A's pigeonhole (|H| >
   cap, one surplus confined variable pushed past its own top), rule C's shortfall and
   surplus (a count pushed past its opposite bound), and a stale push of either rule that
   lands on a variable an earlier push of the pass had already confined -- reached the
   store as a pruning that must fail, and [Store.apply]'s [Failed] arm paired the
   derivation with [Reason.none] at every depth. Sound (search.ml's D-0040 arm writes the
   derivation and the decision nogood closes the branch), but [Learn.at_conflict] got an
   EMPTY cut, and on rotating-workforce 82 to 99.9 % of the conflicts learned nothing
   (D-0232 section 2: rws e-30-s-9, 1.05 M nodes and 78 clauses, where Chuffed answers in
   121 791 nodes; D-0232 is the record of why regular-heavy models complete so little).

   AT THE ROOT NOTHING CHANGES: the push runs and fails as before, its derivation closes
   to [0 >= 1] where every bound it read is root-established and cancelled, and every root
   refutation is byte-identical. The test reads the store LIVE ([View.lo] / [View.hi]), so
   it agrees with [Store.apply]'s [Failed] exactly: [set_lo] to a bound at or below [hi]
   always lands on a value (a hole moves it up to the next one, at most [hi]).

   No new [Explanation] constructor, no change outside this module: [Store.conflict],
   [Store.deriving_ahead] and the trace's c_ahead path are the ones all_different,
   cumulative and element already use. *)

(* Each fact once, first occurrence kept: the crossed bound often IS one of the push's
   facts (rule A's pigeonhole, whose snapshot top is still live), and a conflict line is a
   clause, so a repeat is a longer line saying the same thing. alldiff.ml has the same
   function; a shared one belongs in reason.ml, which this module's task did not own. *)
let distinct_facts facts =
  let seen = Hashtbl.create 16 in
  List.filter
    (fun f ->
      if Hashtbl.mem seen f then false
      else (
        Hashtbl.replace seen f ();
        true))
    facts

(* The bound a push to [lower]'s side crosses, read live: the target's top for a lower
   push, its bottom for an upper one. [x] is a plain variable (rule A, rule (b), a count
   variable) or a constant count, which has no literal to name. *)
let conflict_facts store (j : Reason.justified) ~name ~dlo ~dhi x ~lower =
  distinct_facts
    (Reason.facts j.Reason.reason
    @
    if View.is_const x then []
    else if lower then [ Reason.at_most ~name ~decl:dhi (View.hi store x) ]
    else [ Reason.at_least ~name ~decl:dlo (View.lo store x) ])

(* The snapshot's window holds [v] / is exactly [v]: the two tests rule C and rules (a)
   and (b) sort a value's variables by. *)
let holds_v v s = s.s_lo <= v && v <= s.s_hi
let fixed_at v s = s.s_lo = v && s.s_hi = v
let count_where p l = List.fold_left (fun n s -> if p s then n + 1 else n) 0 l

(* A push's justified value with its reason REBUILT from the pass's trail cut [h] (D-0275,
   see [snap_at]): [facts_of] is the rule's own fact builder, applied to the snapshots
   [scope ()] reads back; [eager] is the snapshot list the pass holds now, which
   BAGUETTE_DEBUG checks the rebuilt list against at the push; [empty] is stated by the
   caller from its scope's size, so that no list is built for it. *)
let rebuilt_because h ~concludes ~empty ~scope ~facts_of ~eager justification =
  (* Built at the first ask and kept from then on: an entry the trace writes is asked
     again by the settle walks and by conflict analysis, and an entry nothing asks for
     (most of them, in a dive) keeps nothing. Every ask still checks the cut. *)
  let memo = ref None in
  let compute () =
    Store.check_history h;
    match !memo with
    | Some l -> l
    | None ->
        let l = facts_of (scope ()) in
        memo := Some l;
        l
  in
  if Debug.enabled then
    Debug.check "D-0275: a gcc reason rebuilt from the trail cut is the snapshot's"
      (fun () -> facts_of (scope ()) = facts_of (eager ()));
  Reason.because_rebuilt ~concludes ~empty compute justification

(* No fact for a constant count ([count_named]), one or two for a variable. *)
let counts_const caps = List.for_all (fun k -> View.is_const k.k_cov.cx) caps

(* Rule C for every cover value: the two counts first, and the lists and the facts a push
   names only for a push, so a pass that pushes nothing (most of them) builds no lists
   and no facts (M16-file-review-T2, D-0190). They are the same lists, built from the
   same snapshot by the same filters, as when they were built for every value. The facts
   are one value for both pushes. *)
let rule_c t store ~h ~dvs ~caps ~apply =
  List.iteri
    (fun j k ->
      let c = k.k_cov in
      let v = c.cv in
      let dv = dvs.(j) in
      let ids = t.declaring.(j) in
      let scope () = snaps_of_ids h t ids in
      let scope_bounds () = bounds_of_ids h t ids in
      let empty = dv = [] && counts_const [ k ] in
      let may = c.cconst + count_where (holds_v v) dv in
      let must = c.cconst + count_where (fixed_at v) dv in
      (* D-0332: a push that empties the count under a decision is a conflict ([apply]'s
         test), recorded for [pb_row]: the shortfall's row is the `>=` half, the
         surplus's the capacity row of [v, v]. *)
      let at_level = Store.level store > 0 in
      (if may < k.k_hi then
         if at_level && may < k.k_lo then
           t.log.failed <- Some (Store.trail_length store, v, v, true);
       let lists () =
         let dv = scope () in
         (List.filter (holds_v v) dv, List.filter (fun s -> not (holds_v v s)) dv)
       in
       (* D-0234: a taker is cleared by two literal axioms, a non-taker by the bound
          that excludes [v]. *)
       let facts_of dv =
         List.map (fun s -> if holds_v v s then named_only s else excluding_bound s v) dv
         @ count_named k ~read:`Nothing
       in
       apply ~ahead:false ~who:(c.cname, c.cdlo, c.cdhi) ~lower:false c.cx may
         (rebuilt_because h
            ~concludes:(Some (Reason.at_most ~name:c.cname ~decl:c.cdhi may))
            ~empty ~scope:scope_bounds ~facts_of
            ~eager:(fun () -> dv)
            (close_upper t ~k ~may (c_upper_expl t ~k ~lists ~may))));
      if must > k.k_lo then (
        if at_level && must > k.k_hi then
          t.log.failed <- Some (Store.trail_length store, v, v, false);
        let lists () =
          let dv = scope () in
          (List.filter (fixed_at v) dv, List.filter (fun s -> not (fixed_at v s)) dv)
        in
        (* D-0234: a fixed taker leaves its two bounds, every other indicator clears on
           a free rung. *)
        let facts_of dv =
          List.concat_map
            (fun s -> if fixed_at v s then both_bounds s else [ named_only s ])
            dv
          @ count_named k ~read:`Nothing
        in
        apply ~ahead:true ~who:(c.cname, c.cdlo, c.cdhi) ~lower:true c.cx must
          (rebuilt_because h
             ~concludes:(Some (Reason.at_least ~name:c.cname ~decl:c.cdlo must))
             ~empty ~scope:scope_bounds ~facts_of
             ~eager:(fun () -> dv)
             (close_lower t ~k ~must (c_lower_expl t ~k ~lists ~must)))))
    caps;
  ignore store

(* One pass.  Rule C first -- it is O(values * n) and it is what turns a shortfall into a
   conflict -- then rule A over every candidate interval all of whose values are in the
   cover.  Returns whether a push landed; a conflict leaves through [Found].

   ONE SNAPSHOT, EVERY DEDUCTION (I-P6, M6-T19: a pass photographs the store once and
   applies every deduction from it, rather than restarting after each pruning): [snaps]
   and [caps] are taken once and every push either rule justifies from them is applied
   before [loop] takes the next. The argument is alldiff's, in its [pass]: the facts a
   push names are frozen at snapshot values that still hold later in the pass (I-D3: a
   domain only shrinks within a decision level); a window computed from the
   older, wider bounds is a superset of the live one, so a set the snapshot finds
   confined is confined, and what staleness costs is a push the next pass makes
   instead. The one thing read LIVE is the shape of a hole removal, below. *)
let pass t store =
  Propagator.count_pass ();
  let moved = ref false in
  (* The trail cut the snapshot is read back from (D-0275, [snap_at]): taken with it. *)
  let h = Store.history store in
  let snaps_arr = Array.map (snap_of store) t.terms in
  let snaps = Array.to_list snaps_arr in
  let caps = Array.to_list (Array.map (csnap_of store) t.cov) in
  (* Per cover value, the snapshots of the variables that declare it, in term order: what
     [List.filter (fun s -> declares s v) snaps] gave, read off [t.declaring]. *)
  let dvs =
    Array.map
      (fun ids -> Array.fold_right (fun i acc -> snaps_arr.(i) :: acc) ids [])
      t.declaring
  in
  (* [~ahead] marks a push whose trace line is RUP only after its derivation, so it is
     made under [Store.deriving_ahead] (the per-propagator trigger of M7-T17, D-0082).
     Rule A's capacity push is one: it sums a counting row per cover value of the
     interval.

     Rule C is SPLIT: its UPPER push's line is RUP against the one counting row of its
     own value plus the count's ladder, and its LOWER push's line is not (M7-T21,
     D-0084; this comment used to claim the first for both). The upper line clears every
     indicator with a bound fact the variable's own ladder propagates, so unit propagation
     reaches it. The LOWER push reads the `<=` row, in which every OTHER variable's
     indicator `x_ge_v - x_ge_(v+1)` appears negated, and unit propagation treats its two
     literals independently: it cannot see that the indicator is never negative, because
     that is the ladder rung `x_ge_(v+1) -> x_ge_v`, a second constraint. With two or more
     other variables holding v strictly inside their window the row keeps slack and never
     fires, and 3.0.2 refused the line (test/models/gcc_count_lower_rup_sat.fzn; with one
     such variable it verifies, which is why no M7-T16 scene saw it). So the lower push
     runs under [deriving_ahead], and [c_lower_expl]'s [free_summands] -- exactly those
     rungs -- go on the page ahead of it. *)
  let apply ?(ahead = false) ~who:(name, dlo, dhi) ~lower x bound j =
    (* A push that would EMPTY its target is, under a decision, the conflict itself, with
       its facts and its derivation ahead -- see [conflict_facts] and the section above
       it (D-0234). At the root it runs and fails as before. *)
    (if
       Store.level store > 0
       && if lower then bound > View.hi store x else bound < View.lo store x
     then
       let facts = conflict_facts store j ~name ~dlo ~dhi x ~lower in
       raise
         (Found
            (Store.deriving_ahead store (fun () ->
                 Store.conflict store
                   (Reason.because ~concludes:None facts j.Reason.justification)))));
    (* Through [View] so that rule C's count may be a constant (M7-T18); rule A's [x] is
       always [View.of_var], whose mutators ARE [Store]'s. *)
    let prune () =
      if lower then View.set_lo store x bound j else View.set_hi store x bound j
    in
    match if ahead then Store.deriving_ahead store prune else prune () with
    | Store.Conflict c -> raise (Found c)
    | Store.Changed ->
        Propagator.count_deduction ();
        moved := true
    | Store.Unchanged -> ()
  in
  rule_c t store ~h ~dvs ~caps ~apply:(fun ~ahead -> apply ~ahead);
  let cover_at = Int_tbl.create 16 in
  List.iter (fun k -> Int_tbl.replace cover_at k.k_cov.cv k) caps;
  let los = List.sort_uniq Int.compare (List.map (fun s -> s.s_lo) snaps) in
  let his = List.sort_uniq Int.compare (List.map (fun s -> s.s_hi) snaps) in
  (* [member] answers "is this snapshot in [halls]" in O(1) -- a set the caller builds
     once per interval, or rule (a)'s [fixed_at v] -- so that a push's facts cost
     O(scope) (D-0234: measured at 17 % of gcc-benchmark l42_3's samples as a
     [List.exists] by name over [halls] per scope variable). *)
  let push ~a ~b ~halls ~member ~caps_ab ~y ~lower x bound =
    (* The scope is the terms that DECLARE a value of [a, b], a static set; only their
       bounds are read back from the cut (D-0275). *)
    let in_ab tm = a <= b && tm.decl_lo <= b && a <= tm.decl_hi in
    let scope () =
      Array.fold_right
        (fun tm acc -> if in_ab tm then bounds_at h tm :: acc else acc)
        t.terms []
    in
    let yv = y.s_var in
    (* D-0332: the push, or the capacity conflict it is when it would empty [y] under a
       decision ([apply]'s test), recorded for [pb_row]. *)
    let len0 = Store.trail_length store in
    (if Store.level store > 0 then
       let d = Store.get store x in
       if if lower then bound > Domain.hi d else bound < Domain.lo d then
         t.log.failed <- Some (len0, a, b, false));
    apply ~ahead:true ~who:(y.s_name, y.s_dlo, y.s_dhi) ~lower (View.of_var x) bound
      (rebuilt_because h
         ~concludes:
           (Some
              (if lower then Reason.at_least ~name:y.s_name ~decl:y.s_dlo bound
               else Reason.at_most ~name:y.s_name ~decl:y.s_dhi bound))
         ~empty:((not (Array.exists in_ab t.terms)) && counts_const caps_ab)
         ~scope
         ~facts_of:(fun scope ->
           capacity_facts ~scope
             ~read:(fun s -> Var.equal s.s_var yv || member s)
             ~caps:caps_ab)
         ~eager:(fun () -> List.filter (in_scope_of ~a ~b) snaps)
         (prune_expl t ~a ~b ~halls ~caps:caps_ab ~y ~lower ~bound));
    let len1 = Store.trail_length store in
    if len1 > len0 then
      log_push t (len1 - 1)
        { p_a = a; p_b = b; p_var = yv; p_name = y.s_name; p_lower = lower }
  in
  (* Rules (a) and (b) (M7-T24): one cover value at a time, before the interval search,
     because each is O(n) per value. They are the per-value inferences std's
     decomposition makes and the interval rules miss (D-0097). *)
  List.iteri
    (fun j k ->
      let c = k.k_cov in
      let v = c.cv in
      let dv = dvs.(j) in
      let ids = t.declaring.(j) in
      let scope () = snaps_of_ids h t ids in
      let scope_bounds () = bounds_of_ids h t ids in
      let empty = dv = [] && counts_const [ k ] in
      let is_fixed = fixed_at v in
      let holds = holds_v v in
      (* Counted first, as in [rule_c]; the lists are built only where a rule fires, from
         the same snapshot by the same filters (D-0190). *)
      let n_fixed = count_where is_fixed dv in
      (* (a) saturated *)
      (if c.cconst + n_fixed = k.k_hi then
         let fixed = List.filter is_fixed dv in
         List.iter
           (fun y ->
             if not (is_fixed y) then
               if y.s_lo = v then
                 push ~a:v ~b:v ~halls:fixed ~member:is_fixed ~caps_ab:[ k ] ~y
                   ~lower:true y.s_var (v + 1)
               else if y.s_hi = v then
                 push ~a:v ~b:v ~halls:fixed ~member:is_fixed ~caps_ab:[ k ] ~y
                   ~lower:false y.s_var (v - 1)
               else if
                 (* LIVE, not [y]'s snapshot bounds: an earlier push of this pass may have
                    moved a bound of [y] onto [v], and a removal AT a bound is a bound
                    move, which this entry's [~concludes:None] does not describe (I-P6's
                    "shape" clause). Read live, the test is exactly what it was before
                    M6-T19: an interior value, removed as a hole. *)
                 let live = Store.get store y.s_var in
                 Domain.lo live < v && v < Domain.hi live && Domain.mem live v
               then
                 let j =
                   rebuilt_because h ~concludes:None ~empty ~scope:scope_bounds
                     ~facts_of:(fun scope ->
                       capacity_facts ~scope ~read:is_fixed ~caps:[ k ])
                     ~eager:(fun () -> dv)
                     (hole_expl t ~v ~halls:fixed ~caps:[ k ] ~y)
                 in
                 match
                   Store.deriving_ahead store (fun () -> Store.remove store y.s_var v j)
                 with
                 | Store.Conflict cf -> raise (Found cf)
                 | Store.Changed ->
                     Propagator.count_deduction ();
                     moved := true
                 | Store.Unchanged -> ())
           dv);
      (* (b) forced *)
      let n_poss = count_where holds dv in
      if c.cconst + n_poss = k.k_lo && n_fixed < n_poss then
        let poss = List.filter holds dv in
        if List.for_all (fun s -> Domain.mem (Store.get store s.s_var) v) poss then
          let lists () =
            let dv = scope () in
            (List.filter holds dv, List.filter (fun s -> not (holds s)) dv)
          in
          List.iter
            (fun y ->
              if not (is_fixed y) then
                let lower = y.s_lo < v in
                (* D-0234: a non-candidate at the bound that excludes [v], every
                   candidate (the target too) named only -- literal axioms clear them --
                   and the count at the lower bound the rule reads. *)
                let facts_of dv =
                  List.map
                    (fun s -> if holds s then named_only s else excluding_bound s v)
                    dv
                  @ count_named k ~read:`Lo
                in
                apply ~ahead:false ~who:(y.s_name, y.s_dlo, y.s_dhi) ~lower
                  (View.of_var y.s_var) v
                  (rebuilt_because h
                     ~concludes:
                       (Some
                          (if lower then Reason.at_least ~name:y.s_name ~decl:y.s_dlo v
                           else Reason.at_most ~name:y.s_name ~decl:y.s_dhi v))
                     ~empty ~scope:scope_bounds ~facts_of
                     ~eager:(fun () -> dv)
                     (forced_expl t ~k ~v ~lists ~y ~lower)))
            poss)
    caps;
  (* [a, b] is a candidate when every value in it is in the cover, which is
     [b <= reach a], the top of the run of cover values that starts at [a] ([a - 1] when
     [a] is not one). One walk per lower end; before D-0190 every (a, b) pair built
     [range a b] and looked each value up, giving the same pairs, in the same order, with
     the same [caps_ab]. *)
  let reach a =
    let rec up v = if Int_tbl.mem cover_at v then up (v + 1) else v - 1 in
    up a
  in
  (* An interval is worked on only when it can push, which needs a capacity [cap >= 0]
     and at least [cap] variables confined to it (D-0190). [capacc]
     holds the capacity of [a, a + i] summed in value order, as the fold below sums it,
     and the confined variables are COUNTED; the lists are built, exactly as before, only
     for an interval that passes both tests. Most intervals of a pass fail them, and each
     used to build its cover list, the confined list and its partition first. *)
  let rec confined ~a ~b n = function
    | [] -> n
    | s :: rest -> confined ~a ~b (if a <= s.s_lo && s.s_hi <= b then n + 1 else n) rest
  in
  List.iter
    (fun a ->
      let top = reach a in
      let capacc = Array.make (Int.max 0 (top - a + 1)) 0 in
      let acc = ref 0 in
      for i = 0 to top - a do
        let k = Int_tbl.find cover_at (a + i) in
        acc := !acc + k.k_hi - k.k_cov.cconst;
        capacc.(i) <- !acc
      done;
      List.iter
        (fun b ->
          if
            b >= a && b <= top
            && capacc.(b - a) >= 0
            && confined ~a ~b 0 snaps >= capacc.(b - a)
          then
            let caps_ab = List.map (fun v -> Int_tbl.find cover_at v) (range a b) in
            let cap =
              List.fold_left (fun acc k -> acc + k.k_hi - k.k_cov.cconst) 0 caps_ab
            in
            if cap >= 0 then
              (* Variables whose DECLARED range is inside [a, b] consume their unit of
                 capacity by the model row's own constant folding, so they must be in
                 the confined set rather than outside it; ordering them first is what
                 makes that so whenever there is room for them at all. *)
              let all_in = List.filter (fun s -> a <= s.s_lo && s.s_hi <= b) snaps in
              let folded, rest =
                List.partition (fun s -> a <= s.s_dlo && s.s_dhi <= b) all_in
              in
              let ordered = folded @ rest in
              let n = List.length ordered in
              let set_of l =
                let tbl = Int_tbl.create 16 in
                List.iter (fun s -> Int_tbl.replace tbl (Var.to_int s.s_var) ()) l;
                fun s -> Int_tbl.mem tbl (Var.to_int s.s_var)
              in
              if n > cap then
                let halls = List.filteri (fun i _ -> i < cap) ordered in
                let y = List.nth ordered cap in
                push ~a ~b ~halls ~member:(set_of halls) ~caps_ab ~y ~lower:true y.s_var
                  (b + 1)
              else if n = cap then
                let member = set_of ordered in
                List.iter
                  (fun y ->
                    if not (member y) then
                      if a <= y.s_lo && y.s_lo <= b then
                        push ~a ~b ~halls:ordered ~member ~caps_ab ~y ~lower:true y.s_var
                          (b + 1)
                      else if a <= y.s_hi && y.s_hi <= b then
                        push ~a ~b ~halls:ordered ~member ~caps_ab ~y ~lower:false y.s_var
                          (a - 1))
                  snaps)
        his)
    los;
  !moved

let rec loop t store = if pass t store then loop t store

let propagate t store =
  t.log.failed <- None;
  try
    loop t store;
    Propagator.Fixpoint
  with Found c -> Propagator.Conflict c
