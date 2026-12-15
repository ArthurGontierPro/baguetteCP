(* int_lin_le: sum_i a_i * x_i <= c, over integer variables with possibly negative
   coefficients.

   Consistency level: BOUNDS (docs/SPEC.md 3.2). This propagator only ever reads and
   writes lo/hi; it never punches a hole. It is the reference propagator (docs/ROADMAP.md
   M1-T7a) - every later propagator in prop/ copies this shape, so the structure below
   (compute once, explain lazily, one pass to fixpoint) is deliberate.

   Algorithm (textbook bounds propagation for a linear inequality):

     slack = c - sum_i min(a_i * x_i)
       where min(a_i * x_i) = a_i * lo(x_i)  if a_i >= 0
                             = a_i * hi(x_i)  if a_i <  0

     - slack < 0            : no assignment in the current box satisfies the
                               constraint -> Conflict.
     - otherwise, for each i with a_i <> 0:
         max_i = min(a_i * x_i) + slack        (* largest value a_i*x_i may take *)
         a_i > 0 :  x_i <= floor(max_i / a_i)  -> tighten hi(x_i)
         a_i < 0 :  x_i >= ceil (max_i / a_i)  -> tighten lo(x_i)

   [slack] is computed once from the pre-propagation bounds, and every push above reads
   only the *other* variables' minima, which do not change as a result of tightening
   [x_i] itself (tightening hi(x_i) never moves lo(x_i), and vice versa for a_i < 0). So a
   single pass over all terms already reaches the bounds-consistent fixpoint; there is no
   need to loop back over the terms already visited. That is what makes [propagate]
   idempotent at the interface (I-P2) after just one pass: calling it again recomputes the
   same slack (now possibly larger, since a variable may have been tightened) and finds
   nothing left to push. [Propagator.pack]'s idempotence claim cites this paragraph.

   Declared bounds: a bound fact is stated in the order encoding's own currency, as a
   chain of order literals, x = lo_decl + sum_{v=lo_decl+1}^{hi_decl} [x >= v] (D-0010),
   which needs the variable's *declared* domain, not just its current one. [make]
   therefore reads each variable's domain out of the store at construction time and
   freezes it into [term] - this has to happen before anything (including this propagator,
   on a later call) has narrowed it.

   [make] also takes [~row_id], the id (a Baguette_proof.Writer.cid, i.e. plain [int] --
   this module has no reason to depend on [Baguette_proof.Writer] just for its type) the
   .opb already gave this instance's own row. One instance justifies against exactly one
   row (D-0011), and that row is posted to the encoding before any propagator ever runs,
   so the id is available at construction time. Passing it in beats resolving it later
   through an ambient [Justify.ctx], which named whichever row happened to be current and
   so justified some prunings against the wrong row (the trap D-0013 hit; see
   [Explanation.Model_row]'s comment in lib/core/explanation.ml).

   The id is REQUIRED: no caller can omit it and no explanation constructor can mean "the
   current row", so a [Justify.ctx] has no ambient row at all. A test that has no real
   row and does not care which one it names passes a made-up id and says so. (Until
   M1-T31 it was optional and the fallback was the [Explanation.Trivial] constructor,
   deleted with it by D-0037.)

   ---------------------------------------------------------------------------
   Proof step this justifies -- docs/DECISIONS.md D-0013, "weaken, divide, add"
   ---------------------------------------------------------------------------

   For a pruning that tightens variable [j] (all other terms i <> j untouched), the
   explanation is

     Combine (Term (1, Model_row row_id) :: [ other_i's summand | i <> j, a_i <> 0 ],
              abs a_j)

   where each other term i contributes one summand, an [Explanation.Linear_term]: the
   snapshot of what the row read for that term, which lib/core/justify.ml renders. For the
   order encoding the rendering is one of two (D-0132 moved it there, byte for byte):
     - if [x_i]'s current bound *relevant to this row* (lo if a_i >= 0, hi if a_i < 0)
       is still its *declared* one, the full declared-width axiom chain
       [Order_reason.weaken_declared] builds, scaled by [a_i]. An axiom cannot assert a
       bound (D-0009: a bound fact in a [pol] needs a constraint id, not a literal), but
       weakening one away needs no assertion: it is sound whatever [x_i] turns out to be.
     - otherwise [x_i]'s current bound was itself established by an earlier trail
       entry (bounds only ever tighten, so if it is not declared, something set it):
       [Term (abs a_i, that entry's explanation)] -- cite it, do not re-derive it.
       [lo_rests_on]/[hi_rests_on] below locate it, in O(1), out of [Store.lo_support].
   For the bits encoding, [Justify] cites the term's bridge or bound line instead.

   The second bullet hides a premise: *the cited entry's explanation establishes the
   entry's recorded bound*. It does not when [Domain.settle] walked that bound past a
   hole (see [Store.settled_over_lo]), because the hole is a disequality's doing and the
   row's own derivation says nothing about it (M1-T44 found it). Those entries therefore
   cite the hole's reason as well, which is what makes the dependency list honest. Since
   a hole's reason is a [Clause], the derivation is then no longer purely numeric, and
   [Search.rests_on_a_clause] routes a root conflict to the empty clause instead of
   citing a chain that cannot close (D-0022: a root conflict is its own contradiction
   only if its derivation is numeric).

   Dividing the sum by [abs a_j] is D-0013 step 4 (and the "one division"
   docs/PROOF-FORMAT.md section 4 promises): [j]'s own terms are the only ones left
   with a nonzero coefficient after every other term cancels (each [Weaken] cancels
   its row contribution to a constant, D-0009; each cited [Term] is, by this same
   construction applied recursively, already a unit-coefficient statement purely
   about its own variable's full declared-range literals, and the [abs a_i] scaling
   here makes it cancel [row_id]'s own coefficient for that variable exactly the same
   way a [Weaken] does), so dividing by [abs a_j] reduces [j]'s own coefficient to a
   unit one directly -- see [Order_reason.weaken_declared]'s header for why the
   *polarity* half of this ("which literal cancels") depends only on the sign of the
   row's own coefficient, and D-0013 (docs/DECISIONS.md) for the worked example this
   whole shape is checked against.

   A [Conflict] from this row's own slack (slack < 0, no term excluded) is the same
   shape, over every term, with divisor 1 -- there is no variable left to solve for,
   just a direct numeric contradiction (D-0013 step 5's "0 >= positive", generalised
   past two terms).

   A [Conflict] from [Store.set_hi]/[set_lo] (the new bound this row computed
   contradicts a bound some *other* propagator instance already established -- the
   cross-row case D-0013's own worked example exercises, its final two steps) combines
   this row's own new-bound derivation with whatever explanation currently holds the
   *opposite* bound on the same variable, added, divisor 1 -- D-0013 step 5, "two
   opposite bounds on the same variable, added".

   ---------------------------------------------------------------------------
   Arithmetic (roadmap M1-T23)
   ---------------------------------------------------------------------------

   Every product, sum, difference and division below goes through [Checked]
   (lib/core/checked.ml), which raises [Checked.Overflow] rather than wrapping. Read
   that module's header before changing any of it: this is not defensive decoration,
   it is the fix for the one soundness gap M1 found. A wrapped [a_i * lo_i] here does
   not merely prune wrongly -- [Encoding.linear_terms_int_lin_le] folds the *same*
   product into the .opb row's constant, so the corrupted row and the corrupted slack
   agree and veripb accepts a refutation of a model nobody wrote.

   Nothing on this path can raise for a model the CLI accepted:
   lib/flatzinc/compile.ml caps every declared bound and every row's magnitude
   |c| + sum_i |a_i| * max(|lo_i|, |hi_i|) at [Checked.limit], which leaves a factor
   of 16/9 over the largest intermediate anything computes from the row. The raise is
   for callers that build a [Linear.t] directly, which is what every unit test does.

   M20-pernode-T3 (D-0212): the check is made ONCE PER ROW, at [make], and a run of a row
   that passed it uses plain [+], [*] and [Checked.floordiv_plain]/[ceildiv_plain]. The
   checked operations were 51 % of this module's samples on mknap, 37 % of the node
   (D-0207 section 5 item 4). The rule, stated where it is used:

     PRECONDITION (checked in [make], the field [arith]). Over the frozen bounds
       [decl_lo_i, decl_hi_i] of the terms, with B_i = max(|decl_lo_i|, |decl_hi_i|),
         M = |rhs| + sum_i |a_i| * B_i  <=  Checked.limit = max_int / 16
       computed in checked arithmetic ([Checked.row_fits]; a sum that itself overflows
       fails it).

     PREMISE (not checked per run, asserted under BAGUETTE_DEBUG). At every run, every
       term's live [lo, hi] lies inside its frozen [decl_lo, decl_hi]. It holds because
       [make] freezes the store's domain as it is when the row is built, which is before
       search (every caller builds its rows in lib/flatzinc/compile.ml or in a test), a
       store write only narrows (I-D3, asserted by [Store.apply]) and a failed write is
       not stored (I-D1), and a backtrack restores a state that came after [make]
       (I-T1: no backtrack goes below the level [make] ran at, level 0).

     PROOF that no value of a run leaves [-2M, 2M], hence none wraps (2M <= max_int / 8):
       - [term_min]: a_i * v with v = lo or hi inside [decl_lo_i, decl_hi_i], so
         |a_i * v| <= |a_i| * B_i <= M.
       - every partial sum of the minima: at most sum_i |a_i| * B_i <= M in magnitude,
         whatever the order (each summand is bounded by its own share).
       - slack = rhs - total_min: |slack| <= |rhs| + sum_i |a_i| * B_i = M.
       - max_term = min_i + slack: <= 2M in magnitude.
       - the divisions run on a term that is not fixed (fixed terms are skipped before
         them) and has a_i <> 0 (zero terms are skipped by the walk), so the divisor is
         not 0, and the dividend max_term is not min_int; the quotient is at most
         |max_term| <= 2M, and its rounding correction (only when |a_i| >= 2) keeps it so.
       - the divisor of the justification, -a_i, is taken on the pruning path only and
         stays checked; a coefficient past [limit] is only possible on a term with
         B_i = 0, which is fixed and never reaches it.
     Two's complement [+] and [*] are exact when the true result is representable, so on
     such a row every plain result EQUALS the checked one, which is why the artefacts are
     byte-identical (D-0212 section 4).

   A row that fails the precondition keeps every operation checked ([Checked_each]),
   exactly as before D-0212, and still raises [Checked.Overflow] rather than wraps.
   Under BAGUETTE_DEBUG a row that passed runs [Audited]: every operation is computed
   checked AND plain, a disagreement or an [Overflow] fails as an invariant violation
   naming D-0212, and the PREMISE is asserted at the top of every run. The
   precondition is the only thing that selects the plain path, and the debug pass is
   the only thing that checks the premise at run time: a new caller that builds a row
   in the middle of search would break the premise, and must build it [Checked_each]
   or freeze the ENCODING's declared bounds, as lib/core/learned.ml's header describes.

   ---------------------------------------------------------------------------
   Cost of a run (M16-file-review-T2, D-0190)
   ---------------------------------------------------------------------------

   A run is O(n) in the terms: one walk for the minima, one for their sum, one for the
   prunings, each a loop over [t.arr] (the terms as an array, which the snapshots walk
   too since D-0273), with no closure built unless something prunes. A FIXED term is
   skipped by the pruning walk before its divisions, because it cannot move ([prune_term]
   has the argument). A pruning costs O(1) eagerly: its reason and justification are
   materialised later, O(n) each, from a [Store.history] taken at the push (D-0124, see
   [justified_at]). Integers are compared with [Int.max],
   [Int.min] and [Int.compare] here and in every module of prop/ that copies this shape:
   the polymorphic [Stdlib.max] and [compare] reach [compare_val] through a C call, even
   on two ints. *)

module Lit = Baguette_proof.Lit

(* One term of the sum: coefficient (may be negative or zero; zero terms are inert and
   never generate a bound or appear in an explanation), the variable it multiplies, and
   the variable's *declared* domain, frozen at [make] time (D-0010: the offset an
   explanation needs is the declared bound, which the store no longer holds once this or
   any other propagator has narrowed the domain). *)
type term = { coeff : int; x : Var.t; decl_lo : int; decl_hi : int }

(* [terms] and [arr] are the same terms in the same order: the list is what the snapshots
   and the reasons walk (by position, [~exclude]), the array is what a run walks
   (M16-file-review-T2, D-0190: a run used to be [List.length] and two [List.iteri], a
   closure call per term on the hottest loop of a linear-heavy model). [make] builds both
   and nothing else builds a [t]. *)
type t = {
  arr : term array;
  rhs : int;
  row_id : int;
  arith : arith;
  mutable cites_for : Store.t -> string -> bool;
      (* the [cites_unread] predicate [cites_read] was last computed under (D-0390) *)
  mutable cites_read : bool;
      (* whether the renderer of this row's prunings reads the reasons a term's bound rests
         on, as of [cites_for]; see [cites_unread] *)
}

(* How a run of this row does its arithmetic (D-0212, the header's "Arithmetic"). Chosen
   once, at [make], and never changed. [Plain]: the row passed the precondition, every
   operation of a run is the native one. [Checked_each]: it did not, every operation goes
   through [Checked] as before D-0212. [Audited]: it passed and BAGUETTE_DEBUG is on, every
   operation is made both ways and they must agree. *)
and arith = Plain | Checked_each | Audited

(* SCRATCH for [propagate], one slot per term, where a run keeps each term's minimum while
   it walks the row. It is ONE array for every row, grown to the longest, not one per row:
   `int_times` posts a guarded row per value of its case variable, and a per-row array
   raised smelt_2's memory by 15 % before node 1. Sharing it is safe because it carries
   nothing between runs (every run writes every slot it reads before reading it) and two
   runs never overlap: a run calls nothing that runs a propagator ([Store] mutators only
   record, the engine wakes after the run), and the solver runs one propagator at a time
   on one domain. It spares a run the two lists it used to allocate (item E7 of D-0142,
   M11-complexity-T3). *)
let mins_scratch = ref [||]

let mins_for n =
  if Array.length !mins_scratch < n then
    mins_scratch := Array.make (Int.max n (2 * Array.length !mins_scratch)) 0;
  !mins_scratch

let name = "int_lin_le"
let consistency = Propagator.Bounds

(* [row_id] is required (M1-T31; see the module header). Every [Combine] this instance
   builds is based on [Model_row row_id], so an instance without one could not name its
   own base -- and the old answer to that, [Explanation.trivial], named whichever row
   happened to be ambient in the [Justify.ctx] doing the rendering. *)
(* TERM SHARING (D-0276, M21-memory-T3). A [term] is immutable and nothing compares two
   by address, so rows that hold the same coefficient on the same variable over the same
   declared domain may hold ONE record. [with_shared_terms f] runs [f] with a table that
   [make] consults, and drops it when [f] returns: lib/flatzinc/compile.ml wraps the
   posting of one int_times / int_div / int_abs in it, whose case split repeats `z` (or
   `x` for int_div) on one coefficient in every row and the case variable on one
   coefficient in every guard (5 words a record, 40 to 60 words a value of the case
   variable). The rows, their order and every run are those of the unshared form; only
   the heap changes. Outside [with_shared_terms] the table is absent and [make] builds a
   fresh record per term, as before. *)
let term_share : (int * Var.t * int * int, term) Hashtbl.t option ref = ref None

(* ------------------------------------------- whose cited reasons are read (D-0390)

   A term's snapshot carries [cited], the derivations its bound rests on: the entry that
   moved it and one removal derivation per hole its settle walked over ([Store.lo_reasons_at],
   [Store.reasons_under]). Only the ORDER rendering of a [Linear_term] reads that list
   (lib/core/justify.ml, [emit_summand]: one [Term] per cited derivation). A row with a term on
   the bits encoding is rendered by the BITS arm ([Justify.emit_bits_pruning], chosen by
   lib/core/trace.ml for every pruning and conflict of such a row), which reads a term's
   coefficient, name, declared bounds and value and never its [cited]. Building the list for
   it anyway was 50 to 65 % of an `is` proof run (D-0384 section 7 item 2): an element result
   declared 0..16384 over a handful of values settles over thousands of holes, each a binary
   search and a removal derivation, and the hash-consing then hashed and compared the lists.

   THE RULE. [cites_unread store name] says that the renderer reads no cited derivation of a
   row of [store] naming [name]. lib/core/justify.ml installs it when it is created, unless
   the switch below says [all] ([Justify.create]: the bits encoding's variables, for the
   store of its own model and no other, [Store.last_created_names]), so the knowledge of
   which rendering reads what stays with the renderer and nothing here names a
   representation (D-0130 section 3.1). A row with any term it answers [true] for snapshots
   its terms with [cited = []]; every other row, and every row while nothing is installed
   (`--no-proof`, the unit tests that build no [Justify.ctx]), is as before. The answer is
   per row and computed once per installed predicate ([cites_read]).

   Why it is sound, and why no byte moves: on the bits arm a term with [cited = []] renders
   exactly as one with a list (the fact's literal, [Explanation.lt_lit], and the declared
   width), the reason half ([fact_at]) never read [cited], and the bits arm memoises no node,
   so two snapshots that now hash-cons to one node still each write their own line. The one
   reader that would render such a row on the ORDER arm is a citation of its entry from an
   order-arm derivation, and that already refuses a bits term ([Justify.emit]'s
   "is on the bits encoding"); D-0390 measured the suite and the `is` proofs byte for byte. *)
let no_hook : Store.t -> string -> bool = fun _ _ -> false
let cites_unread : (Store.t -> string -> bool) ref = ref no_hook
let set_cites_unread f = cites_unread := f

(* The switch, BAGUETTE_CITES=read|all (D-0390), [read] BY DEFAULT since D-0390's third round
   (instruction counts at equal nodes: 0.43 of main's on the `is` family, 0.94 on 25 fresh
   controls, none above 1.009, the same bytes everywhere): [Justify.create] installs its
   predicate; [all] installs none, and every row builds its cited lists, the behaviour before
   D-0390. A reference and not a constant so that test_justify.ml can run one model both
   ways; nothing else writes it. *)
let cites_read_only =
  ref (match Sys.getenv_opt "BAGUETTE_CITES" with Some "all" -> false | _ -> true)

(* How many term snapshots were taken without their cited derivations ([cites = false]): read
   by test_justify.ml to tell the switch's two runs apart where their bytes are equal. One
   increment per snapshot of a row whose renderer reads none. *)
let uncited_snapshots = ref 0

let with_shared_terms f =
  let saved = !term_share in
  term_share := Some (Hashtbl.create 64);
  Fun.protect ~finally:(fun () -> term_share := saved) f

let make ~row_id store raw_terms rhs =
  let terms =
    List.map
      (fun (coeff, x) ->
        let d = Store.get store x in
        let decl_lo = Domain.lo d and decl_hi = Domain.hi d in
        match !term_share with
        | None -> { coeff; x; decl_lo; decl_hi }
        | Some h -> (
            let k = (coeff, x, decl_lo, decl_hi) in
            match Hashtbl.find_opt h k with
            | Some tm -> tm
            | None ->
                let tm = { coeff; x; decl_lo; decl_hi } in
                Hashtbl.add h k tm;
                tm))
      raw_terms
  in
  let in_range =
    Checked.row_fits (List.map (fun tm -> (tm.coeff, tm.decl_lo, tm.decl_hi)) terms) rhs
  in
  let arith =
    if not in_range then Checked_each else if Debug.enabled then Audited else Plain
  in
  (* D-0397: the row as a hint candidate of the trace lines that rest on it *)
  let arr = Array.of_list terms in
  (* D-0397: the row as a hint candidate, built from the instance's own array when a line
     asks (a closure over [terms] kept the list alive: 3 words a term on every row) *)
  if Rup_hints.on () then
    Rup_hints.register_row row_id (fun () ->
        ( Array.fold_right
            (fun tm acc ->
              if tm.coeff = 0 then acc else (tm.coeff, Store.name store tm.x) :: acc)
            arr [],
          rhs ));
  {
    arr;
    rhs;
    row_id;
    arith;
    cites_for = no_hook;
    cites_read = true;
  }

(* Whether the renderer reads this row's cited derivations ([cites_unread] above), computed
   once per installed predicate: one name lookup per term, then a field read per pruning. *)
let cites_read t store =
  let hook = !cites_unread in
  if t.cites_for != hook then (
    t.cites_for <- hook;
    t.cites_read <-
      not
        (Array.exists
           (fun tm -> tm.coeff <> 0 && hook store (Store.name store tm.x))
           t.arr));
  t.cites_read

(* The terms in row order, as a list (the tests and [Reif_lin_eq] read them so). The row
   holds them ONCE, as [arr]: it held the same records again in a list until D-0273
   (M21-memory-T3), three words per term in every row of every linear family, and
   int_times's case split and int_lin_le_reif post several rows per constraint. *)
let terms t = Array.to_list t.arr

(* Whether the row passed D-0212's precondition, i.e. runs without a check per operation
   (or, under BAGUETTE_DEBUG, audited). test_prop.ml pins the boundary on it. *)
let in_range t = match t.arith with Plain | Audited -> true | Checked_each -> false
let base_explanation t = Explanation.model_row t.row_id
let vars t = Array.to_list (Array.map (fun tm -> tm.x) t.arr)

(* ------------------------------------------------------- M2-L6: this row, as the .opb

   The row [sum a_i x_i <= rhs] rewritten over order literals, in the ">=" form
   [Propagator.pb_row] wants. The identity is the order encoding's own
   (docs/PROOF-FORMAT.md section 3):

     x_i  =  lo_i + sum_{v = lo_i+1}^{hi_i} [x_i >= v]

   so, substituting and moving the constant across,

     sum_i a_i x_i <= rhs
     sum_i a_i lo_i  +  sum_i sum_v a_i [x_i >= v]  <=  rhs
     sum_i sum_v (-a_i) [x_i >= v]  >=  (sum_i a_i lo_i) - rhs

   which is what is returned. Negative coefficients are left as they are: normalising
   them is [Learned.make]'s job and doing it in two places is how the two forms drift
   apart.

   [decl_lo]/[decl_hi] and NOT the live domain -- that is the whole of this function's
   correctness. The .opb contains the ladder of the DECLARED domain; a row built from
   narrowed bounds would be a different constraint from the one [row_id] names, and every
   [pol] citing it would derive something the checker never agreed to. The store is read
   for [Store.name] only, which does not move. See [Propagator.pb_row].

   A term with [a_i = 0] contributes nothing at all, and a singleton declared domain has
   no rungs and contributes only its constant -- both exactly as
   [Encoding.linear_terms_int_lin_le] does it, because these two must agree literally or
   [row_id] names a row this function cannot reproduce. test_learn.ml pins that agreement
   on every model row the suite compiles.

   [?bits_n] (M8-bits-encoding, D-0153): a term whose variable is on the BITS encoding
   ([bits_n name = Some n]) is spelled as the .opb spells it, [a * 2^i] on [x_bit_i] for
   [i < n], with the same [a * lo] folded into the constant -- the bits are the offset from
   the declared low (D-0130 section 4), so the fold is the order term's. Without it (the
   default, every term [None]) the row is the order expansion, character for character
   what it was. lib/flatzinc/compile.ml passes it for a row with a bits term, which until
   D-0153 it packed with no PB row at all; lib/core/pb_analysis.ml instantiates the bits
   blocks before it resolves anything (lib/core/ladder.ml, "The bits arm"). *)
let pb_row ?(bits_n = fun _ -> None) store (t : t) : Propagator.pb_row =
  (* The blocks are gathered reversed and flattened once (D-0153): the [acc @ block] this
     was is quadratic in the row's length, and a mixed Challenge row is offered now. The
     list is the same, term for term. *)
  let blocks, const =
    Array.fold_left
      (fun (acc, const) tm ->
        if tm.coeff = 0 then (acc, const)
        else
          let name = Store.name store tm.x in
          let block =
            match bits_n name with
            | Some n ->
                List.init n (fun i -> (Checked.mul (-tm.coeff) (1 lsl i), Lit.bit name i))
            | None ->
                List.init
                  (Int.max 0 (tm.decl_hi - tm.decl_lo))
                  (fun i -> (-tm.coeff, Lit.ge name (tm.decl_lo + 1 + i)))
          in
          (block :: acc, Checked.add const (Checked.mul tm.coeff tm.decl_lo)))
      ([], 0) t.arr
  in
  let terms = List.concat (List.rev blocks) in
  {
    Propagator.r_terms = terms;
    r_degree = Checked.sub const t.rhs;
    r_cid = t.row_id;
    r_base = None;
  }

(* -------------------------------------------------------------- integer division *)

(* [Stdlib.(/)] truncates toward zero, which is the wrong rounding for a negative
   dividend or divisor: bounds propagation needs floor/ceil of the exact rational
   quotient regardless of sign. [b] is never zero here (callers only apply these to
   nonzero coefficients).

   Both are now [Checked]'s, re-exported under their old names because test_prop.ml
   asserts a pushed bound against [Linear.floordiv]/[Linear.ceildiv] by name. The
   rounding is character for character the rounding this module used to do inline;
   what [Checked] adds is the guard on min_int / -1, the one division whose quotient
   does not fit. [Checked.ceildiv] also stops routing through [-(floordiv (-a) b)],
   which was a second place a native int could wrap -- [-a] has no answer for
   a = min_int -- and answers the case split directly instead. *)
let floordiv = Checked.floordiv
let ceildiv = Checked.ceildiv

(* ------------------------------------------------------------------- min/max terms *)

(* The smallest value [a * x] can currently take, given [x]'s domain. The product is
   checked: wrapping it is the M1-T23 gap, and it wraps into the .opb row as well as
   into the slack (see the module header). *)
let term_min store (tm : term) =
  let d = Store.get store tm.x in
  if tm.coeff >= 0 then Checked.mul tm.coeff (Domain.lo d)
  else Checked.mul tm.coeff (Domain.hi d)

(* ------------------------------------------------- a run's arithmetic (D-0212)

   The four operations a run makes, in the row's [arith] mode. [Plain] is the native
   operator, which the header's PROOF shows exact on a row that passed the precondition;
   [Checked_each] is [Checked]'s; [Audited] is both, compared. The [match] is one test on
   an immediate and is inlined (release builds without -opaque); the audited arm is a
   call, out of line, because only a debug run takes it. [term_min] above stays the
   checked specification: test_prop.ml's [Ref_linear] runs it against [propagate]. *)
let audit_failed op a b why =
  failwith
    (Printf.sprintf
       "invariant violated: D-0212: %d %s %d in a row that passed the precondition: %s" a
       op b why)

let audited op checked plain a b =
  match checked a b with
  | v -> if v <> plain a b then audit_failed op a b "plain and checked disagree" else v
  | exception Checked.Overflow why -> audit_failed op a b why

(* One out-of-line function per audited operation, so that the arms below hold a plain
   call and nothing that builds a closure: ocamlopt's non-flambda inliner refuses a body
   that defines a function, and [( + )] passed as a value is one. *)
let audited_add a b = audited "+" Checked.add ( + ) a b
let audited_sub a b = audited "-" Checked.sub ( - ) a b
let audited_mul a b = audited "*" Checked.mul ( * ) a b
let audited_fdiv a b = audited "floordiv" Checked.floordiv Checked.floordiv_plain a b
let audited_cdiv a b = audited "ceildiv" Checked.ceildiv Checked.ceildiv_plain a b

let[@inline] add m a b =
  match m with
  | Plain -> a + b
  | Checked_each -> Checked.add a b
  | Audited -> audited_add a b

let[@inline] sub m a b =
  match m with
  | Plain -> a - b
  | Checked_each -> Checked.sub a b
  | Audited -> audited_sub a b

let[@inline] mul m a b =
  match m with
  | Plain -> a * b
  | Checked_each -> Checked.mul a b
  | Audited -> audited_mul a b

let[@inline] fdiv m a b =
  match m with
  | Plain -> Checked.floordiv_plain a b
  | Checked_each -> Checked.floordiv a b
  | Audited -> audited_fdiv a b

let[@inline] cdiv m a b =
  match m with
  | Plain -> Checked.ceildiv_plain a b
  | Checked_each -> Checked.ceildiv a b
  | Audited -> audited_cdiv a b

(* [term_min] in the row's mode: the same product, the same bound read. *)
let[@inline] term_min_in m store (tm : term) =
  let d = Store.get store tm.x in
  if tm.coeff >= 0 then mul m tm.coeff (Domain.lo d) else mul m tm.coeff (Domain.hi d)

(* The PREMISE of the header's proof, asserted at the top of every [Audited] run. *)
let inside_frozen_bounds t store =
  Array.for_all
    (fun tm ->
      let d = Store.get store tm.x in
      Domain.lo d >= tm.decl_lo && Domain.hi d <= tm.decl_hi)
    t.arr

(* ------------------------------------------- what holds an earlier bound up *)

(* "What established [x]'s current lower bound?", asked of the store, guarded by *this
   instance's own frozen declared bound*.

   [[]] means "still the declared bound, so weaken the term away" (an axiom cannot assert
   a bound but it can weaken one away, D-0009). Anything else is the derivation to cite,
   plus one per hole its settle walked over (M1-T44, and I-X9: an explanation justifies
   the bound as recorded on the trail).

   [Store.lo_support] answers in O(1) from an array [Store.apply] maintains, and
   [Store.check_invariants] asserts that array against the trail; [Store.lo_support]'s own
   header carries the equivalence argument. Before M2-T8 (D-0026) this was
   [find_lo_reason]/[find_hi_reason], a downward trail scan per term per pruning.

   The guard stays HERE and not in [Store], because it is about the propagator and not
   about the store: [decl_lo] is what this instance froze at [make] time, which is not the
   bound the store was created with when a unit test narrows a variable before building
   the propagator. Dropping the guard would make such a test cite an entry where the old
   code weakened, so it is behaviour and not decoration.

   A hole the variable was DECLARED with (a test's [Domain_helper.of_list]) has no trail
   entry to cite. What happens then is stated once, in [Store.remover]'s header, with the
   gate that keeps it out of the CLI (lib/flatzinc/compile.ml gives a set domain its hull
   and one [Ne] per hole). Do not add a hedge for it here; M1-T63 removed this module's
   copy. *)
let lo_rests_on store v ~decl_lo =
  if Domain.lo (Store.get store v) <= decl_lo then [] else Store.lo_reasons store v

let hi_rests_on store v ~decl_hi =
  if Domain.hi (Store.get store v) >= decl_hi then [] else Store.hi_reasons store v

(* ------------------------------------------------------ per-term snapshot *)

(* What one term of the row contributes to the pruning, decided *now* (D-0013: declared
   vs. derived) but with the expensive parts -- the [Lit.t] chain, the [Lit.t] of the
   fact, forcing a cited explanation -- left until someone actually asks
   (docs/ARCHITECTURE.md, "Deferred explanations"). Snapshotting the *decision* eagerly,
   not just cheap ints, matters here specifically because which trail entry witnesses a
   bound can change, or vanish on a backtrack, between now and whenever this is finally
   rendered: the snapshot pins down *this* row's own reason to cite, not whatever happens
   to be current later (I-X6).

   One record:

     - [value] is the bound relevant to this term's sign -- lo for [coeff >= 0], hi for
       [coeff < 0], D-0013's own case split, the same one [term_min] makes -- as it stood
       at the moment of the pruning. For a term still at its declared bound it *is* the
       declared bound, and [Reason.lits] then materialises no literal for it, because at
       the declared bound the order encoding's statement is the constant true
       (docs/PROOF-FORMAT.md section 3).
     - [cited] is the derivations to cite, or [[]] for "weaken this term away instead".
       It is empty in three cases: the bound is declared; the bound rests on a search
       *decision*, which has no constraint id and never will (D-0037: a decision is an
       assumption, not a model row), so the honest rendering is to weaken it away and let
       the branch's trace line carry the decision's literal (D-0018); or the bookkeeping
       found nothing, which should be unreachable and weakens rather than guesses.

   It is one record and not one constructor per case because the cases render
   identically into the justification and differ only in whether the reason's fact has
   a literal, which [value] against the declared bound already says. Two constructors
   that must render alike in one place and differently in another are two chances to get
   the pairing wrong, and the pairing of reason and justification is what D-0026 makes
   structural. (M1-T50 had three constructors, [Snap_weaken], [Snap_assume] and a
   fallback.) *)
type source_snap = {
  coeff : int;
  name : string;
  decl_lo : int;
  decl_hi : int;
  value : int;
  cited : Explanation.t list;
}

(* Is any reason this bound rests on a search decision?

   Matched WITHOUT forcing, deliberately. [Explanation.force] on a [Deferred] runs a
   propagator's thunk, and this predicate is consulted once per term per pruning at
   *snapshot* time -- forcing here would make every explanation eager and undo
   docs/ARCHITECTURE.md's "Deferred explanations" wholesale. It costs nothing to skip:
   [Explanation.decision] is the only producer of a [Decision] and search.ml pushes it
   directly, so a decision never arrives wrapped in a thunk. A [Deferred] that forced
   to one would be a propagator claiming to have derived an assumption, which is a
   different bug from this one.

   The whole list, not just the head: a hole's reason (M1-T44) is cited at the same
   scale as the bound itself, so if any of them is uncitable the term cannot be cited
   at all and the honest move is to weaken the lot away. Holes come from
   [Store.remove] and a decision never removes a value, so this is a guard on the
   invariant rather than a case anything reaches today. *)
let rests_on_a_decision reasons =
  List.exists (function Explanation.Decision _ -> true | _ -> false) reasons

(* [None] only for a zero coefficient (an absent term, contributing nothing).

   It reads a [Store.history], not the store (D-0124, M7-T27 (a)). A history is the trail
   cut at one position, and [Store.lo_at]/[lo_reasons_at] answer for that cut exactly
   what [Domain.lo (Store.get store x)]/[Store.lo_reasons] answer live when the cut is
   now -- so this is the same snapshot as before, with the moment it describes carried
   as a value instead of baked into a record per term. That is what lets
   [justified_at] below build the snapshot on demand: the history cannot change
   underneath it (I-T1, and [Store.check_history] refuses to read one that has been
   unwound), so a snapshot taken when the reason is finally asked for is the snapshot
   that would have been taken at the push. *)
(* The [value] a snapshot of [tm] carries, as of [h]: the bound relevant to the term's
   sign, clamped at the declared one -- a bound still at or outside its declared value
   IS the declared value here, which is what makes [Reason.lits] materialise no literal
   for it. ONE function for both halves (D-0026): [snapshot_at] stores it, [fact_at]
   states it, and neither recomputes the case split. No allocation. *)
let value_at (h : Store.history) (tm : term) =
  if tm.coeff >= 0 then Int.max (Store.lo_at h tm.x) tm.decl_lo
  else Int.min (Store.hi_at h tm.x) tm.decl_hi

let snapshot_at ?(cites = true) (h : Store.history) (tm : term) : source_snap option =
  if tm.coeff = 0 then None
  else
    (* A bound that rests on a decision keeps its [value] and drops its [cited] -- the
       pruning does depend on the decision, so dropping the fact would make the trace
       line an unconditional claim. [int_ne] shipped exactly that failure between M1-T9
       and M1-T17 (I-P5: every bound move carries the facts its trace line negates, now
       part of I-P4). *)
    let citable rests = if rests_on_a_decision rests then [] else rests in
    let value = value_at h tm in
    let cited =
      if not cites then (
        (* D-0390: the renderer reads none ([cites_unread]) *)
        incr uncited_snapshots;
        [])
      else if tm.coeff >= 0 then
        if value <= tm.decl_lo then [] else citable (Store.lo_reasons_at h tm.x)
      else if value >= tm.decl_hi then []
      else citable (Store.hi_reasons_at h tm.x)
    in
    Some
      {
        coeff = tm.coeff;
        name = Store.history_name h tm.x;
        decl_lo = tm.decl_lo;
        decl_hi = tm.decl_hi;
        value;
        cited;
      }

(* The reason half's fact for [tm], as of [h], WITHOUT the snapshot record and without
   the reasons lookup that only the justification half needs: [fact_of_snap (snapshot_at
   h tm)] by definition (same [value_at], same name, same declared bounds), at a third of
   the allocation. Measured to matter: conflict analysis re-materialises the reason of
   every root-level Linear entry at every conflict (D-0124, "what it does not decide"),
   526 M facts in 300 s on pattern-set-mining, and the trace asks once more per entry. *)
let fact_at (h : Store.history) (tm : term) =
  Reason.bound_for_coeff ~coeff:tm.coeff ~name:(Store.history_name h tm.x)
    ~decl_lo:tm.decl_lo ~decl_hi:tm.decl_hi (value_at h tm)

(* The live store, as the history of this moment. What every caller before D-0124
   read; now the eager form, used for a conflict (whose reason is consumed where it is
   raised, so deferring it would buy nothing) and by test_matrix.ml's probe. *)
let snapshot_source store (tm : term) = snapshot_at (Store.history store) tm

(* --------------------------------------- the two halves, from one snapshot *)

(* The reason half (D-0026 splits a pruning into a reason, which facts, and a
   justification, how the checker is convinced): the bound this term contributes to
   "these facts imply that bound". Declarative data -- no literal is built here, and none
   can be, because [Reason.bound_for_coeff] takes ints and a name. [Reason.lits] is where
   it becomes a literal, and where a term still at its declared bound drops out. *)
let fact_of_snap s =
  Reason.bound_for_coeff ~coeff:s.coeff ~name:s.name ~decl_lo:s.decl_lo ~decl_hi:s.decl_hi
    s.value

(* D-0026's justification half: what this term contributes to the [Combine].

   [cited = []] weakens the term out of the row with the full declared-width axiom chain
   [Order_reason.weaken_declared] builds, scaled by [coeff]. Otherwise one [Term] per
   cited reason, all at [abs coeff] -- the scale at which the bound itself enters, since
   each hole is a fact about the same variable's same chain. Those extra terms do not
   cancel the row's coefficient the way the bound's own chain-sum does, so the [Combine]
   is no longer the self-contained numeric chain D-0013 describes; it is still a sound
   [pol] (a [pol] derives whatever it derives), and the reason it may stop closing on its
   own is precisely D-0022's (see the header), which is why [Search.rests_on_a_clause] --
   reading exactly these summands -- then routes the conflict to its empty-clause close
   instead of citing the chain. D-0022 settled the same trade the other way round for a
   clause folded in as a bound, and for the same reason: weakening it away would erase the
   signal and still not close. *)
(* The term goes into the [Combine] as the snapshot itself, [Explanation.Linear_term],
   and the two renderings above -- the axiom chain [Order_reason.weaken_declared] builds
   for [cited = []], one [Term] at [abs coeff] per cited explanation otherwise -- are
   lib/core/justify.ml's [emit_summand], byte for byte for the order encoding (D-0132
   section 2.4, M8-bits-encoding-T2). Nothing here knows which encoding carries
   [s.name]: no propagator may spell a representation, which is D-0130 section 3.1's
   substrate contract made a type. *)
let summands_of_snap s =
  [
    Explanation.linear_term ~coeff:s.coeff ~name:s.name ~decl_lo:s.decl_lo
      ~decl_hi:s.decl_hi ~value:s.value s.cited;
  ]

(* All terms except the one at [idx] (by position, not value - a variable could in
   principle appear twice, and each occurrence is excluded independently). *)
let others_except terms idx = List.filteri (fun i _ -> i <> idx) terms

(* The [Combine] that justifies tightening the term at [idx] (or, for a row-level
   conflict, justifies the row's own contradiction, when [idx] is [None] and every
   term is "other"). Cheap eagerly (the snapshot decision above); the [Lit.t] chain
   and any recursive [emit] happen only once [Justify.emit] actually forces this. *)
let row_snaps_at ?cites (h : Store.history) (terms : term array) ~exclude =
  let rec go i acc =
    if i = Array.length terms then List.rev acc
    else
      let tm = terms.(i) in
      let skip = match exclude with Some j -> j = i | None -> false in
      if skip then go (i + 1) acc
      else
        match snapshot_at ?cites h tm with
        | None -> go (i + 1) acc
        | Some s -> go (i + 1) (s :: acc)
  in
  go 0 []

let row_snaps ?cites store terms ~exclude =
  row_snaps_at ?cites (Store.history store) terms ~exclude

(* [List.map fact_of_snap (row_snaps_at h terms ~exclude)], built directly. *)
let facts_at (h : Store.history) (terms : term array) ~exclude =
  let rec go i acc =
    if i = Array.length terms then List.rev acc
    else
      let tm = terms.(i) in
      let skip = (match exclude with Some j -> j = i | None -> false) || tm.coeff = 0 in
      if skip then go (i + 1) acc else go (i + 1) (fact_at h tm :: acc)
  in
  go 0 []

(* Whether [row_snaps_at _ terms ~exclude] is empty, without building it: no other term
   with a non-zero coefficient. What [Reason.because_later]'s [~empty] is told. *)
let no_other_term (terms : term array) ~exclude =
  let rec go i =
    i = Array.length terms
    ||
    let excluded = match exclude with Some j -> j = i | None -> false in
    (excluded || terms.(i).coeff = 0) && go (i + 1)
  in
  go 0

(* Which of the three cases M1-T50 named a term is in. The constructors collapsed into
   one record (see [source_snap]), but the distinction is still a real one and
   test/unit/test_matrix.ml asserts that its scenes exercise all three, so it is a
   function rather than a shape a test has to re-derive by hand. [`Cited] implies the
   fact materialises: [cited] is non-empty only where the bound has passed its declared
   value. *)
let classify s =
  match s.cited with
  | _ :: _ -> `Cited
  | [] ->
      if Option.is_some (Reason.lit_of_fact (fact_of_snap s)) then `Assumed else `Weakened

(* -------------------------------------------- the one pairing (D-0026) *)

(* THE function that turns a snapshot list into a pruning: its reason and its
   justification, together, from one argument.

   This is D-0026's "our code already builds both -- as [facts ()] and as [expl], from one
   [row_snaps] call -- and keeps them in agreement with a comment rather than a type. The
   layering makes the split the type it already is in practice."

   What the comment used to promise was that the two [row_snaps] results at a push site
   were the same list. It was true, and it was one careless edit from being false: two
   calls at two moments would read two different trail states, which is the same trap
   [snapshot_source]'s header describes for D-0013 and the one I-X6 forbids. There is now
   nothing to keep in agreement, because there is one list, one function and one returned
   value. A reason that named a fact the justification did not use would require *this
   function* to be wrong, not a call site -- and [Store.apply]'s [check_agreement] reads
   the variable scopes back on top of that.

   The reason is built eagerly and is plain data: one fact per term, over the row's
   variable scope, with the declared ones dropping out at [Reason.lits]. The justification
   stays [Deferred]: the [Lit.t] chains and any recursive [emit] are the expensive part and
   most prunings are never asked. The thunk closes over [snaps] and [base] only -- no
   store, no live domain (I-X6).

   [~concludes] is the third half-that-is-not-a-half -- WHAT this pruning derived, as a
   [Reason.fact], carried on [Reason.justified] (D-0043, M2-L0). It is passed in rather
   than computed here because this function serves four sites and only two of them
   conclude a bound: the two pushes below conclude exactly the bound they hand
   [Store.set_hi]/[set_lo], and the two conflict paths conclude falsity, which is not a
   bound, so they pass [None] and are seen doing it. It is NOT derivable from [snaps] --
   [snaps] is what was read, the conclusion is what came out -- which is exactly why
   D-0043 puts it on [justified] and not in the reason. *)
let combine_of_snaps base snaps divisor =
  Explanation.combine
    (Explanation.term 1 base :: List.concat_map summands_of_snap snaps)
    divisor

let justified_of_snaps ~concludes base snaps divisor : Reason.justified =
  Reason.because ~concludes (List.map fact_of_snap snaps)
    (Explanation.deferred (fun () -> combine_of_snaps base snaps divisor))

(* -------------------------------------- the same pairing, materialised later (D-0124)

   THE function behind every bound push. Same two halves, same single source -- but the
   source is [snaps], a function over a [Store.history] taken at the push, and the
   per-term list exists only while one half is being rendered. What the trail retains per
   pruning is this closure: the row's own term list (shared with the instance), an index,
   a history handle. The eager alternative, one snapshot per term at every push, held
   16.9 M snapshot records and 14.9 M facts live on the trail after four nodes (D-0123,
   which found the memory wall; D-0124 built this).

   The two halves agree because they are two readings of ONE function over FROZEN
   input: [value_at] decides each term's value for both ([fact_at] states it,
   [snapshot_at] stores it beside what it cites), it is deterministic, and the history
   it reads cannot change while the pruning's entry is on the trail (I-T1;
   [Store.check_history] raises otherwise, and it is called on every materialisation,
   from whichever half). D-0026 asked for one list and one function; there is one
   function, and the list each half derives from it is the same list each time it is
   asked. [Store.check_agreement] still compares the two halves at the push under
   BAGUETTE_DEBUG, through the same materialisation.

   It takes [h] and NOT the store -- the signature is the discipline, exactly as
   [explain_cross_conflict ~opposite] below. A [Store.t] here would be one careless
   edit from a thunk that reads live state; a [Store.history] cannot answer for any
   position at or past the pruning, whatever is asked of it. *)
let justified_at ?cites ~concludes base (h : Store.history) terms ~exclude divisor :
    Reason.justified =
  let snaps () =
    Store.check_history h;
    row_snaps_at ?cites h terms ~exclude
  in
  Reason.because_later ~concludes
    ~empty:(no_other_term terms ~exclude)
    (fun () ->
      Store.check_history h;
      facts_at h terms ~exclude)
    (Explanation.deferred (fun () -> combine_of_snaps base (snaps ()) divisor))

(* D-0013 step 5: a conflict where this row's own new bound for [tm] contradicts a
   bound some *other* propagator instance already holds on the same variable -- add
   this row's own (already fully divided, unit-coefficient) derivation to whatever
   explanation currently holds the *opposite* bound, divisor 1. [new_bound_expl] is
   exactly what [Store.set_hi]/[set_lo] was just handed (the row's own derivation of
   the value that turned out to conflict); the store returns it back unchanged on
   [Conflict], so a caller could equally well reuse the value it already has instead
   of trusting the returned one, and this module does. *)
(* The *opposite* bound involved in a cross-row conflict, as a reason fact, for the one
   variable the two rows disagree about: this row pushed hi for a positive coefficient, so
   the bound it ran into is lo, and vice versa.

   Unconditional now, where it used to test the declared bound and answer [None]: the test
   moved into [Reason.lit_of_fact], where it is made once for every producer in [lib/]. It
   renders to exactly the same literal or to none at all, and the case
   [explain_cross_conflict] refuses outright is the *derivation* being declared, which is
   a different test on a different value (there is nothing to cite, as opposed to nothing
   to state). *)
let opposite_bound_fact store (tm : term) =
  let name = Store.name store tm.x in
  let d = Store.get store tm.x in
  if tm.coeff > 0 then Reason.at_least ~name ~decl:tm.decl_lo (Domain.lo d)
  else Reason.at_most ~name ~decl:tm.decl_hi (Domain.hi d)

(* The derivations the *opposite* bound rests on -- the one this row's new bound ran
   into -- read HERE, at the moment of the pruning, and handed to
   [explain_cross_conflict] below as a plain value.

   Note which bound this reads, because it is the mirror of [snapshot_source]'s: a
   positive coefficient means this row pushed [tm]'s UPPER bound, so the bound it ran
   into is the lower one. O(1) as of M2-T8 ([Store.lo_support]), so the old argument
   that a trail scan per cross-row conflict was not a hot path no longer has to be
   made. *)
let opposite_rests_on store (tm : term) =
  if tm.coeff > 0 then lo_rests_on store tm.x ~decl_lo:tm.decl_lo
  else hi_rests_on store tm.x ~decl_hi:tm.decl_hi

(* A [Deferred] thunk closes over a *snapshot* and never reads live store state
   (invariant I-X6, from D-0018). That is what lets the trace be written later, when a
   branch fails, rather than eagerly at every pruning: a reason forced late still renders
   the derivation as of the moment it was made. A thunk that looked up the opposite bound
   at FORCE time would, once the rendering is deferred past a backtrack (conflict
   analysis does that), cite a reason that no longer holds, and the symptom would be a
   rejected line somewhere else entirely. So the lookup is made at the push
   ([opposite_rests_on] above) and only building the [Combine] is deferred.

   It takes [~opposite] and NOT the store, and that signature is the enforcement: with no
   store here there is nothing live to read, which is how lib/core/reason.ml discharges
   the same obligation on the reason half. The type is needed because nothing else sees
   the mistake: measured 2026-09-17, moving the lookup back inside the thunk reddened zero
   checks across every unit binary, kept all 34 models green and left all 102 proof
   artefacts byte-identical. [test_prop.ml]'s [test_ix6_cross_conflict_snapshot] now
   forces one cross-row conflict at two moments with another row taking over the cited
   bound in between, and fires on the *derivation being wrong*, not on a crash. (M1-T13
   moved the lookup out of the thunk; this function used to call [find_lo_reason] inside
   it.)

   WHY NO MODEL COVERS THIS, measured 2026-09-17. The only route into this path is a row
   that names the same variable twice (test_matrix.ml's white-box cross-row scene:
   `2d - d <= -4`, where term 0 pushes hi and term 1 then pushes lo from the pre-push
   [mins] and crosses it). Two separate instances meeting in a third row is reported as
   that row's own slack instead. And a repeated variable cannot arrive from the CLI:
   lib/flatzinc/compile.ml's [normalise_terms] merges duplicate coefficients once, for
   both the .opb row and [Linear.make], so `int_lin_le([2,-1],[d,d],-4)` reaches this
   module as `d <= -4` and refutes through the row's own slack -- confirmed by running
   it, whose proof is a single [pol]. So this function is reachable only from a library
   caller today, which is the other half of why breaking it moved no artefact, and it is
   why a test/models/ instance cannot stand in for the unit test above. *)
(* The cross conflict's derivation is the same [Combine] every other conflict of this
   module builds -- the row, every term as a [Linear_term] -- plus the crossed term AT THE
   OPPOSITE BOUND with [cited = opposite], divisor 1. The crossed term's own coefficient
   cancels against the opposite derivation and the degree lands on [|a| (l - u) > 0]. This
   shape, rather than "the row's own derivation plus the opposite bound's, added" which
   is the same contradiction, is the one the bits arm can render, because every term is a
   bridge citation, including the crossed one (D-0132 section 2.4). The ORDER rendering of
   a cross conflict is never written: a cross conflict carries the opposite bound as a
   fact, so its [Trace.conflict_line] is a `rup` (D-0131). [opposite_value] is read at the
   push, never inside the thunk, for the reason above. *)
let explain_cross_conflict ~base ~snaps ~crossed:(tm : term) ~name ~opposite_value
    ~opposite =
  Explanation.deferred (fun () ->
      match opposite with
      | _ :: _ ->
          (* One cited derivation per reason the opposing bound rests on -- the entry
             that moved it, plus any hole its settle walked over (M1-T44,
             [Store.lo_reasons]). *)
          Explanation.combine
            ((Explanation.term 1 base :: List.concat_map summands_of_snap snaps)
            @ [
                Explanation.linear_term ~coeff:tm.coeff ~name ~decl_lo:tm.decl_lo
                  ~decl_hi:tm.decl_hi ~value:opposite_value opposite;
              ])
            1
      | [] ->
          (* The opposite bound is still declared, yet contradicts a fresh derivation
             from this row alone -- that would already have been this row's own
             slack < 0 conflict before any per-term push was attempted. Believed
             unreachable at bounds consistency (I-D2/I-D3); fail loudly rather than
             emit an explanation that does not actually derive a contradiction. *)
          invalid_arg
            "Linear.explain_cross_conflict: opposite bound is declared, not derived -- \
             this should have been caught as this row's own slack < 0 conflict")

(* ------------------------------------------------------------------------ propagate *)

(* Every push below hands [Store] ONE value carrying both halves of a pruning: the
   justification (the [pol] the checker is shown when a derivation is demanded) and the
   reason (the bound facts the trace line's clause negates, D-0018). They come from one
   [justified_at] call over one history, so they cannot drift apart, and there is no
   signature here that could carry one without the other (I-P4, D-0026).

   Both conflict paths build their [Store.conflict] from a [Reason.justified] too: a
   conflict has no trail entry, so its own reason line carries the facts itself (D-0018
   point 3). The facts are a field of the returned value, so there is no window between
   arming them and returning the conflict (M2-T7 replaced a one-shot slot,
   [Store.record_conflict_facts]). Neither path names this instance's id:
   [Store.conflict] stamps whoever the engine said was running. *)
(* The cross-row conflict of [tm] (D-0013 step 5), as [Store.conflict] hands it back: the
   row's own reason, plus the opposing bound this new one ran into. Both halves are
   snapshotted here, not inside the thunk, for the reason [explain_cross_conflict] above
   spells out. Top level rather than a closure inside [propagate], so a run that reaches
   no conflict allocates none (M16-file-review-T2, D-0190). *)
let cross_conflict t store (tm : term) snaps =
  let opposite_fact = opposite_bound_fact store tm in
  Store.conflict store
    (Reason.because ~concludes:None
       (List.map fact_of_snap snaps @ [ opposite_fact ])
       (explain_cross_conflict ~base:(base_explanation t) ~snaps ~crossed:tm
          ~name:(Store.name store tm.x)
          ~opposite_value:(Reason.fact_value opposite_fact)
          ~opposite:(opposite_rests_on store tm)))

(* One term's pruning, if its bound moves: [Some] the cross-row conflict it ran into, or
   [None]. [mins.(idx)] is the term's minimum as the run's first walk read it.

   The history is taken HERE, immediately before the push, so it holds exactly
   what a snapshot taken here would have read -- including the entries earlier terms of
   this same run pushed. On [Conflict] nothing was pushed, the history is still the
   present, and the cross-row conflict materialises the same snapshot eagerly: a
   conflict's reason is consumed where it is raised, and its justification is forced by
   search before any backtrack, so there is nothing to defer and a closure that outlived
   the backtrack would only have [check_history] to answer with. *)
let prune_term t store mins ~slack idx (tm : term) =
  let m = t.arith in
  (* [idx < n <= length mins]: [walk] below calls with [idx < n], [mins_for n]. D-0302. *)
  let max_term = add m (Array.unsafe_get mins idx) slack in
  let d = Store.get store tm.x in
  (* A FIXED term cannot move, so its two divisions are not made (D-0190). With [lo = hi =
     v] and [slack >= 0] (this walk runs only then), a positive coefficient gives [new_hi
     = v + floor(slack / a) >= hi] and a negative one [new_lo = v - floor(slack / |a|) <=
     lo]: neither test below passes, and neither division can raise (the divisor is not 0,
     and [min_int / -1] would need [hi] past [max_int]). [max_term] is still computed
     first, so an overflow raises where it did. *)
  if Domain.lo d = Domain.hi d then None
  else if tm.coeff > 0 then
    let new_hi = fdiv m max_term tm.coeff in
    if new_hi < Domain.hi d then
      let h = Store.history store in
      let exclude = Some idx in
      let concludes =
        Some (Reason.at_most ~name:(Store.name store tm.x) ~decl:tm.decl_hi new_hi)
      in
      let j =
        justified_at ~cites:(cites_read t store) ~concludes (base_explanation t) h t.arr
          ~exclude tm.coeff
      in
      match Store.set_hi store tm.x new_hi j with
      | Store.Conflict _ ->
          Some (cross_conflict t store tm (row_snaps_at h t.arr ~exclude))
      | Store.Changed | Store.Unchanged -> None
    else None
  else
    let new_lo = cdiv m max_term tm.coeff in
    if new_lo > Domain.lo d then
      let h = Store.history store in
      let exclude = Some idx in
      let divisor = Checked.neg tm.coeff in
      let concludes =
        Some (Reason.at_least ~name:(Store.name store tm.x) ~decl:tm.decl_lo new_lo)
      in
      let j =
        justified_at ~cites:(cites_read t store) ~concludes (base_explanation t) h t.arr
          ~exclude divisor
      in
      match Store.set_lo store tm.x new_lo j with
      | Store.Conflict _ ->
          Some (cross_conflict t store tm (row_snaps_at h t.arr ~exclude))
      | Store.Changed | Store.Unchanged -> None
    else None

(* Three walks over [t.arr], in term order: the minima into the scratch, their
   sum from 0, then the prunings, which stop at the first cross-row conflict. Every
   operation is made in the row's [arith] mode and in the same order as the list-based
   code it replaced, so every value, an overflow's message, the trail, the reasons and the
   proof lines are the same bytes (the header's PROOF for a [Plain] row). The scratch is
   D-0142's item E7; the arrays are D-0190's; the [arith] mode is D-0212's. *)
let propagate t store =
  let m = t.arith in
  (match m with
  | Audited ->
      Debug.check "D-0212: a row in range runs inside its frozen bounds" (fun () ->
          inside_frozen_bounds t store)
  | Plain | Checked_each -> ());
  let arr = t.arr in
  let n = Array.length arr in
  let mins = mins_for n in
  (* The reads below are unchecked (D-0302, M20-pernode-T3): every index is below [n =
     length arr], and [mins_for n] is at least [n] long. BAGUETTE_DEBUG checks the second. *)
  if Debug.enabled && Array.length mins < n then
    invalid_arg "Linear.propagate: short scratch";
  for i = 0 to n - 1 do
    Array.unsafe_set mins i (term_min_in m store (Array.unsafe_get arr i))
  done;
  let total_min = ref 0 in
  for i = 0 to n - 1 do
    total_min := add m !total_min (Array.unsafe_get mins i)
  done;
  let total_min = !total_min in
  let slack = sub m t.rhs total_min in
  if slack < 0 then
    let snaps = row_snaps ~cites:(cites_read t store) store t.arr ~exclude:None in
    Propagator.Conflict
      (Store.conflict store
         (justified_of_snaps ~concludes:None (base_explanation t) snaps 1))
  else
    let rec walk idx =
      if idx = n then Propagator.Fixpoint
      else
        let tm = Array.unsafe_get arr idx in
        if tm.coeff = 0 then walk (idx + 1)
        else
          match prune_term t store mins ~slack idx tm with
          | None -> walk (idx + 1)
          | Some c -> Propagator.Conflict c
    in
    walk 0
