(* learned.ml: the LEARNED-CONSTRAINT type, its runtime instance, and its proof-side
   introduction and deletion (M2-L1).

   Consistency level: none of its own. A learned row is propagated by the slack
   propagator of lib/core/prop/pb.ml (instantiated by [pb_instance] at the foot of this
   file), which is BOUNDS consistent over the order literals the row names (docs/SPEC.md
   3.2). Governing records: docs/DECISIONS.md D-0044 (the type: a PB inequality, with the
   clause as its degree-1 case), D-0054 (a proof line and a solving-side explanation are
   different objects, which is why that propagator exists) and D-0045's addendum (a
   learned constraint is put on the page at level 0, or the backjump deletes it).

   ---------------------------------------------------------------------------
   The type: sum a_i l_i >= b, over Lit.t
   ---------------------------------------------------------------------------

   D-0044 decided that the learned object is a pseudo-Boolean inequality and that a
   CLAUSE is its degree-1, unit-coefficient case rather than a separate type. That is
   what [t] below is, and [of_clause] is not a second constructor -- it is [make] with
   every coefficient 1 and degree 1.

   The argument D-0044 rests on is a property of our encoding: D-0028's order encoding is
   eager, so every atomic constraint x >= v already IS a 0-1 variable in the .opb, and a
   clause over order literals already IS the PB constraint sum l_i >= 1 over those same
   variables. LLG, the linear learning of the Pumpkin solver (Baauw, Flippo & Demirović,
   CP 2025), has to mint an auxiliary variable per literal to cross from a clause to a
   linear inequality; we have nothing to cross.

   [make] normalises: a negative coefficient is absorbed by negating its literal
   (a*l = a + |a|*~l, so the degree grows by |a|), a zero coefficient is dropped, and
   repeated literals are merged. After [make] every coefficient is >= 1, which is the
   form [Opb] and the checker want and the form the reduction rules of lib/core/reduce.ml
   (M2-L5) assume.

   ---------------------------------------------------------------------------
   The bet that no new propagator family was needed, and why it was lost (D-0054)
   ---------------------------------------------------------------------------

   docs/ROADMAP.md M2-L1 bet that "a learned row is exactly what [Linear] already
   propagates -- no new propagator family if this holds". **The bet is LOST, deliberately:
   task M2-L13 gave learned rows a propagator family of their own.** D-0054's reason is
   one sentence: a PB line for proof logging and a PB explanation for solving are
   different objects, and the conversion below decides whether a row may propagate by an
   ALGEBRAIC IDENTITY OVER THE DECLARED BOX -- a proof-side test doing a solving-side job.
   What replaced it is lib/core/prop/pb.ml, a slack propagator over the order literals
   the row already names, instantiated by [pb_instance] at the bottom of this file;
   [Linear] is untouched and lib/core/prop/clause.ml is now that propagator's degree-1
   face, so the family count went up by one and down by nothing.

   The section below is kept BECAUSE the boundary it states is still exactly right about
   [to_linear_row], which survives as the measured counter [Search.n_pb_converts]. Read it
   as a fact about that predicate, not as a description of how a learned row propagates:

     - In the PROOF, D-0044 is right without qualification: the order literals are real
       0-1 variables of the .opb and a [Learned.t] is written out by [to_opb] with no
       conversion and no auxiliary variable.
     - In the SOLVER'S STORE they are not variables at all. The store holds the model's
       integer variables; [x >= v] is a *question about a domain*, not a handle. So a
       PB row can be read back as a linear row over those integer variables only in some
       shapes, and [to_linear_row] below is exactly the predicate for that. It succeeds
       on:

         * a clause over `var bool`s -- D-0007 order-encodes a Boolean on [0, 1], so its
           ladder has ONE rung and [b >= 1] is the integer b itself. This is the D-0044
           check (test (b)): a degree-1 unit-coefficient [Learned.t] over Boolean order
           literals is the linear row `sum -b_i + sum y_j <= |y| - 1`, and [Linear] on it
           is unit propagation.
         * a model row's own expansion -- [Encoding.linear_terms_int_lin_le] gives every
           rung of a variable's ladder the SAME coefficient a_i, and a uniform run over
           the whole ladder is a_i * (x - lo_i). This is the round-trip (test (a)).
         * a single threshold that is outside the ladder, which is a constant.

       and it FAILS, returning [None], on a threshold strictly inside an integer
       variable's ladder: `[x >= 3]` for x declared 0..5 is not any linear function of x
       over that box, and neither is a sum of two such. There is no rounding of this: a
       1UIP cut over integer variables produces exactly those literals, so **1UIP clause
       learning (lib/core/learn.ml, M2-L3) gets [None] from [to_linear_row] on most of
       its own output**. M2-L3 therefore kept such a clause proof-only, until M2-L13 gave
       every learned row the propagator of lib/core/prop/pb.ml.

   Nothing in this module widens [Linear], and since M2-L13 nothing in it builds a
   [Linear.t] either.

   ---------------------------------------------------------------------------
   The declared bounds come from the ENCODING, not from the store
   ---------------------------------------------------------------------------

   [pb_instance] and [to_linear_row] read each variable's declared bounds through
   [~decl], which [decl_of_encoding] answers from the encoding ([Encoding.domain]),
   where the ladder's width is defined. The store is the wrong source. A learned
   constraint is created in the middle of search, when domains have been narrowed, and
   a box read from the store then would freeze a narrow box as the declared one: every
   chain built against the ladder (an [Order_reason.weaken_declared] chain, or the
   declared bound at which [Reason] drops a fact as the constant true) would be short of
   the ladder the .opb actually contains, the chain would fail to cancel the row's
   coefficient, and the `pol` would derive something other than the bound.

   [Linear.make] is the cautionary case: it reads each variable's domain out of the
   store at construction time and freezes it as the term's DECLARED domain -- its own
   header says this "has to happen before anything ... has narrowed it". Before M2-L13,
   this module built a [Linear.t] record directly in [to_linear] for that reason, a
   deliberate reach into another module's representation; that function is gone, and
   the rule it followed is the one above.

   ---------------------------------------------------------------------------
   The proof side: level 0, or the backjump deletes it (D-0045's addendum)
   ---------------------------------------------------------------------------

   A learned constraint is put on the page at LEVEL 0. [Writer.fresh] tags every id with
   the writer's current level and [Writer.wipe_level l] deletes every id tagged at level
   >= l, so a constraint derived at the conflict level is deleted by the backjump that
   follows, and citing it afterwards is "Trying to access constraint with ID 3 that has
   already been deleted". D-0045's addendum predicted this, and M2-L1 measured it before
   fixing it.

   [introduce] therefore emits inside [Justify.with_level ctx 0], which moves the level
   FOR REAL -- the `% level 0` marker goes on the page -- rather than writing our own
   table, which would keep the writer's tags and the emitted proof disagreeing about
   where the id landed (invariant I-X3: the proof state mirrors the solver state).

   The consequence for I-X2 (an id you receive is an id you must delete): a level-0 id
   is retired by no backjump, so somebody must delete it explicitly. That is
   lib/core/retention.ml, the learned-constraint database and the single owner of a
   learned constraint's lifetime (M2-L4, D-0226), whose [Retention.retire] deletes the
   ids it evicts; [retire] below is the same deletion for one id. A learned constraint is
   the first object in this solver whose lifetime is not a search level's.

   ---------------------------------------------------------------------------
   Determinism (docs/ROADMAP.md M2-L1 test (e))
   ---------------------------------------------------------------------------

   Nothing in this module iterates a hash table, and no function here returns a list
   whose order depends on one. [make] sorts and merges through [Lit.compare]; the
   grouping in [to_linear_row] is done on a sorted list, not in a [Hashtbl]. The gate
   requires two runs of one binary to be byte-identical, and a learned database iterated
   in hash order is the specific way learning breaks it. There is no hash table in this
   file ([hash] only calls [Hashtbl.hash] on a name); keep it that way.

   CONSTANT STACK PER TERM (D-0197). No walk in this file recurses once per term outside
   a tail position, and [List.merge], one frame per element in OCaml 5.1, is not called,
   because a row is as long as the ladders it crosses: 32 million terms on
   2021_ATSP_instance10, whose conflict row lifted onto a variable 22 million values
   wide. A [x :: go rest] here overflowed the 1 GiB OCaml stack mid-search.
   test_learned.ml runs these walks in a 512 KiB stack. *)

module Lit = Baguette_proof.Lit
module Opb = Baguette_proof.Opb
module Writer = Baguette_proof.Writer
module Encoding = Baguette_proof.Encoding

(* One term: a strictly positive coefficient on a literal. [make] is the only way to get
   one, and it is what establishes the sign. *)
type term = { coeff : int; lit : Lit.t }

(* sum_i coeff_i * lit_i >= degree. *)
type t = { terms : term list; degree : int }

(* ------------------------------------------------------------------- construction *)

(* [make] (below): normalise to positive coefficients and merge repeats.

   [a * l] with a < 0 becomes [|a| * ~l] with the degree raised by [|a|], since
   l = 1 - ~l. A zero coefficient contributes nothing at all -- not even to the degree --
   and is dropped, exactly as [Encoding.linear_terms_int_lin_le] drops a zero term.

   Repeated literals are summed. This is not tidying: [Opb.normalise] and the checker
   both expect a literal to appear once, and a cut that resolves two reasons naming the
   same bound produces repeats by construction (the implication-graph cut of
   lib/core/analysis.ml, M2-L2, does), so the merge is on the path of clause learning
   (M2-L3). Sorting by [Lit.compare] makes the result a function of the SET of terms and
   not of the order they were built in, which is test (e).

   [make_reference] is the specification, kept as the plain fold-sort-merge it is, and
   test_learned.ml compares the two on random rows. [make] gives the same row by two
   shortcuts, neither of which changes an integer (M11-complexity-T9, D-0157: the learned
   row's arithmetic without its sorts):

     - an input already in the order [make] produces (strictly increasing by
       [Lit.compare], so no literal twice, every coefficient >= 1) is that order: the
       fold leaves it as it is, the stable sort leaves it as it is, the merge has nothing
       to merge. It is taken as it stands. [Reduce]'s reduced row, a ladder row, a
       learned row handed back by [Pb] and the sum of [Ladder.instantiate] arrive so.
     - otherwise the sort is [sort_by_lit] below, which is a stable sort and so returns
       exactly the list [List.sort] (a stable merge sort) returns; it is faster on the
       one unsorted input that is long, a model row's expansion, which is a few sorted
       blocks one per variable ([Linear.pb_row]).

   The merge's [a1 + a2] stays unchecked: it is the reference's arithmetic. *)

(* The merge both [make]s end with: a list sorted by [Lit.compare] in, its equal
   literals summed, as terms.

   TAIL-RECURSIVE, the result accumulated in reverse and reversed once, because PB
   conflict analysis hands [make] rows of tens of millions of terms (the constant-stack
   rule of the header, D-0197). It was [{ coeff = a1; lit = l1 } :: merge rest], one
   stack frame per term: on 2021_ATSP_instance10_0p25, a conflict row lifted onto the
   ladder of a variable 22 million values wide had 32 168 204 terms
   ([Pb_analysis.analyse]'s [Learned.of_pb_row]), and that recursion overflowed the 1 GiB
   OCaml stack mid-search with "Fatal error: exception Stack overflow". *)
let merge_equal_lits (sorted : (Lit.t * int) list) : term list =
  let rec go acc = function
    | [] -> List.rev acc
    | [ (l, a) ] -> List.rev ({ coeff = a; lit = l } :: acc)
    | (l1, a1) :: (l2, a2) :: rest ->
        if Lit.equal l1 l2 then go acc ((l1, a1 + a2) :: rest)
        else go ({ coeff = a1; lit = l1 } :: acc) ((l2, a2) :: rest)
  in
  go [] sorted

let make_reference (raw : (int * Lit.t) list) (degree : int) : t =
  let signed, degree =
    List.fold_left
      (fun (acc, d) (a, l) ->
        if a = 0 then (acc, d)
        else if a > 0 then ((l, a) :: acc, d)
        else ((Lit.negate l, -a) :: acc, d - a))
      ([], degree) raw
  in
  let sorted = List.sort (fun (l1, _) (l2, _) -> Lit.compare l1 l2) (List.rev signed) in
  { terms = merge_equal_lits sorted; degree }

(* Is [raw] already in [make]'s output order: strictly increasing by [Lit.compare], every
   coefficient >= 1? *)
let rec in_make_order = function
  | [] -> true
  | [ (a, _) ] -> a > 0
  | (a, l1) :: ((_, l2) :: _ as rest) ->
      a > 0 && Lit.compare l1 l2 < 0 && in_make_order rest

(* A stable sort by [Lit.compare] on the literal, so equal to [List.sort]'s answer on
   every input (a stable sort has one answer): a NATURAL merge sort. The list is cut into
   its maximal non-decreasing runs and adjacent runs are merged, pairwise, until one is
   left, the earlier run winning ties, which is stability. Two runs whose ranges do not
   overlap are joined by an append, after one comparison either way, instead of a merge.
   A model row's expansion ([Linear.pb_row]) is one sorted run per variable, and a bits
   bridge row a run of bits then its atom, so this costs about [n] comparisons where
   [List.sort] costs [n log n]; a list in no order costs what [List.sort] costs. *)
let sort_by_lit (l : (Lit.t * int) list) : (Lit.t * int) list =
  let cmp (l1, _) (l2, _) = Lit.compare l1 l2 in
  (* The runs, in input order. *)
  let rec runs acc cur last = function
    | [] -> List.rev (List.rev cur :: acc)
    | x :: rest ->
        if cmp last x <= 0 then runs acc (x :: cur) x rest
        else runs (List.rev cur :: acc) [ x ] x rest
  in
  let rec last = function [ y ] -> y | _ :: ys -> last ys | [] -> assert false in
  (* [List.merge cmp a b], tail-recursive (D-0197): the stdlib's is one stack frame per
     element in OCaml 5.1, and a run here can be millions long. Same answer: on a tie the
     head of [a], the earlier run, is taken first. *)
  let merge_runs a b =
    let rec go acc a b =
      match (a, b) with
      | [], rest | rest, [] -> List.rev_append acc rest
      | x :: a', y :: b' ->
          if cmp x y <= 0 then go (x :: acc) a' b else go (y :: acc) a b'
    in
    go [] a b
  in
  (* Two adjacent runs, [a] the earlier. *)
  let merge2 a b =
    if cmp (last a) (List.hd b) <= 0 then a @ b
    else if cmp (last b) (List.hd a) < 0 then b @ a
    else merge_runs a b
  in
  let rec pass acc = function
    | a :: b :: rest -> pass (merge2 a b :: acc) rest
    | [ r ] -> List.rev (r :: acc)
    | [] -> List.rev acc
  in
  let rec until_one = function [ r ] -> r | rs -> until_one (pass [] rs) in
  match l with
  | [] | [ _ ] -> l
  | x :: rest -> ( match runs [] [ x ] x rest with [ _ ] -> l | rs -> until_one rs)

let make (raw : (int * Lit.t) list) (degree : int) : t =
  if in_make_order raw then
    { terms = List.map (fun (a, l) -> { coeff = a; lit = l }) raw; degree }
  else
    let signed, degree =
      List.fold_left
        (fun (acc, d) (a, l) ->
          if a = 0 then (acc, d)
          else if a > 0 then ((l, a) :: acc, d)
          else ((Lit.negate l, -a) :: acc, d - a))
        ([], degree) raw
    in
    let sorted = sort_by_lit (List.rev signed) in
    { terms = merge_equal_lits sorted; degree }

(* D-0044's degenerate case, written as what it is: every coefficient 1, degree 1. *)
let of_clause (lits : Lit.t list) : t = make (List.map (fun l -> (1, l)) lits) 1
let terms t = t.terms

(* The row as [(coefficient, literal)] pairs -- the shape [Propagator.pb_row] has and the
   shape lib/core/prop/pb.ml instantiates from. M2-L13: this is what replaced
   [to_linear_row] on the propagation path. Every coefficient is >= 1, because [make]
   established that. *)
let raw_terms t = List.map (fun tm -> (tm.coeff, tm.lit)) t.terms
let degree t = t.degree
let lits t = List.map (fun tm -> tm.lit) t.terms
let is_empty t = t.terms = []

(* Is this the clause case? Asked by tests, and by anything that wants to know whether a
   [rup] is available (a clause is RUP-checkable; a general PB inequality derived by
   cutting planes is not, which is the whole difficulty Koops et al. exist to solve and
   is the problem of PB conflict analysis, lib/core/pb_analysis.ml, not this module's). *)
let is_clause t = t.degree = 1 && List.for_all (fun tm -> tm.coeff = 1) t.terms

(* ------------------------- PB arithmetic on the row, for PB conflict analysis (M2-L6) *)

(* An instance's own row ([Propagator.pb_row]) as this type. [make] does the
   normalisation, so a [pb_row] may hand over negative coefficients -- and
   [Linear.pb_row] does, deliberately, so that the sign convention lives in exactly one
   place. *)
let of_pb_row (r : Propagator.pb_row) : t =
  make r.Propagator.r_terms r.Propagator.r_degree

(* [combine a ca b cb] is the cutting-planes ADDITION [ca * a + cb * b], which is what a
   `pol` line of the form [ida ca * idb cb * +] derives. It is the step that eliminates
   the pivot in PB conflict analysis, and the elimination is entirely in the third stage
   below.

   Three stages, and the third is the one a reader will look for:

     1. scale. Every coefficient and the degree multiplied, through [Checked] -- I-X8 and
        D-0029: growth past the cap must [raise], not wrap, and conflict analysis is the
        one place in this solver where coefficients multiply without bound. The raise
        propagates to the caller, which treats it as a reason to FALL BACK to the clause
        path rather than as a crash; see lib/core/pb_analysis.ml.
     2. merge. [make]'s job: repeated literals summed, zero coefficients dropped.
     3. CANCEL COMPLEMENTS. [make] does not do this one, and must not be changed to: it
        merges equal literals, and [l] and [~l] are not equal. But over 0-1 variables
        [l + ~l = 1], so

            p * l  +  n * ~l   =   min(p,n)  +  (p-m) * l  +  (n-m) * ~l,   m = min(p,n)

        and the constant moves across, LOWERING the degree by m. Skipping this stage
        would leave a row that is still sound but is not the row the checker holds: the
        checker normalises complements away when it reads a constraint, so our copy and
        its copy would disagree on every subsequent step, and the first [pol] built on the
        difference would be rejected. That is the whole reason this function exists
        instead of a fold over [make].

   The pivot is cancelled by this stage and by nothing else: the caller arranges that the
   pivot appears with coefficient [k] on one side and [k] on the other, so [p = n] and
   both terms vanish. Nothing here knows which literal was the pivot, which is correct --
   cancellation is arithmetic, not a special case. *)
let combine_reference (a : t) (ca : int) (b : t) (cb : int) : t =
  let scaled t c = List.map (fun tm -> (Checked.mul c tm.coeff, tm.lit)) t.terms in
  let raw = scaled a ca @ scaled b cb in
  let degree = Checked.add (Checked.mul ca a.degree) (Checked.mul cb b.degree) in
  (* Net each pseudo-Boolean variable, keeping both polarities so the constant that
     falls out of the cancellation can be counted exactly once per variable. *)
  let sorted = List.sort (fun (_, l1) (_, l2) -> Lit.var_compare l1.Lit.v l2.Lit.v) raw in
  (* [sorted] is sorted by [Lit.var_compare], so the terms of [l]'s variable are exactly
     the maximal PREFIX that is [var_equal] to [l], and [span] takes it in one pass. Both
     halves come out in the order a [List.partition] would give them, and [acc] is built
     reversed and reversed once rather than by [acc @ keep], so the terms reach [make] in
     the same order and every [Checked] operation runs on the same operands in the same
     sequence. A [List.partition] over the whole remainder made the stage quadratic: on
     2008 trucking about 50 % of the time was in [var_compare]/[var_equal]/[Learned]
     (D-0080, the profile of where a 300 s run goes; fixed by M6-T11, D-0085). *)
  let span v group =
    let rec go mine = function
      | ((_, m) as x) :: rest when Lit.var_equal v m.Lit.v -> go (x :: mine) rest
      | rest -> (List.rev mine, rest)
    in
    go [] group
  in
  let rec cancel racc dropped = function
    | [] -> (List.rev racc, dropped)
    | (_, l) :: _ as group ->
        let mine, others = span l.Lit.v group in
        let side positive =
          List.fold_left
            (fun s (c, m) -> if m.Lit.positive = positive then Checked.add s c else s)
            0 mine
        in
        let p = side true and n = side false in
        let m = min p n in
        let keep =
          List.filter
            (fun (c, _) -> c > 0)
            [
              (Checked.sub p m, { Lit.v = l.Lit.v; Lit.positive = true });
              (Checked.sub n m, { Lit.v = l.Lit.v; Lit.positive = false });
            ]
        in
        cancel (List.rev_append keep racc) (Checked.add dropped m) others
  in
  let terms, dropped = cancel [] 0 sorted in
  make_reference terms (Checked.sub degree dropped)

(* ------------------------------------------------------- the same sums, in one walk

   [combine] computes [combine_reference]'s answer by one merge of the two sorted rows
   (M11-complexity-T9, D-0157). [combine_reference] above is the specification and stays,
   word for word, as what test_learned.ml and the [BAGUETTE_DEBUG] cross-check compare
   against. What it costs is the shape, not the arithmetic: two scaled copies and an
   append, a sort of the whole row by variable, a list per variable, then [make]'s fold,
   reversal, second sort and merge -- for every elimination of a PB analysis, on a row
   that is often hundreds of terms and gets one short reason added. The profile of D-0153
   (PB analysis over rows with a bits term) put 45 % of a bits run in the GC, much of it
   here.

   Both inputs are [make]'s output, so their terms are already sorted by [Lit.compare],
   which sorts by variable first. The sum is then a MERGE of two sorted lists, one
   variable at a time, which is what RoundingSat does with its coefficient array: [walk]
   reads every term of the smaller variable at the two heads, nets the two polarities
   exactly as stage 3 does, and emits at most one term. The answer is the reference's,
   term for term:

     - the same terms: per variable the reference sums the scaled coefficients of each
       polarity (p, n), keeps [p - m] on [l] and [n - m] on [~l] when positive, adds
       [m = min p n] to what the degree loses. [walk] computes the same p, n and m. With
       multipliers >= 0 and coefficients >= 1, p and n are >= 0, so at most one side
       survives, which is why [walk] emits at most one term;
     - the same order: the reference's [make] sorts by [Lit.compare] and merges equal
       literals; one term per variable, emitted in increasing variable order, is that
       order already;
     - the same degree, [ca * da + cb * db - dropped].

   And the same OVERFLOW, which is the part that needs an argument rather than a
   reading. [walk] does its sums in plain [int], and it runs only when none of the
   reference's [Checked] operations can overflow; otherwise the reference runs and
   raises where it always raised, with the same message. The guard is [mass]: with
   [M = ca * mass a + cb * mass b <= max_int] (mass = |degree| + the sum of the
   coefficients), every integer the reference forms is at most M in absolute value -- a
   scaled coefficient or degree, a side sum (part of one polarity's scaled mass), the
   [dropped] total (at most half the scaled coefficient mass), and the final degree (at
   most the scaled degrees plus [dropped]). An operation overflows only when its exact
   result is out of range, so none does.

   [walk] also checks, rather than assumes, that its inputs are in [make]'s order: the
   variables it visits must strictly increase. [Learned.t] is a public record, and a row
   that was not built by [make] gets the reference, never a wrong merge. *)

(* |degree| + the sum of the coefficients, or [-1] when a coefficient is below 1 or the
   sum passes [max_int]. *)
let mass t =
  let rec go s = function
    | [] -> s
    | tm :: rest ->
        if tm.coeff < 1 || s > max_int - tm.coeff then -1 else go (s + tm.coeff) rest
  in
  if t.degree = min_int then -1 else go (abs t.degree) t.terms

(* [c * mass t], or [-1] when it is not representable or [c] is negative. *)
let scaled_mass c t =
  if c < 0 then -1
  else
    let m = mass t in
    if m < 0 then -1 else if c = 0 then 0 else if m > max_int / c then -1 else c * m

(* [x + y] for two results of [scaled_mass], or [-1]. *)
let add_mass x y = if x < 0 || y < 0 || x > max_int - y then -1 else x + y

(* The normal form of [ca * a + cb * b] over two term lists sorted by [Lit.compare] (one
   may hold several terms of a variable, both polarities included), as [(terms,
   dropped)]; [None] when a list is not sorted. Plain arithmetic: the caller has
   established that nothing overflows. A term whose literal and coefficient are an
   input's (a multiplier of 1, the variable on one side only) is that input's record,
   which is the same value and allocates nothing. *)
(* The two side sums of the variable [walk] is on, mutable so that a variable costs no
   allocation but its output term. *)
type sides = { mutable pos : int; mutable neg : int }

let walk ca (a : term list) cb (b : term list) : (term list * int) option =
  let st = { pos = 0; neg = 0 } in
  (* Adds [c] times the terms on [v] at the head of the list into [st]; the rest. *)
  let rec sums c v = function
    | tm :: rest when Lit.var_equal tm.lit.Lit.v v ->
        if tm.lit.Lit.positive then st.pos <- st.pos + (c * tm.coeff)
        else st.neg <- st.neg + (c * tm.coeff);
        sums c v rest
    | rest -> rest
  in
  let emit v positive c la la' lb lb' =
    match (la, lb) with
    | tm :: _, _
      when la' != la && ca = 1 && tm.coeff = c && tm.lit.Lit.positive = positive ->
        tm
    | _, tm :: _
      when lb' != lb && cb = 1 && tm.coeff = c && tm.lit.Lit.positive = positive ->
        tm
    | _ -> { coeff = c; lit = { Lit.v; positive } }
  in
  (* [go] finds the smaller variable at the two heads, [visit] nets it. *)
  let rec go started prev la lb acc dropped =
    match (la, lb) with
    | [], [] -> Some (List.rev acc, dropped)
    | ta :: _, [] -> visit started prev ta.lit.Lit.v la lb acc dropped
    | [], tb :: _ -> visit started prev tb.lit.Lit.v la lb acc dropped
    | ta :: _, tb :: _ ->
        let va = ta.lit.Lit.v and vb = tb.lit.Lit.v in
        visit started prev
          (if Lit.var_compare va vb <= 0 then va else vb)
          la lb acc dropped
  and visit started prev v la lb acc dropped =
    if started && Lit.var_compare prev v >= 0 then None
    else (
      st.pos <- 0;
      st.neg <- 0;
      let la' = sums ca v la in
      let lb' = sums cb v lb in
      let p = st.pos and n = st.neg in
      let m = if p < n then p else n in
      let acc =
        if p > m then emit v true (p - m) la la' lb lb' :: acc
        else if n > m then emit v false (n - m) la la' lb lb' :: acc
        else acc
      in
      go true v la' lb' acc (dropped + m))
  in
  match (a, b) with
  | [], [] -> Some ([], 0)
  | tm :: _, _ | [], tm :: _ -> go false tm.lit.Lit.v a b [] 0

let equal (x : t) (y : t) =
  Int.equal x.degree y.degree
  && List.equal
       (fun s u -> Int.equal s.coeff u.coeff && Lit.equal s.lit u.lit)
       x.terms y.terms

(* [combine_reference]'s answer, raise included, by [walk] wherever [mass] says no
   [Checked] operation of the reference could overflow. *)
let combine (a : t) (ca : int) (b : t) (cb : int) : t =
  let fast =
    if add_mass (scaled_mass ca a) (scaled_mass cb b) < 0 then None
    else walk ca a.terms cb b.terms
  in
  match fast with
  | None -> combine_reference a ca b cb
  | Some (terms, dropped) ->
      let r = { terms; degree = (ca * a.degree) + (cb * b.degree) - dropped } in
      Debug.check "M11-T9: Learned.combine equals combine_reference" (fun () ->
          equal r (combine_reference a ca b cb));
      r

(* [add_multiples ~before row [(m1, r1); ...; (mk, rk)]] is the fold

     List.fold_left (fun acc (m, r) -> before (); combine acc 1 r m) row summands

   -- [Ladder.lift] adding one ladder row per rung -- and returns what the fold returns,
   raise included. The fold is k merges of a row that does not shrink, k times the row
   for a lift of k rungs (cargo's lift was minutes of it, which D-0149 found behind a
   --time-limit overshoot); the answer is ONE merge of the row with the summands' scaled
   terms, sorted together.

   That one merge is the fold's answer because cancellation keeps a running total. For a
   variable, let P and N be the total positive and negative mass the row and the first j
   summands put on it. After the fold's j-th [combine] the variable carries [P - N] on
   its positive literal when that is positive, [N - P] on its negative one otherwise, and
   the degree has lost [min P N] for it in all: true after the first step, which
   normalises every variable of the row, and kept by each further step, since netting
   [P - N + dp] against [dn] leaves [P + dp - (N + dn)] and adds [min (P + dp - N) dn]
   to the [N] already dropped, which is [min (P + dp) (N + dn)] in all. One merge nets P
   against N once and drops the same [min P N]. With no summand the fold is [row]
   itself, not normalised, and so is this.

   The guard is the [combine] one, over the whole fold: every integer the fold forms is
   at most [mass row + sum (m_j * mass r_j)] in absolute value, for the same reasons, so
   when that is representable no step overflows, and otherwise the fold itself runs.
   [before] is asked once per summand in both cases; it is [Ladder.lift]'s stop, which
   raises to abandon the lift, and nothing between two of its calls can raise in the
   one-merge case, so it raises at the same call. *)
let add_multiples ?(before = fun () -> ()) (row : t) (summands : (int * t) list) : t =
  let fold () =
    List.fold_left
      (fun acc (m, r) ->
        before ();
        combine acc 1 r m)
      row summands
  in
  let bound =
    List.fold_left (fun acc (m, r) -> add_mass acc (scaled_mass m r)) (mass row) summands
  in
  match summands with
  | [] -> row
  | _ when bound < 0 -> fold ()
  | _ -> (
      let scaled =
        List.concat_map
          (fun (m, r) ->
            List.map (fun tm -> { coeff = m * tm.coeff; lit = tm.lit }) r.terms)
          summands
      in
      let scaled = List.stable_sort (fun s u -> Lit.compare s.lit u.lit) scaled in
      match walk 1 row.terms 1 scaled with
      | None -> fold ()
      | Some (terms, dropped) ->
          List.iter (fun _ -> before ()) summands;
          let degree =
            List.fold_left (fun d (m, r) -> d + (m * r.degree)) row.degree summands
            - dropped
          in
          let r = { terms; degree } in
          Debug.check "M11-T9: Learned.add_multiples equals the fold of combine"
            (fun () ->
              equal r
                (List.fold_left
                   (fun acc (m, s) -> combine_reference acc 1 s m)
                   row summands));
          r)

(* The row as text, for diagnostics ([Pb_analysis.to_string], [Reduce]'s and [Search]'s
   messages). Written into one buffer; it was a [Printf.sprintf] per term and a
   [String.concat], and the bytes are the same ([Lit.add_int] is [string_of_int]'s
   digits, [Lit.add_sanitized] is [Lit.to_string]'s pieces, lib/proof/lit.ml;
   M11-complexity-T9, D-0157). [Retention] keyed every learned row by this text until
   D-0226 gave it [hash] below. *)
let to_string t =
  let b = Buffer.create 64 in
  List.iteri
    (fun i tm ->
      if i > 0 then Buffer.add_char b ' ';
      Buffer.add_char b '+';
      Lit.add_int b tm.coeff;
      Buffer.add_char b ' ';
      let owner = Lit.owner tm.lit.Lit.v in
      (* D-0325's interval literal carries its range in its owner ([Lit.interval_parts]) *)
      if Lit.interval_parts owner <> None then Buffer.add_string b (Lit.to_string tm.lit)
      else Lit.add_sanitized b (Lit.sanitize owner) tm.lit)
    t.terms;
  Buffer.add_string b " >= ";
  Lit.add_int b t.degree;
  Buffer.contents b

(* --------------------------------------------------------------------- proof side *)

(* A 63-bit hash of the row, a function of exactly what [to_string] renders (the degree,
   then every coefficient and literal in [make]'s order), for [Retention]'s duplicate
   count. Two different rows share a hash with probability about 2^-62 per pair, so over
   a million learned rows the count is wrong with probability under 10^-6; the count is
   a measurement and steers nothing. The count used to keep the rendered text of every
   row (27 bytes per literal) only to compare it (M21-memory-T3, D-0226: the learned-row
   memory layout). *)
let hash t =
  let mix h x = h * 1000003 lxor x in
  let lit_code (l : Lit.t) =
    let tag, nm, v =
      match l.Lit.v with
      | Lit.Ge (nm, v) -> (0, nm, v)
      | Lit.Eq (nm, v) -> (1, nm, v)
      | Lit.Bit (nm, v) -> (2, nm, v)
    in
    mix
      (mix (mix (Hashtbl.hash nm) (String.length nm)) v)
      ((2 * tag) + if l.Lit.positive then 1 else 0)
  in
  List.fold_left
    (fun h tm -> mix (mix h tm.coeff) (lit_code tm.lit))
    (mix 17 t.degree) t.terms
  land max_int

(* The constraint as the .opb/.pbp writes it. [Opb.ge] is already the checker's own
   normal form for a ">=" and [make] has already made every coefficient positive, so
   there is nothing to negate here. *)
let to_opb t = Opb.ge (List.map (fun tm -> (tm.coeff, tm.lit)) t.terms) t.degree

(* Put the learned constraint on the page and hand back its id.

   AT LEVEL 0, unconditionally -- see the module header. That is the whole of M2-L1's
   proof-side half and the reason [Justify.with_level] exists.

   The rule is [rup], which suits a learned CLAUSE (its caller in lib/ is
   lib/core/learn.ml's [introduce]): a clause is a single [rup] line, the checker
   re-derives the intermediate resolvents by unit propagation, and the cut choice costs
   nothing in proof size. [is_clause] is what a caller asks before trusting the [rup]. A
   general PB inequality is not RUP-derivable; it is introduced by
   [Pb_analysis.introduce] instead, as the [pol] built from the reduction steps, inside
   the same [Justify.with_level ctx 0] bracket, which is why the bracket is not folded
   into this function's body. D-0044 staged it this way: the clause first, the PB row
   once PB conflict analysis (M2-L6) existed.

   I-X2: the id returned is an id you must delete. Nothing else will -- a backjump will
   not, which is the point; lib/core/retention.ml does, or [retire] below. *)
let introduce ?hints ctx t ~origin : Writer.cid =
  Justify.with_level ctx 0 (fun () ->
      match hints with
      | Some hints when t.degree = 1 && List.for_all (fun tm -> tm.coeff = 1) t.terms ->
          (* D-0397: a clause with the lines its derivation rests on, shown sufficient by
             [Trace.hints_for] *)
          Writer.rup_clause_hinted_lazy (Justify.writer ctx)
            ~origin:(fun () -> origin)
            ~hints (lits t)
      | _ -> Writer.rup (Justify.writer ctx) ~origin (to_opb t))

(* The other half of I-X2, and a separate function rather than a comment on [introduce]
   because a learned constraint's lifetime is a policy (the retention policies of
   lib/core/retention.ml, M2-L4) and not a scope. [Retention.retire] does the same
   deletion, in batches, for the ids the database evicts; this single-id form has no
   caller in lib/ today, and test/unit/test_learned.ml uses it. *)
let retire ctx (id : Writer.cid) = Writer.delete (Justify.writer ctx) id

(* ------------------------------------------------------------ the runtime instance *)

(* The PB row rewritten over the positive order literals only, as a sorted
   [(name, threshold, coefficient)] list plus a constant that moves to the left-hand
   side. A negated literal ~[x >= v] is [1 - [x >= v]], so it contributes its coefficient
   to the constant and minus its coefficient to the rung.

   [None] for a direct-encoding ([Eq]) literal: the direct encoding is a set of 0-1
   variables with no order to read a bound off (D-0019, D-0040: the solver reasons on the
   order encoding), so there is no linear form and saying so is the honest answer.

   Sorted by [rung_compare], which is the order the polymorphic [compare] gives a
   [(string, int, int)] triple ([String.compare] on the name, then [Int.compare] on the
   threshold, then on the coefficient), without the polymorphic call per comparison.
   [List.sort] sees the same signs, so the list is the same. It matters because
   [to_linear_row] runs on every learned clause, for [--stats]'s [convertible]
   (M11-complexity-T4, D-0152: search, analysis and retention without their per-conflict
   scans, item L2 of the cost inventory D-0140). *)
let rung_compare (x1, v1, c1) (x2, v2, c2) =
  match String.compare x1 x2 with
  | 0 -> ( match Int.compare v1 v2 with 0 -> Int.compare c1 c2 | c -> c)
  | c -> c

(* [List.sort cmp l], which is a stable sort and so returns [l] itself when [l] is
   already non-decreasing; that is checked first, in one pass (M11-complexity-T9, D-0157).
   A row out of [make] lists its rungs in [rung_compare] order already ([Lit.compare] is
   name, then threshold, then the negative literal, whose rung coefficient is the
   negative one, first), so [to_linear_row] -- asked of every learned row, for
   [--stats] -- does not sort what is sorted. *)
let sort_unless_sorted cmp l =
  let rec sorted = function
    | x :: (y :: _ as rest) -> cmp x y <= 0 && sorted rest
    | _ -> true
  in
  if sorted l then l else List.sort cmp l

let ladder_form t =
  let rec go acc const = function
    | [] -> Some (sort_unless_sorted rung_compare (List.rev acc), const)
    | { coeff; lit } :: rest -> (
        match lit.Lit.v with
        | Lit.Eq _ | Lit.Bit _ -> None (* no ladder form over a bit: D-0130 section 7.5 *)
        | Lit.Ge (x, v) ->
            if lit.Lit.positive then go ((x, v, coeff) :: acc) const rest
            else go ((x, v, -coeff) :: acc) (const + coeff) rest)
  in
  go [] 0 t.terms

(* One variable's rungs, read back as a linear contribution.

   [rungs] is that variable's [(threshold, coefficient)] pairs, sorted and with the zeros
   already dropped; [(lo, hi)] is its DECLARED domain, i.e. the ladder the .opb actually
   contains. The answer is [Some (a, k)] meaning "contributes a * x, plus the constant
   k", or [None] meaning the row has no linear form over this variable.

   Three cases, and they are the whole of the boundary the module header states:

     - a threshold at or below [lo] is the constant true and a threshold above [hi] is
       the constant false. Neither depends on x. These are folded away first, so a row
       that happens to mention an out-of-range rung is not refused for it.
     - the remaining rungs must be EXACTLY [lo+1 .. hi], each with the same coefficient
       a. Then sum_v a*[x >= v] = a*(x - lo), because the order encoding's own identity
       is x = lo + sum_{v=lo+1}^{hi} [x >= v] (docs/PROOF-FORMAT.md section 3). A `var
       bool` has hi = lo + 1, so a single rung satisfies this and the clause case falls
       out of the general rule rather than being special-cased.
     - anything else -- a gap in the run, or two rungs at different coefficients -- has
       no linear form. This is where an interior threshold on an integer variable lands.

   Note that "exactly the ladder" is checked by construction (length and consecutiveness)
   rather than by set membership: a row with a rung repeated would otherwise pass the
   length test, and [make] has already merged repeats, so the two agree. *)
let linear_of_rungs ~lo ~hi rungs =
  let const = ref 0 in
  let inside =
    List.filter
      (fun (v, c) ->
        if v <= lo then (
          const := !const + c;
          false)
        else if v > hi then false
        else true)
      rungs
  in
  match inside with
  | [] -> Some (0, !const)
  | (v0, a) :: _ ->
      let width = hi - lo in
      let consecutive =
        v0 = lo + 1
        && List.length inside = width
        && List.for_all2
             (fun (v, c) i -> v = lo + 1 + i && c = a)
             inside
             (List.init (List.length inside) Fun.id)
      in
      if consecutive then Some (a, !const - (a * lo)) else None

(* The whole row as `sum c_i x_i <= rhs` over integer variable NAMES, or [None] when it
   has no such form. [Linear] is a "<=" propagator and this module's [t] is a ">=", so
   the sign flips exactly once, here.

   Derivation, spelled out because the sign is the thing to get wrong:
     sum_i a_i * (x_i - lo_i) + K  >=  degree            (from the rungs)
     sum_i a_i x_i                 >=  degree - K'       where K' folds the -a_i*lo_i
     sum_i (-a_i) x_i              <=  K' - degree
*)
let to_linear_row t ~decl =
  match ladder_form t with
  | None -> None
  | Some (rungs, const0) ->
      (* [rungs] is sorted by (name, threshold), so a variable's rungs are contiguous
         and are taken as the maximal prefix with [x]'s name, in one pass. On a sorted
         list that is what a [List.partition] over the whole remainder returns (the same
         rungs in the same order, and the same remainder); the partition made the
         grouping quadratic in the clause (D-0152, item L2 of D-0140). *)
      let rec span x mine = function
        | (y, v, c) :: rest when String.equal x y -> span x ((v, c) :: mine) rest
        | others -> (List.rev mine, others)
      in
      (* Accumulated and reversed (D-0197): one group per variable the row names. *)
      let rec group acc = function
        | [] -> List.rev acc
        | (x, v, c) :: rest ->
            let mine, others = span x [] rest in
            group ((x, (v, c) :: mine) :: acc) others
      in
      let groups = group [] rungs in
      let rec fold acc const = function
        | [] -> Some (List.rev acc, const)
        | (x, rungs) :: rest -> (
            match decl x with
            | None -> None
            | Some (lo, hi) -> (
                let rungs =
                  List.filter
                    (fun (_, c) -> c <> 0)
                    (sort_unless_sorted
                       (fun (v1, c1) (v2, c2) ->
                         match Int.compare v1 v2 with 0 -> Int.compare c1 c2 | c -> c)
                       rungs)
                in
                match linear_of_rungs ~lo ~hi rungs with
                | None -> None
                | Some (0, k) -> fold acc (const + k) rest
                | Some (a, k) -> fold ((-a, x) :: acc) (const + k) rest))
      in
      Option.map (fun (terms, const) -> (terms, const - t.degree)) (fold [] const0 groups)

(* [pb_instance] (below the switch that follows): pack the row for the engine, as a PB
   CONSTRAINT over the order literals it already names -- lib/core/prop/pb.ml, which is
   D-0054's solving-side object and reads LIVE domains. [None] when a literal has no
   bound to move ([Lit.Eq]) or names a variable this store or this encoding does not
   know; [Pb.atom_of] holds both refusals and the reason for each. This is the runtime
   instance of every learned PB row, and it always exists where the linear reading of
   [to_linear_row] may not.

   [~row_id] is the id the row was put on the page under ([Pb_analysis.introduce]), and
   the instance DOES expose a [Propagator.pb_row] built from it -- unlike the learned
   clause, which exposes none. That is not an inconsistency between the two, it is
   D-0054's two objects finally both being present for the same constraint: the row this
   instance propagates is the row on the page, so it is citable, it is frozen, and PB
   conflict analysis can resolve against it. Leaving it [None] is not neutral:
   [Engine.row_of] would answer [None], and lib/core/pb_analysis.ml would fall back to
   the clause path on every conflict a learned instance reports -- MEASURED on the php
   models, where omitting it cut the rows learned on php_wide_unsat from 30 to 2 and
   grew the tree instead of shrinking it.

   The terms handed over are the row's own, i.e. the DECLARED-bound object, which is what
   [Propagator.pb_row]'s comment requires: a row that moved with the search would break
   I-X6 (an explanation reads a snapshot, never live domains). The propagator beside it
   reads live domains. Same constraint, two readings, which is the whole of D-0054.

   [~bump] is M2-L13's BREAK and is 0 everywhere but in test/unit/test_pb.ml. It raises
   the degree of the propagated constraint above the degree of the row on the page, so
   the instance enforces something the proof does not state. Nothing about the ANSWER
   changes on an unsatisfiable model, which is the whole reason the break exists: the
   only oracle for a wrong slack rule is the checker. It is a parameter rather than a
   test-local copy of this function because a break that exercises a copy of the code
   proves nothing about the code.

   [~id] must be [Engine.next_id] of the engine it is about to be added to -- [Engine.add]
   checks that and says why.

   Why a slack propagator and not a [Linear] instance. M2-L13 REPLACED [to_linear] AND
   [instance] WITH THIS. Those two built a [Linear.t] through [to_linear_row], i.e. they
   asked whether the PB row could be read back as an integer linear row over the
   DECLARED box, and propagated only if it could. D-0050 called that "the right predicate
   used as the wrong gate" and D-0054 named why: an algebraic identity over the declared
   box is a PROOF-side test, and whether a row is worth propagating is a SOLVING-side
   question. Neither function had a caller in lib/ -- the bet of "no new propagator
   family" was never actually collected -- so what M2-L13 removed was a designated path,
   not a live one.

   [to_linear_row] itself stays, above, and is only what bin/main.ml has always called
   it: MEASURED ONLY. [Search.n_pb_converts] and [Learn.converts] read it, nothing
   propagates through it, and test/unit/test_learned.ml keeps the D-0044 boundary it pins
   by building the [Linear.t] itself.

   The two readings are NOT ordered, which is worth knowing before anyone reverses this:
   on a row that is a model row's own expansion the linear reading is STRICTLY STRONGER,
   because the slack rule is blind to the ladder rows that tie one rung to the next
   (lib/core/prop/pb.ml's "Consistency level" section, and lib/core/pb_analysis.ml's
   section on the integer propagator being stronger than PB propagation, for the same
   arithmetic on the analysis side). On a 1UIP-shaped row with a threshold strictly
   inside a ladder the linear reading does not exist at all. This function is the one
   that always exists. *)

(* The PROPAGATION cap, off by default ([0]). With [N > 0] a learned PB row of more than
   [N] terms gets no instance: it stays on the page, held by the database and citable by
   PB analysis as before, and only its wakes go (lib/core/search.ml counts it as
   declined). It is the second half of the size guard on learned PB rows (M21-memory-T3,
   D-0226); [Pb_analysis.max_terms] is the first, which does not derive the row at all.
   It CHANGES the search, so it is a switch. Under the free search with the CDCL loop an
   unset BAGUETTE_PB_PROPAGATE_MAX is 50 ([free_search_default], D-0367): that 50 was chosen
   on a probe of 26 held-out instances, seed 1, without proof (D-0352 section 4), never on a
   wider set. A reference so that bin/main.ml can set that default after its flags are read. *)
let propagate_max_env =
  Option.bind (Sys.getenv_opt "BAGUETTE_PB_PROPAGATE_MAX") int_of_string_opt

let propagate_max_terms =
  ref (match propagate_max_env with Some n when n > 0 -> n | _ -> 0)

(* D-0367: the free search's default, called once by [Search.free_search_pb_defaults]
   before anything is compiled; an explicit setting wins. *)
let free_search_default () = if propagate_max_env = None then propagate_max_terms := 50

let pb_instance ~id ~row_id ?(bump = 0) store ~decl t : Propagator.instance option =
  let degree = t.degree in
  if !propagate_max_terms > 0 && List.length t.terms > !propagate_max_terms then None
  else
    Option.map
      (fun p ->
        (* The row is read back off the instance's own arrays, so the closure holds the
           instance and the degree on the page, not a second copy of the row (D-0226).
           Same pairs in the same order: [Pb.of_terms] keeps every term of a [make]d row
           (all coefficients >= 1) in its order, with the literal it was given. *)
        let row _store =
          Some
            {
              Propagator.r_terms = Pb.raw_terms p;
              Propagator.r_degree = degree;
              Propagator.r_cid = row_id;
              Propagator.r_base = None;
            }
        in
        (* BAGUETTE_PB_WAKE or its diagnosis: the row with the start of its last run and
           an advisor (D-0287); otherwise the engine's default, every byte as before. *)
        (* BAGUETTE_PB_WAKE=watch (D-0328, D-0333) watches every learned row by group: a
           (variable, polarity) run of its rungs is one requirement on one slot, a row
           without groups the case of one-term groups (lib/core/prop/pb.ml, "WATCHED
           PROPAGATION"). *)
        if !Pb.watch_wanted then (
          let s = Pb.watch_of p in
          (* BAGUETTE_PB_COUNT_DIAG (D-0353): the row in the diagnosis, which decides nothing *)
          Pb.cdiag_register s ~id;
          (* BAGUETTE_PB_WAKE=keyed (D-0342): the same watch, its asks answered by the
             engine from the requirements' thresholds. *)
          let watch_keys = if Pb.keys_wanted () then Some (Pb.watch_keys s) else None in
          Propagator.pack ~id ~row ~advise:(Pb.watch_advisor s) ?watch_keys
            (module Pb.Learned_pb_watch : Propagator.S with type t = Pb.wstate)
            s)
        else if !Pb.since_wanted then
          let s = Pb.since_of p in
          Propagator.pack ~id ~row ~advise:(Pb.since_advisor s)
            (module Pb.Learned_pb_since : Propagator.S with type t = Pb.since)
            s
        else
          Propagator.pack ~id ~row
            (module Pb.Learned_pb : Propagator.S with type t = Pb.t)
            p)
      (Pb.of_terms store ~decl ~degree:(degree + bump) (raw_terms t))

(* The declared-domain lookup an [Encoding] provides, in the shape [pb_instance] wants.
   Kept here rather than in [Encoding] because it is this module's question: [Encoding]
   already answers it, it just answers it by raising. *)
let decl_of_encoding enc name =
  (* One lookup (D-0157): [Encoding.domain] raises [Undeclared] exactly when
     [Encoding.is_declared] says no, both reading the same table. *)
  match Encoding.domain enc name with
  | d -> Some d
  | exception Encoding.Undeclared _ -> None

(* ===========================================================================
   INTEGER TERMS: the working row of the single PB analysis (D-0337)
   ===========================================================================

   A row in which a variable's run of order literals with one coefficient is ONE term.
   A SEGMENT [{ name; x; pos; a; b; c }] with [a < b] stands for the [b - a] terms

     c [name >= k]     (pos = true)      or      c ~[name >= k]     (pos = false)

   for [k = a + 1 .. b]. A model row of [int_lin_le] over order-encoded variables is one
   segment per variable, where its expansion ([Linear.pb_row]) is one term per value of
   the declared domain. lib/core/pb_analysis.ml's integer loop (BAGUETTE_PB_TERMS=int)
   holds its working row, the reduced reasons and the combinations in this form, and the
   learned row leaves it through [expand].

   THE INVARIANTS, which make [expand] give exactly the list [make] gives (a solving-side
   form of the same inequality, never a different one; D-0054's split):

     I1  [segs] are sorted by the name as [Lit.compare] sorts it, then by [a]. Within a
         name the ranges are disjoint, so expanding in order gives the literals in
         [Lit.compare]'s order (by name, then by threshold).
     I2  a threshold of a name carries one polarity at most: [c1 [x>=k] + c2 ~[x>=k]] is
         [min c1 c2] (it leaves the degree) plus the difference on one side, which is
         [walk]'s netting and the checker's normalisation.
     I3  two adjacent segments of a name with the same polarity and the same
         coefficient are one: the runs are maximal, so a row has ONE representation.
     I4  every coefficient is >= 1, the degree is [make]'s.

   [atoms] holds the terms that are not order literals ([Eq], [Bit]) as [make] holds
   them; they sort after every [Ge] ([Lit.kind_rank]). [x] is the store variable of the
   name ([Var.to_int]), looked up once when the segment is made, or [-1] when the store
   does not know the name.

   Arithmetic goes through [Checked] wherever [Learned.combine]'s reference does, so a
   row that would overflow raises [Checked.Overflow] here too, and the analysis turns it
   into its [Overflow] fallback. Every function below is checked against its list
   counterpart under BAGUETTE_DEBUG ([expand] then the list function), and
   test/unit/test_learned.ml draws random rows for the same comparisons. *)
module Irow = struct
  type row = t
  type seg = { name : string; x : int; pos : bool; a : int; b : int; c : int }
  type t = { segs : seg array; atoms : term list; degree : int }

  let empty = { segs = [||]; atoms = []; degree = 0 }
  let len (s : seg) = s.b - s.a

  (* The literal of threshold [k] of [s]. *)
  let lit_of (s : seg) k = { Lit.v = Lit.Ge (s.name, k); positive = s.pos }

  (* The number of terms of the expansion. *)
  let length t = Array.fold_left (fun n s -> n + len s) (List.length t.atoms) t.segs
  let name_compare (x : string) y = if x == y then 0 else String.compare x y

  (* D-0344: are two segments of one variable? A segment's [x] is [var_of] of its name in
     the analysis that built it (the store's index, [-1] for a name the store lacks), the
     same function of the name for every segment of one row, so two segments with an index
     are of one variable iff their indices are equal, and one with an index and one without
     are not. Only two without an index compare their names. It replaces [name_compare ...
     = 0] in the hot loops (push, the merge of [combine], [range_of], [cut], [coeff]): the
     names of one variable reach a row as different strings (a model row's, a ladder
     row's, the move's), so the physical test failed and each equal pair cost a
     [String.compare] to its last byte, about 5 % of a run under BAGUETTE_PB_ONLY on
     sudoku p20 (D-0344 section 3). The ORDER of the segments is still the names'. *)
  let[@inline] same_var (s : seg) (u : seg) =
    if s.x >= 0 || u.x >= 0 then s.x = u.x else name_compare s.name u.name = 0

  let[@inline] is_var (s : seg) ~x name =
    if s.x >= 0 || x >= 0 then s.x = x else name_compare s.name name = 0

  (* --------------------------------------------------------------- building *)

  (* A growable buffer of segments that merges a segment into the last one when I3 says
     they are one. Segments are pushed in I1's order. *)
  type buf = { mutable arr : seg array; mutable n : int }

  let dummy = { name = ""; x = -1; pos = true; a = 0; b = 1; c = 1 }
  let buf n = { arr = Array.make (Int.max 4 n) dummy; n = 0 }

  let push bf (s : seg) =
    if s.a < s.b && s.c > 0 then
      if
        bf.n > 0
        &&
        let l = bf.arr.(bf.n - 1) in
        l.b = s.a && l.pos = s.pos && l.c = s.c && same_var l s
      then
        let l = bf.arr.(bf.n - 1) in
        bf.arr.(bf.n - 1) <- { l with b = s.b }
      else (
        if bf.n = Array.length bf.arr then (
          let a = Array.make (2 * bf.n) dummy in
          Array.blit bf.arr 0 a 0 bf.n;
          bf.arr <- a);
        bf.arr.(bf.n) <- s;
        bf.n <- bf.n + 1)

  let contents bf = Array.sub bf.arr 0 bf.n

  (* The pieces of one name given as SIGNED coefficients over the positive literal
     ([s > 0]: [s [x>=k]]; [s < 0]: [|s| ~[x>=k]] with [|s|] taken out of the degree),
     sorted by [a] and disjoint, pushed in normal form. Returns what the degree gains. *)
  let push_signed bf ~name ~x (pieces : (int * int * int) list) =
    List.fold_left
      (fun gain (a, b, s) ->
        if s > 0 then (
          push bf { name; x; pos = true; a; b; c = s };
          gain)
        else if s < 0 then (
          push bf { name; x; pos = false; a; b; c = -s };
          Checked.add gain (Checked.mul (-s) (b - a)))
        else gain)
      0 pieces

  (* Two lists of signed pieces of one name, each sorted and disjoint, swept into the
     elementary pieces of their union: [f lo hi sx sy] for each, [sx] and [sy] the two
     sides' signed coefficients there (0 where a side has nothing). In order. *)
  let sweep (xs : (int * int * int) list) (ys : (int * int * int) list) f =
    let rec go xs ys =
      match (xs, ys) with
      | [], [] -> ()
      | (a, b, s) :: xt, [] ->
          f a b s 0;
          go xt []
      | [], (a, b, s) :: yt ->
          f a b 0 s;
          go [] yt
      | (xa, xb, xv) :: xt, (ya, yb, yv) :: yt ->
          if xb <= ya then (
            f xa xb xv 0;
            go xt ys)
          else if yb <= xa then (
            f ya yb 0 yv;
            go xs yt)
          else if xa < ya then (
            f xa ya xv 0;
            go ((ya, xb, xv) :: xt) ys)
          else if ya < xa then (
            f ya xa 0 yv;
            go xs ((xa, yb, yv) :: yt))
          else
            let e = Int.min xb yb in
            f xa e xv yv;
            go
              (if xb > e then (e, xb, xv) :: xt else xt)
              (if yb > e then (e, yb, yv) :: yt else yt)
    in
    go xs ys

  (* The normal form of a list of signed runs over ANY names, in any order, possibly
     overlapping, plus the atoms, over the signed degree [d]: I1 to I4 established. *)
  let normalise ~(var_of : string -> int) (runs : (string * int * int * int) list)
      (atoms : (int * Lit.t) list) (d : int) : t =
    let cmp (n1, a1, _, _) (n2, a2, _, _) =
      let c = name_compare n1 n2 in
      if c <> 0 then c else Int.compare a1 a2
    in
    (* A row read off a learned row or a model row arrives sorted: one pass says so, and a
       stable sort of a sorted list is that list (D-0348). *)
    let rec sorted = function
      | x :: (y :: _ as rest) -> cmp x y <= 0 && sorted rest
      | [ _ ] | [] -> true
    in
    let runs = if sorted runs then runs else List.stable_sort cmp runs in
    let bf = buf (List.length runs) in
    (* One name at a time: its runs summed into disjoint pieces. *)
    let rec names gain = function
      | [] -> gain
      | (name, _, _, _) :: _ as l ->
          let rec take acc = function
            | (n, a, b, s) :: rest when name_compare n name = 0 ->
                take ((a, b, s) :: acc) rest
            | rest -> (List.rev acc, rest)
          in
          let mine, rest = take [] l in
          let pieces =
            match mine with
            | [ _ ] -> mine (* one run: the sweep gives it back, its sum [0 + s] *)
            | _ ->
                List.fold_left
                  (fun acc p ->
                    let out = ref [] in
                    sweep acc [ p ] (fun lo hi sx sy ->
                        out := (lo, hi, Checked.add sx sy) :: !out);
                    List.rev !out)
                  [] mine
          in
          let x = var_of name in
          names (Checked.add gain (push_signed bf ~name ~x pieces)) rest
    in
    let gain = names 0 runs in
    let am = make atoms 0 in
    {
      segs = contents bf;
      atoms = am.terms;
      degree = Checked.add (Checked.add d gain) am.degree;
    }

  (* A row as a list of [(coefficient, literal)] pairs over [degree], any coefficients
     (a model row's expansion carries negative ones), into the normal form. One pass
     cuts the list into runs of one name, consecutive thresholds and one signed
     coefficient; a model row of [int_lin_le] is one run per variable. *)
  let of_raw ~var_of (raw : (int * Lit.t) list) (degree : int) : t =
    let runs = ref [] and atoms = ref [] and d = ref degree in
    let cur_name = ref "" and cur_a = ref 0 and cur_b = ref 0 and cur_s = ref 0 in
    let flush () =
      if !cur_s <> 0 then runs := (!cur_name, !cur_a, !cur_b, !cur_s) :: !runs;
      cur_s := 0
    in
    List.iter
      (fun (c, (l : Lit.t)) ->
        if c <> 0 then
          match l.Lit.v with
          | Lit.Ge (name, k) ->
              (* [c ~[x>=k]] is [c - c [x>=k]]: signed [-c], degree less [c]. *)
              let s = if l.Lit.positive then c else -c in
              if not l.Lit.positive then d := Checked.sub !d c;
              if !cur_s <> 0 && !cur_name == name && k = !cur_b + 1 && s = !cur_s then
                cur_b := k
              else (
                flush ();
                cur_name := name;
                cur_a := k - 1;
                cur_b := k;
                cur_s := s)
          | Lit.Eq _ | Lit.Bit _ -> atoms := (c, l) :: !atoms)
      raw;
    flush ();
    normalise ~var_of (List.rev !runs) (List.rev !atoms) !d

  let of_learned ~var_of (r : row) : t =
    of_raw ~var_of (List.map (fun tm -> (tm.coeff, tm.lit)) r.terms) r.degree

  (* ------------------------------------------------------------- reading *)

  (* The expansion: exactly the [Learned.t] [make] gives for the same inequality.
     Built from the last term back, so no reversal; constant stack. *)
  let expand (t : t) : row =
    let acc = ref t.atoms in
    for i = Array.length t.segs - 1 downto 0 do
      let s = t.segs.(i) in
      for k = s.b downto s.a + 1 do
        acc := { coeff = s.c; lit = lit_of s k } :: !acc
      done
    done;
    { terms = !acc; degree = t.degree }

  (* The coefficient of the literal [name >= k] at polarity [pos], 0 when absent. [x] is the
     name's index ([is_var], D-0344: no string compared per segment). *)
  let coeff t ~name ~x ~pos k =
    let r = ref 0 in
    Array.iter
      (fun (s : seg) ->
        if s.pos = pos && s.a < k && k <= s.b && is_var s ~x name then r := s.c)
      t.segs;
    !r

  (* The index range [i, j) of [name]'s segments in [t.segs], found from [from] on
     (I1: a name's segments are adjacent). *)
  let range_of t ~from name =
    let n = Array.length t.segs in
    let i = ref from in
    while !i < n && name_compare t.segs.(!i).name name <> 0 do
      incr i
    done;
    let j = ref !i in
    while !j < n && name_compare t.segs.(!j).name name = 0 do
      incr j
    done;
    (!i, !j)

  (* [range_of] from a segment of [t] at [from]: the end [j] of its variable's run
     ([same_var], D-0344). *)
  let run_end t ~from =
    let n = Array.length t.segs in
    let s0 = t.segs.(from) in
    let j = ref (from + 1) in
    while !j < n && same_var t.segs.(!j) s0 do
      incr j
    done;
    !j

  (* --------------------------------------------------------- arithmetic *)

  let signed_pieces mult (segs : seg array) i j =
    let rec go k acc =
      if k < i then acc
      else
        let s = segs.(k) in
        let v = Checked.mul mult s.c in
        go (k - 1) ((s.a, s.b, if s.pos then v else -v) :: acc)
    in
    go (j - 1) []

  (* [ca * p + cb * q] in normal form: [Learned.combine]'s rule, a range at once. On one
     name, each elementary piece of the two rows' boundaries has a constant positive mass
     P and negative mass N, keeps [|P - N|] on the larger side and takes [min P N] times
     its length out of the degree ([walk]'s netting, term by term). *)
  (* THE MERGE GALLOPS over the working row (D-0344). A step adds a reason of a few
     segments to a working row of many, multiplier 1 on the row ([ca = 1]): the merge walked
     every segment of the row, a name comparison and a [push] each, to change the few the
     reason names. Here the row's segments before the reason's next name are found by a
     binary search on the names ([first_from]) and copied as a block: the first through
     [push] (it may merge with what precedes it), the rest as they are, since the row is in
     normal form (no two adjacent segments mergeable, I3) and the first's merge cannot make
     it mergeable with the second (a merged segment keeps the first's sign, coefficient and
     variable, and its end). The same pushes in the same order otherwise, so the same row;
     BAGUETTE_DEBUG compares the result with [Learned.combine]'s as before. *)
  let first_from (p : seg array) i (s : seg) =
    (* the first index in [i, Array.length p) whose name is not before [s]'s *)
    let lo = ref i and hi = ref (Array.length p) in
    while !lo < !hi do
      let m = (!lo + !hi) lsr 1 in
      let u = Array.unsafe_get p m in
      if (not (same_var u s)) && name_compare u.name s.name < 0 then lo := m + 1
      else hi := m
    done;
    !lo

  let copy_block bf (p : seg array) a b =
    if a < b then (
      push bf p.(a);
      let k = b - a - 1 in
      if k > 0 then (
        if bf.n + k > Array.length bf.arr then (
          let arr = Array.make (Int.max (2 * Array.length bf.arr) (bf.n + k)) dummy in
          Array.blit bf.arr 0 arr 0 bf.n;
          bf.arr <- arr);
        Array.blit p (a + 1) bf.arr bf.n k;
        bf.n <- bf.n + k))

  let combine (p : t) (ca : int) (q : t) (cb : int) : t =
    let np = Array.length p.segs and nq = Array.length q.segs in
    let bf = buf (np + nq) in
    let dropped = ref 0 in
    let copy (s : seg) m =
      push bf (if m = 1 then s else { s with c = Checked.mul m s.c })
    in
    let gallop = ca = 1 && 8 * nq < np in
    let rec go i j =
      if i >= np && j >= nq then ()
      else if gallop && j < nq && i < np then (
        (* the row's segments before the reason's next name, as a block *)
        let i' = first_from p.segs i q.segs.(j) in
        if i' > i then copy_block bf p.segs i i';
        if i' < np then go_one i' j else go i' j)
      else if gallop && j >= nq then copy_block bf p.segs i np
      else go_one i j
    and go_one i j =
      if i >= np && j >= nq then ()
      else if j >= nq then (
        copy p.segs.(i) ca;
        go (i + 1) j)
      else if i >= np then (
        copy q.segs.(j) cb;
        go i (j + 1))
      else
        let c =
          if same_var p.segs.(i) q.segs.(j) then 0
          else name_compare p.segs.(i).name q.segs.(j).name
        in
        if c < 0 then (
          copy p.segs.(i) ca;
          go (i + 1) j)
        else if c > 0 then (
          copy q.segs.(j) cb;
          go i (j + 1))
        else
          let name = p.segs.(i).name and x = p.segs.(i).x in
          let i' = run_end p ~from:i and j' = run_end q ~from:j in
          sweep (signed_pieces ca p.segs i i') (signed_pieces cb q.segs j j')
            (fun lo hi sx sy ->
              let pm = Checked.add (Int.max sx 0) (Int.max sy 0)
              and nm = Checked.add (Int.max (-sx) 0) (Int.max (-sy) 0) in
              let m = Int.min pm nm in
              if m > 0 then dropped := Checked.add !dropped (Checked.mul m (hi - lo));
              if pm > nm then push bf { name; x; pos = true; a = lo; b = hi; c = pm - nm }
              else if nm > pm then
                push bf { name; x; pos = false; a = lo; b = hi; c = nm - pm });
          go i' j'
    in
    go 0 0;
    let atoms, adeg =
      match (p.atoms, q.atoms) with
      | [], [] -> ([], 0)
      | _ ->
          let r =
            combine { terms = p.atoms; degree = 0 } ca { terms = q.atoms; degree = 0 } cb
          in
          (r.terms, r.degree)
    in
    let degree =
      Checked.add
        (Checked.sub
           (Checked.add (Checked.mul ca p.degree) (Checked.mul cb q.degree))
           !dropped)
        adeg
    in
    let r = { segs = contents bf; atoms; degree } in
    Debug.check "D-0337: Irow.combine equals Learned.combine on the expansions" (fun () ->
        equal (expand r) (combine_reference (expand p) ca (expand q) cb));
    r

  (* [t] with the terms of [name] at polarity [pos] and thresholds in [(lo, hi]] taken
     out, the degree untouched, and the pieces taken out ([(a, b, c)], in order) with
     their total mass. Not a row in normal form by itself when anything was taken: the
     caller adds the mass back on another threshold ([move]). *)
  let cut t ~name ~x ~pos ~lo ~hi =
    let n = Array.length t.segs in
    let bf = buf (n + 1) and cut = ref [] and mass = ref 0 in
    let one (s : seg) =
      if s.pos <> pos || (not (is_var s ~x name)) || s.b <= lo || hi <= s.a then push bf s
      else
        let a' = Int.max s.a lo and b' = Int.min s.b hi in
        push bf { s with b = a' };
        cut := (a', b', s.c) :: !cut;
        mass := Checked.add !mass (Checked.mul s.c (b' - a'));
        push bf { s with a = b' }
    in
    (* D-0344: only [name]'s run can be cut; the segments before and after it are copied as
       blocks ([first_from], [copy_block]: the same pushes) *)
    let i = first_from t.segs 0 { dummy with name; x } in
    let j = ref i in
    while !j < n && is_var t.segs.(!j) ~x name do
      incr j
    done;
    copy_block bf t.segs 0 i;
    for k = i to !j - 1 do
      one t.segs.(k)
    done;
    copy_block bf t.segs !j n;
    ({ t with segs = contents bf }, List.rev !cut, !mass)

  (* THE MOVE of the analysis's step (D-0337): the terms of [name] at polarity [pos] on
     the thresholds [(lo, hi]] carried onto the threshold [onto], their coefficients
     summed there, the degree unchanged before the netting at [onto]. It is the sum of
     ladder rows [L_w = [x>=w] + ~[x>=w+1] >= 1] at the prefix sums of the moved
     coefficients (lib/core/ladder.ml's step, a range at once), or of the ladder clauses
     [lit \/ ~claim] of D-0328 at the moved coefficients, which add up to the same row.
     Returns the row, the pieces moved and their mass. *)
  let move t ~name ~x ~pos ~lo ~hi ~onto =
    let rest, pieces, mass = cut t ~name ~x ~pos ~lo ~hi in
    if mass = 0 then (t, [], 0)
    else
      let one =
        {
          segs = [| { name; x; pos; a = onto - 1; b = onto; c = mass } |];
          atoms = [];
          degree = 0;
        }
      in
      (combine rest 1 one 1, pieces, mass)
end
