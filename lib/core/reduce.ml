(* reduce.ml: REDUCTION, the step of PB conflict analysis that weakens a reason row and
   divides it so that the literal being resolved on has coefficient 1, as a named,
   swappable component. Two rules are provided, [division] and [round_to_one]; the PB
   analysis of lib/core/pb_analysis.ml is handed one of them ([Search] passes
   [round_to_one]) and never learns which.

   Consistency level: none -- this is not a propagator. Spec section: none yet. The
   governing record is docs/DECISIONS.md D-0044, which decided that the learned object is
   a PB inequality with the clause as its degree-1 case and that the reduction rule is a
   swappable component, and its 2026-09-18 amendment, which made the cut a second
   pluggable axis and said that a guarantee of the first rule is not one of the type.
   Task M2-L5 built this module.

   ---------------------------------------------------------------------------
   What reduction is, and why it is a component rather than a function
   ---------------------------------------------------------------------------

   PB conflict analysis resolves a conflicting row against the REASON row of one of its
   literals. Unlike clause resolution, adding two PB rows does not in general keep the
   result conflicting: the resolvent's slack can go non-negative and the analysis then
   has nothing left to learn from. The fix, from RoundingSat on, is to REDUCE the reason
   first -- derive from it a weaker-but-conflicting-preserving row in which the resolved
   literal has coefficient 1 -- and then resolve.

   D-0044 decided that this step is a named, swappable component and not code inlined
   into the analysis, because the upgrade path is known in advance and is a sequence of
   DOMINANCE results, not benchmark wins: division beats saturation (Elffers &
   Nordström, IJCAI 2018), [round_to_one] beats division, and Lomis et al. (SAT 2025)
   give two further rules at least as strong again. Whoever plugs the next one in should
   not have to touch lib/core/analysis.ml to do it.

   The shape follows lib/core/analysis.ml's [criterion], the swappable rule that chooses
   where the implication graph is cut (M2-L2): a record carrying its own
   [postcondition], with the instances collected in [reductions]. That is deliberate and
   for the same reason -- see "Each reduction carries its own postcondition" below.

   ---------------------------------------------------------------------------
   The two rules, stated exactly
   ---------------------------------------------------------------------------

   Both take a reason row [C = sum a_i l_i >= b], a PIVOT literal [p] of that row (the
   literal the analysis is resolving on -- in a reason, the literal the row propagated),
   and the set of literals FALSIFIED by the assignment as of the propagation. Write
   [d = a_p] for the pivot's coefficient.

     [division]      weaken away EVERY non-falsified literal except the pivot, then
                     divide by [d], rounding up.
     [round_to_one]  weaken away only those non-falsified literals, other than the
                     pivot, whose coefficient is NOT divisible by [d]; then divide by
                     [d], rounding up.

   [round_to_one] weakens a subset of what [division] weakens, so its result is at least
   as strong, and strictly stronger whenever a non-falsified literal's coefficient
   happens to be a multiple of [d]. Worked case, which is test (a):

     C = 3v + 3u + 1w >= 5,  pivot v (d = 3),  u and w not falsified

       division      weakens u and w:  3v >= 1          / 3  ->  v >= 1
       round_to_one  weakens only w:   3v + 3u >= 4     / 3  ->  v + u >= 2

   and [v + u >= 2] is strictly stronger than [v >= 1] over 0-1 variables.

   WHY WEAKENING A NON-FALSIFIED LITERAL IS FREE, which is the whole trick: slack is
   [sum over the NON-falsified terms of a_i, minus b]. Dropping a non-falsified term
   removes [a] from the sum and [a] from the degree, so the slack is unchanged. Dropping
   a FALSIFIED one would remove [a] from the degree only and raise the slack by [a],
   which is how a reduction loses the conflict. Hence: never weaken a falsified literal,
   and never weaken the pivot.

   ---------------------------------------------------------------------------
   Each reduction carries its own postcondition
   ---------------------------------------------------------------------------

   D-0044's amendment made this point for the cut's stopping criterion and it applies here
   unchanged: a guarantee that happens to hold for the rule we implemented first is not a
   property of the TYPE. What both rules here do guarantee is the conflicting invariant --
   the reduced row still propagates the pivot, equivalently still has negative slack once
   the pivot is falsified (these are the same statement; see [propagates]) -- and, for a
   reason that genuinely propagated, slack EXACTLY ZERO with the pivot at coefficient 1.
   That is D-0044's "divide so the reduced reason has slack zero".

   What is NOT shared is how much they keep. [division]'s reduced row mentions nothing
   but the pivot and falsified literals; [round_to_one]'s keeps every non-falsified
   literal whose coefficient is a multiple of the divisor. Each states its own half, so a
   future rule -- saturation, MIR, Lomis et al. -- can state something else without a
   test asserting [round_to_one]'s guarantee about it.

   ---------------------------------------------------------------------------
   How a new rule plugs in without touching the analysis
   ---------------------------------------------------------------------------

   [outcome] carries [derive], a function from the explanation that derives the ORIGINAL
   row to the explanation that derives the REDUCED one. Both rules here build the same
   shape, [Combine ([Term (1, e); Weaken ws], d)] -- D-0044's table read off the ADT --
   but nothing in the type says so. Saturation, for instance, would be [weakened = []],
   [divisor = 1] and [derive = fun e -> Saturate e], and then just another value in
   [reductions]. No signature moves and lib/core/analysis.ml never learns which rule it
   is holding. That example stays hypothetical: [Explanation.t] has no [Saturate]
   constructor, and the task that would have added one (M2-L7) was closed by the user on
   2026-11-19 (D-0050's addendum) because no instance or proof needed it and saturation
   loses to division in the literature.

   NOTHING HERE ADDS A CONSTRUCTOR TO lib/core/explanation.ml, and M2-L5 did not need
   one. That is D-0044's table, confirmed against the code: [Weaken lits] followed by
   [Combine (summands, divisor)] says both rules exactly.

   ---------------------------------------------------------------------------
   [falsified] is a predicate, deliberately, and this module reads no store
   ---------------------------------------------------------------------------

   [view] is shown the row, the pivot and a PREDICATE, and nothing else -- the same line
   lib/core/analysis.ml's [view] draws for the same reason. A reduction that could reach
   the store could read live state and render a derivation as of now rather than as of
   the moment of the propagation, which breaks I-X6 (an explanation reads a snapshot
   taken at the propagation, never live domains). The caller, the PB conflict analysis of
   lib/core/pb_analysis.ml (M2-L6), owns freezing that predicate; this module cannot
   un-freeze it.

   The predicate must be consistent: [falsified l] and [falsified (Lit.negate l)] must
   not both be true. Nothing here checks that -- it is a question about an assignment,
   which is exactly what this module is not shown. *)

module Lit = Baguette_proof.Lit

(* ------------------------------------------------------------------- slack *)

(* Slack of [row] under [falsified]: the sum of the coefficients of the terms that are
   NOT falsified, minus the degree. Negative slack is a conflict; a row propagates a
   literal whose coefficient exceeds the slack.

   [Checked] is used because a reduced row's degree is a difference of sums of
   coefficients, and OCaml's [int] wraps silently: lib/core/checked.ml raises on overflow
   instead, and the cap it places on declared domains at compile time (M1-T23) keeps
   that raise off the normal path. *)
let slack (row : Learned.t) ~(falsified : Lit.t -> bool) : int =
  let sum =
    List.fold_left
      (fun acc (tm : Learned.term) ->
        if falsified tm.lit then acc else Checked.add acc tm.coeff)
      0 (Learned.terms row)
  in
  Checked.sub sum (Learned.degree row)

(* A literal-keyed table through [Lit.equal], never the polymorphic compare, which is
   slower and blind to the type (M11-complexity-T4, D-0144, the task that took the
   quadratic lists out of learning and PB analysis). *)
module Lit_tbl = Hashtbl.Make (struct
  type t = Lit.t

  let equal = Lit.equal
  let hash = Hashtbl.hash
end)

let coeff_of (row : Learned.t) (l : Lit.t) : int option =
  List.find_map
    (fun (tm : Learned.term) -> if Lit.equal tm.lit l then Some tm.coeff else None)
    (Learned.terms row)

(* Does [row] propagate [pivot] under [falsified]?

   The textbook condition is [slack < coeff pivot] with the pivot unassigned, hence not
   falsified. Note that it is the SAME statement as "the row is conflicting once the
   pivot is falsified": falsifying the pivot removes its coefficient from the slack sum,
   so the post-slack is [slack - coeff pivot], and that is negative exactly when the
   condition holds. M2-L5's test (b) asks for both halves; they are one fact, and it is
   written down here rather than left for a reader to rediscover. *)
let propagates (row : Learned.t) ~(pivot : Lit.t) ~(falsified : Lit.t -> bool) : bool =
  (not (falsified pivot))
  && match coeff_of row pivot with None -> false | Some c -> slack row ~falsified < c

(* The slack of [row] on the conflict side, i.e. once [pivot] is falsified too. *)
let slack_with_pivot_falsified (row : Learned.t) ~(pivot : Lit.t)
    ~(falsified : Lit.t -> bool) : int =
  slack row ~falsified:(fun l -> falsified l || Lit.equal l pivot)

(* --------------------------------------------------------------- the component *)

(* What a reduction is shown. The row, the literal to resolve on, and whether a literal
   is falsified -- see the module header on why there is no store here. *)
type view = { row : Learned.t; pivot : Lit.t; falsified : Lit.t -> bool }

(* What it produces.

   [reduced] is the row as data, for the analysis and for tests. [weakened] and [divisor]
   are the same step read as arithmetic: [weakened] is the list of LITERAL AXIOMS to add,
   already in the [(coefficient, literal)] form [Explanation.Weaken] wants, which means
   each entry is the NEGATION of the literal being weakened away (adding [a * ~l] to a
   row carrying [a * l] replaces the term by the constant [a]). [derive] is the proof
   step -- see the module header on why it is a function and not a description. *)
type outcome = {
  reduced : Learned.t;
  weakened : (int * Lit.t) list;
  divisor : int;
  derive : Explanation.t -> Explanation.t;
}

(* A named reduction. [reduce] answers [None] when the rule does not apply at all (the
   pivot is not a literal of the row, or it is falsified, so there is nothing to resolve
   on). [postcondition] is what THIS rule guarantees about its own output -- it is not a
   property of [outcome]; see the module header. *)
type t = {
  name : string;
  reduce : view -> outcome option;
  postcondition : view -> outcome -> bool;
}

(* ------------------------------------------------------------------ the rules *)

(* The derivation both rules build: add the literal axioms, then divide. Skipped
   entirely when there is nothing to do -- [Explanation.combine] refuses an empty
   [Weaken] summand, and a [Combine] of one term divided by 1 is a [pol] line that
   restates its operand, which is a line the proof does not need (the [pol] rules are in
   docs/PROOF-FORMAT.md section 2a). *)
let derivation ~weakened ~divisor (e : Explanation.t) : Explanation.t =
  match (weakened, divisor) with
  | [], 1 -> e
  | [], _ -> Explanation.combine [ Explanation.term 1 e ] divisor
  | ws, _ -> Explanation.combine [ Explanation.term 1 e; Explanation.weaken ws ] divisor

(* [reduce_by ~keep v] is the shared body: weaken away every non-falsified literal other
   than the pivot for which [keep] says no, then divide by the pivot's coefficient. The
   two rules differ in [keep] and in nothing else. *)
let reduce_by ~(keep : divisor:int -> int -> bool) (v : view) : outcome option =
  if v.falsified v.pivot then None
  else
    match coeff_of v.row v.pivot with
    | None -> None
    | Some divisor ->
        let drop, kept =
          List.partition
            (fun (tm : Learned.term) ->
              (not (Lit.equal tm.lit v.pivot))
              && (not (v.falsified tm.lit))
              && not (keep ~divisor tm.coeff))
            (Learned.terms v.row)
        in
        (* Weakening [a * l] away is adding [a * axiom(~l)]: the term becomes the
           constant [a], so the degree drops by [a]. *)
        let weakened =
          List.map (fun (tm : Learned.term) -> (tm.coeff, Lit.negate tm.lit)) drop
        in
        let degree =
          List.fold_left
            (fun acc (tm : Learned.term) -> Checked.sub acc tm.coeff)
            (Learned.degree v.row) drop
        in
        (* The division is Chvátal-Gomory: every coefficient and the degree rounded UP.
           A degree that has fallen to zero or below is a trivially true row, which is
           what a reduction of a row that was not propagating produces; it is returned
           rather than hidden, and the postcondition is what reports it. *)
        let up x = if x <= 0 then 0 else Checked.ceildiv x divisor in
        let reduced =
          Learned.make
            (List.map (fun (tm : Learned.term) -> (up tm.coeff, tm.lit)) kept)
            (up degree)
        in
        Some { reduced; weakened; divisor; derive = derivation ~weakened ~divisor }

(* The conflicting invariant, which is what both rules are for and what M2-L5's test (b)
   pins: the reduced row still propagates the pivot, its slack is exactly zero, and the
   pivot's coefficient is 1. Shared by both [postcondition]s below -- shared because both
   rules happen to guarantee it, not because the type does. *)
let conflicting_invariant_reference (v : view) (o : outcome) : bool =
  propagates o.reduced ~pivot:v.pivot ~falsified:v.falsified
  && slack o.reduced ~falsified:v.falsified = 0
  && slack_with_pivot_falsified o.reduced ~pivot:v.pivot ~falsified:v.falsified < 0
  && coeff_of o.reduced v.pivot = Some 1

(* [conflicting_invariant_reference]'s answer in two reads of the reduced row instead of
   seven (D-0315): the pivot's coefficient, then the slack ONCE.

   The reference is four conjuncts. The first, [propagates], is false without a slack when
   the pivot is falsified or absent, and otherwise computes the slack [s] and asks
   [s < c], [c] the pivot's coefficient. The second asks [s = 0] of the same slack. Once
   both hold, the third is [s - c < 0] with [s = 0] and [c >= 1] (a row's coefficients are
   positive, [Learned.make]), which is true, and its sum is a part of the first one's, so
   it raises nothing the first did not. The fourth is [c = 1]. So the answer is "the pivot
   is not falsified, is in the row, and with [s] its slack, [s < c], [s = 0] and [c = 1]",
   and [s] is computed, through [Checked], exactly when the reference computes it first:
   an overflow raises in the same cases with the same operands. *)
let conflicting_invariant (v : view) (o : outcome) : bool =
  let r =
    (not (v.falsified v.pivot))
    &&
    match coeff_of o.reduced v.pivot with
    | None -> false
    | Some c ->
        let s = slack o.reduced ~falsified:v.falsified in
        s < c && s = 0 && c = 1
  in
  Debug.check "D-0315: Reduce.conflicting_invariant equals its reference" (fun () ->
      Bool.equal r (conflicting_invariant_reference v o));
  r

(* RoundingSat's basic reduction: weaken away everything that is not falsified and not
   the pivot, then divide by the pivot's coefficient. The reduced row mentions the pivot
   and falsified literals only, which is its own half of the postcondition. *)
let division : t =
  {
    name = "division";
    reduce = reduce_by ~keep:(fun ~divisor:_ _ -> false);
    postcondition =
      (fun v o ->
        conflicting_invariant v o
        && List.for_all
             (fun (tm : Learned.term) -> Lit.equal tm.lit v.pivot || v.falsified tm.lit)
             (Learned.terms o.reduced));
  }

(* [round_to_one]'s own half of its postcondition: every non-falsified literal of the row,
   the pivot aside, whose coefficient is a multiple of the divisor is in the reduced row
   at [a / d].

   The reference reads the reduced row's coefficients once into a table, keeping the FIRST
   term per literal as [coeff_of]'s [find_map] does, so every lookup answers what a
   [coeff_of] scan would, and the check is linear in the row. A [coeff_of] scan per term
   of [v.row] was row^2 per elimination; item P2 of D-0140's inventory of costs that grow
   with the run, removed by D-0144. *)
let keeps_multiples_reference (v : view) (o : outcome) : bool =
  let reduced = Lit_tbl.create 64 in
  List.iter
    (fun (tm : Learned.term) ->
      if not (Lit_tbl.mem reduced tm.lit) then Lit_tbl.add reduced tm.lit tm.coeff)
    (Learned.terms o.reduced);
  List.for_all
    (fun (tm : Learned.term) ->
      Lit.equal tm.lit v.pivot || v.falsified tm.lit
      || tm.coeff mod o.divisor <> 0
      ||
      match Lit_tbl.find_opt reduced tm.lit with
      | Some c -> Int.equal c (tm.coeff / o.divisor)
      | None -> false)
    (Learned.terms v.row)

(* The same answer without the table (D-0315), by walking the two rows together. Both are
   in [Learned.make]'s order, strictly increasing by [Lit.compare], so the term of the
   reduced row that carries a literal of the row, if there is one, is the first not below
   it, and no literal is there twice. A row that is not in that order (the record is
   public) gets the reference: the walk checks the order of what its answer rests on, the
   row up to the term it stops at and the whole reduced row. *)
let keeps_multiples (v : view) (o : outcome) : bool =
  let exception Unsorted in
  let rec sorted_from (prev : Lit.t) = function
    | [] -> ()
    | (tm : Learned.term) :: rest ->
        if Lit.compare prev tm.lit >= 0 then raise Unsorted else sorted_from tm.lit rest
  in
  let rec go prev (row : Learned.term list) (red : Learned.term list) =
    match row with
    | [] -> (
        match red with
        | [] -> true
        | tm :: rest ->
            sorted_from tm.lit rest;
            true)
    | tm :: rest -> (
        (match prev with
        | Some p when Lit.compare p tm.lit >= 0 -> raise Unsorted
        | _ -> ());
        (* The reduced row, advanced to its first term not below [tm.lit]. *)
        let rec skip = function
          | (r : Learned.term) :: (next :: _ as more) when Lit.compare r.lit tm.lit < 0 ->
              if Lit.compare r.lit next.lit >= 0 then raise Unsorted else skip more
          | [ r ] when Lit.compare r.lit tm.lit < 0 -> []
          | red -> red
        in
        let red = skip red in
        if Lit.equal tm.lit v.pivot || v.falsified tm.lit || tm.coeff mod o.divisor <> 0
        then go (Some tm.lit) rest red
        else
          match red with
          | r :: more when Lit.equal r.lit tm.lit ->
              if Int.equal r.coeff (tm.coeff / o.divisor) then go (Some tm.lit) rest red
              else (
                sorted_from r.lit more;
                false)
          | [] -> false
          | r :: more ->
              (* The literal is not in the reduced row, PROVIDED the rest of it is in
                 order too. *)
              sorted_from r.lit more;
              false)
  in
  try go None (Learned.terms v.row) (Learned.terms o.reduced)
  with Unsorted -> keeps_multiples_reference v o

(* RoundingSat's stronger reduction: weaken away only the non-falsified literals the
   division would round, i.e. those whose coefficient is not a multiple of the divisor.
   Its own half of the postcondition is that it keeps what [division] throws away --
   every non-falsified literal whose coefficient IS a multiple survives, at coefficient
   [a / d]. A test asserting that is a standing proof that [division]'s clause above is
   [division]'s and not the type's. *)
let round_to_one : t =
  {
    name = "roundToOne";
    reduce = reduce_by ~keep:(fun ~divisor a -> a mod divisor = 0);
    postcondition =
      (fun v o ->
        conflicting_invariant v o
        &&
        let r = keeps_multiples v o in
        Debug.check "D-0315: Reduce.keeps_multiples equals its reference" (fun () ->
            Bool.equal r (keeps_multiples_reference v o));
        r);
  }

(* Every reduction this solver has, in the order D-0044 ranks them, weakest first. A new
   rule is appended here and nothing else changes. *)
let reductions : t list = [ division; round_to_one ]

let find (name : string) : t option =
  List.find_opt (fun r -> String.equal r.name name) reductions

(* [postcondition_holds r v o] is [r]'s own guarantee, asked by name rather than by a
   caller reaching into the record -- the same courtesy lib/core/analysis.ml extends. *)
let postcondition_holds (r : t) (v : view) (o : outcome) : bool = r.postcondition v o

let outcome_to_string (o : outcome) : string =
  Printf.sprintf "%s  [weakened %s, / %d]" (Learned.to_string o.reduced)
    (if o.weakened = [] then "nothing"
     else
       String.concat " "
         (List.map (fun (c, l) -> Printf.sprintf "%d*%s" c (Lit.to_string l)) o.weakened))
    o.divisor
