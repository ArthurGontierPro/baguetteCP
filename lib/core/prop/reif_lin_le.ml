(* int_lin_le_reif:  b <-> (sum_i a_i x_i <= rhs),  and its two-variable specialisation
   int_le_reif (b <-> x <= y).

   Consistency level: BOUNDS (docs/SPEC.md 3.2). Every pruning this instance makes is
   made by [Linear], which is bounds consistent for its own row, and the reifier is a
   bool, which has no interior to be domain consistent about. The level is therefore
   [Linear]'s, unchanged, and nothing here claims more.

   Proof shape (docs/SPEC.md 3.3): none of its own. Every pruning is [Linear]'s
   [Combine] over one of the two reification rows the .opb contains; see
   "Justification" below. The exception is the rung form (the last section of this
   header, D-0314): one order variable against a constant is two binary clauses, and
   every pruning is a [Clause], one `rup` against the clause that states it.

   This is one of the two authors of lib/core/prop/reif.ml's dispatcher. Besides the
   two builtins it names, lib/flatzinc/compile.ml uses it for the GUARD rows of the
   arithmetic family ([Arith.Times_guard], [Div_guard], [Abs_guard]), which report the
   arithmetic builtin instead.

   ---------------------------------------------------------------------------
   The three author pieces, and the two rows that carry five cases
   ---------------------------------------------------------------------------

   lib/core/prop/reif.ml is the dispatcher and its header states the contract: an
   author supplies enforce-hold, enforce-not-hold and entailment, and the dispatcher
   does the collapse and the contrapositive. This author supplies all three out of
   *two ordinary [Linear] instances*, over the two rows lib/proof/encoding.ml's
   [add_int_lin_le_reif_rows] posts:

     FWD   sum a_i x_i  +  K  b  <=  rhs + K       K  = hi - rhs
     BWD  -sum a_i x_i  -  K' b  <=  -rhs - 1      K' = rhs + 1 - lo

     enforce-hold      [Linear] over FWD. With b fixed to 1 the big-M term contributes
                       its full K to the minimum, the slack is exactly the condition's
                       own, and the pass is ordinary bounds propagation on
                       `sum a x <= rhs`.
     enforce-not-hold  [Linear] over BWD. With b fixed to 0 the big-M term contributes
                       nothing and the row is `sum a x >= rhs + 1`, the negation.
     entailment        the SAME two instances, with b unfixed. Then neither row can
                       move a condition variable -- the big-M cushion is by
                       construction exactly the width of the row's own span, so every
                       computed bound lands at or outside the declared one -- and the
                       only term either can push is b itself. FWD pushes hi(b) below 1
                       exactly when min(sum a x) > rhs, which is case 4; BWD pushes
                       lo(b) above 0 exactly when max(sum a x) <= rhs, which is case 3.

   So the five cases are carried by two rows, and the two directions of each row carry
   a case and its own contrapositive. This is why the big-M constants must be the
   smallest that work (D-0053 fixed them so): a larger K would leave slack in the
   cushion, and the entailment pushes above would stop firing at the right moment.

   ---------------------------------------------------------------------------
   Justification
   ---------------------------------------------------------------------------

   There is none of its own, and that is the point. Every pruning here is [Linear]'s,
   justified by [Linear]'s [Combine] (the "weaken, divide, add" derivation of D-0013)
   over [Model_row fwd_id] or [Model_row bwd_id]. Both are rows the .opb actually
   contains, because D-0053 requires a model-stated reifier to be defined in the .opb
   rather than introduced by `red` in the proof. The reifier is just another term of the
   row, so the [Combine] treats it exactly as it treats a condition variable: still at
   its declared bound, weaken it away with an axiom (D-0009); moved by an earlier step,
   cite that step. No new [Explanation] constructor is involved, and none was added.

   The terms handed to [Linear.make] must be the row's own terms. [Linear]'s [Combine]
   cancels each term against the row's coefficient for it, and [Linear.pb_row] hands
   PB conflict analysis (M2-L6) the row as [Linear] believes it, so a term list that
   differed from the .opb row would derive something other than what that row says.
   [k_fwd] and [k_bwd] are therefore passed in from the encoding that posted the rows
   rather than recomputed here, the same discipline, and for the same reason, as
   [~row_id] itself.

   ---------------------------------------------------------------------------
   The rung form: one order variable against a constant (D-0314)
   ---------------------------------------------------------------------------

   When the condition is ONE variable on the order encoding compared with a constant,
   `a x <= rhs` is one rung literal L of x's ladder (`x <= k` is [~x_ge_(k+1)], `x >= k`
   is [x_ge_k]), and the reification is the equivalence b <-> L, which is two binary
   clauses:

     FWD   ~b \/  L
     BWD    b \/ ~L

   lib/flatzinc/compile.ml writes those two clauses in the .opb in place of the big-M
   pair (BAGUETTE_REIF_ROWS=clauses; `bigm` keeps the pair), and [of_clauses] is this
   author over them: the same three pieces out of two [Clause] instances (the clause
   over order literals, lib/core/prop/clause.ml) where [make] takes them out of two
   [Linear] instances. With b at 1 FWD forces L, with b at 0 BWD forces ~L, and with b
   open FWD pushes b to 0 when L is false and BWD pushes it to 1 when L is true. Those
   are the prunings the big-M pair makes over one variable, so the level is still
   BOUNDS and complete for it. What changes is the reason and the proof shape. A
   pruning's reason is the other literal of the clause (the rung, where [Linear] named
   the bound the variable had at that moment), and its justification is the clause
   itself, a `rup` in one step against the row that states it, where [Linear] wrote a
   [Combine] over a row of as many terms as x has rungs. The big-M pair over a ladder
   of w rungs costs the checker w terms to visit on every propagation of x (D-0311,
   section 5.5); the two clauses cost two. A variable on the BITS encoding has no rung
   literal in the .opb and its big-M rows are already short (one term per bit), so it
   keeps [make]. *)

type t = Reif.t

let consistency = Propagator.Bounds
let vars = Reif.vars
let propagate = Reif.propagate

(* [terms] is the condition `sum a_i x_i <= rhs` over the *condition's* variables;
   [reifier] is not among them. [fwd_id]/[bwd_id] and [k_fwd]/[k_bwd] come from
   [Encoding.add_int_lin_le_reif_rows], which posted the two rows these cite.

   Reads each variable's declared domain out of the store through [Linear.make], so it
   inherits that function's requirement: call it before anything has narrowed a
   domain, because a bound fact is a chain of order literals counted from the DECLARED
   bound (D-0010). *)
let make ~fwd_id ~bwd_id ~k_fwd ~k_bwd store terms rhs ~reifier =
  let fwd =
    Linear.make ~row_id:fwd_id store
      (terms @ [ (k_fwd, reifier) ])
      (Checked.add rhs k_fwd)
  in
  let bwd =
    Linear.make ~row_id:bwd_id store
      (List.map (fun (a, x) -> (Checked.neg a, x)) terms
      @ [ (Checked.neg k_bwd, reifier) ])
      (Checked.sub (Checked.neg rhs) 1)
  in
  let both store =
    match Linear.propagate fwd store with
    | Propagator.Conflict c -> Propagator.Conflict c
    | Propagator.Fixpoint -> Linear.propagate bwd store
  in
  (* Each piece is a closure of its own arity, not a partial application of
     [Linear.propagate], so a call through it is one full application (a hot-path
     lever of the file-by-file review, M16-file-review-T2, D-0190, that changed no
     output byte). *)
  Reif.make ~reifier ~positive:true ~vars:(List.map snd terms)
    ~hold:(fun store -> Linear.propagate fwd store)
    ~not_hold:(fun store -> Linear.propagate bwd store)
    ~entail:both store

(* The rung form (the header's last section). [fwd] is the clause `~b \/ L` and [bwd]
   the clause `b \/ ~L`, each built by [Clause.of_lits] from the very literals of the
   .opb row that states it; [x] is the one variable of the condition. Nothing is cited:
   a [Clause] instance explains itself by its own clause. *)
let of_clauses ~fwd ~bwd store ~reifier ~x =
  let both store =
    match Clause.propagate fwd store with
    | Propagator.Conflict c -> Propagator.Conflict c
    | Propagator.Fixpoint -> Clause.propagate bwd store
  in
  Reif.make ~reifier ~positive:true ~vars:[ x ]
    ~hold:(fun store -> Clause.propagate fwd store)
    ~not_hold:(fun store -> Clause.propagate bwd store)
    ~entail:both store

(* The two named faces, in the [Ne] / [Ne.Int_ne] shape: one implementation, and an
   instance reports the builtin the model actually wrote. *)
module Int_lin_le_reif = struct
  type nonrec t = t

  let name = "int_lin_le_reif"
  let consistency = consistency
  let vars = vars
  let propagate = propagate
end

module Int_le_reif = struct
  type nonrec t = t

  let name = "int_le_reif"
  let consistency = consistency
  let vars = vars
  let propagate = propagate
end
