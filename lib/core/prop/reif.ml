(* The reification dispatcher: the shared half of every reified constraint, to which an
   author adds three pieces (roadmap M3-T4). Not a propagator family of its own: the
   authors are lib/core/prop/reif_lin_le.ml and lib/core/prop/reif_lin_eq.ml, and their
   headers carry the consistency level and the proof shape. The file's second half is
   the RUNG PIECE (D-0314), the piece both authors use when the condition is one order
   variable against a constant; it has its own header, below the dispatcher.

   A reified constraint is  b <-> C  for a Boolean [b] (the REIFIER) and a condition [C]
   over integer variables. The reifier is an ordinary `var bool`, order-encoded on
   [0, 1] like every Boolean (D-0007). A reification the model states is defined by two
   big-M rows in the .opb, not by a `red` step in the proof (D-0053: `red` cannot give
   a reifier the model already constrains its meaning), so there is no new naming
   scheme. Written out as propagation rules it is five cases:

     1. [b] is true                  -> enforce C
     2. [b] is false                 -> enforce ~C
     3. C is entailed by the domains -> [b] is true
     4. C is refuted by the domains  -> [b] is false
     5. none of the above            -> nothing

   The reified linear builtins (M3-T2) need this for a linear inequality AND for a
   linear equality, and this module exists so that is two authors and not ten cases.
   An author supplies three pieces (enforce-hold, enforce-not-hold, entailment), and
   this module supplies the collapse and the contrapositive:

     - the COLLAPSE is [propagate] below: it reads the reifier once and runs *at most
       one* of the three. Cases 1 and 2 are the two enforcement pieces; cases 3, 4 and
       5 are the entailment piece, which is the only one that may move the reifier.
     - the CONTRAPOSITIVE is the pairing: case 3 is the contrapositive of case 2 (if
       [b] were false we would be enforcing ~C, which the domains already refute) and
       case 4 of case 1. An author never writes either contrapositive; it writes the
       forward form and gets the reverse one from the position its piece sits in here.

   [r_positive] carries the one further collapse the builtins need. `int_ne_reif` is
   `int_eq_reif` with the reifier's meaning inverted, so rather than a second author
   the dispatcher holds the POLARITY of the reification literal: [true] means the
   condition holds when [b] = 1, [false] that it holds when [b] = 0. Nothing else in
   this file, and nothing in either author, mentions the difference.

   ---------------------------------------------------------------------------
   What the three pieces are allowed to be, and why they are closures
   ---------------------------------------------------------------------------

   An author's three pieces are [Store.t -> Propagator.result], which is the signature
   of [Propagator.propagate] itself, because the common author piece is an existing
   propagator over an existing row, not new code. lib/core/prop/reif_lin_le.ml's
   enforce-hold is [Linear.propagate] over the big-M row `sum a x + K b <= rhs + K`; its
   enforce-not-hold is [Linear.propagate] over the other one. Neither re-implements bounds
   propagation and neither hand-builds a [pol]: they inherit [Linear]'s [Combine] (the
   "weaken, divide, add" derivation of D-0013), which is the justification this
   reification needs, because the big-M row IS the reification row the .opb carries
   (lib/proof/encoding.ml, [add_int_lin_le_reif_rows]).

   The dispatch is still not redundant with the rows. The obvious alternative, "register
   both rows as two ordinary propagators", would be CORRECT: at b unfixed neither big-M
   row can prune a condition variable, so running them unconditionally prunes exactly the
   same values. What it would lose is the five cases as a THING IN THE CODE -- there would
   be no place where case 3 and case 2 are visibly the same fact read in two directions,
   no place for an author that is not two rows, and no [r_positive]. The equality author
   (lib/core/prop/reif_lin_eq.ml) is exactly such an author: its enforce-not-hold is a
   value-consistent disequality pass whose explanation is a [Clause], not a [pol] over a
   cited row, and its entailment piece pushes the reifier from a nogood. A dispatcher that
   only knew how to run rows could not hold it.

   ---------------------------------------------------------------------------
   Consistency, attribution, and the PB row
   ---------------------------------------------------------------------------

   This module declares NO consistency level, because it has no propagation of its own
   to declare one for. The level is the author's, stated in the author's header and
   carried by each named face the author exports ([Reif_lin_le.Int_le_reif] is Bounds,
   [Reif_lin_eq.Int_eq_reif] Value). docs/SPEC.md 3.2 requires the level per
   propagator, and a dispatcher that declared one would be declaring something about
   code it does not contain. The proof shape is likewise the author's (docs/SPEC.md 3.3,
   docs/PROOF-FORMAT.md section 4's `int_lin_le_reif` and `int_eq_reif` rows).

   ATTRIBUTION. A sub-propagator called from here changes domains through the ordinary
   [Store] mutators, which stamp whichever instance [Engine] said was running. That is
   this dispatcher's instance, not the inner [Linear]'s, because the inner one was never
   registered with the engine and has no id. It is also the right answer: the model
   wrote `int_le_reif`, so a trace line or an attribution failure should say
   `int_le_reif`. The same rule gives [Ne.Int_ne] its own name over [Ne], and
   lib/core/prop/clause.ml one face per Boolean builtin over one propagator. Nothing here
   calls [Store.with_running].

   NO PB ROW. [Propagator.pb_row] is left at its default [None]: an instance here stands
   for TWO rows at least, and a [pb_row] is a promise to reproduce exactly one (the PB
   row an instance exposes is the .opb row itself, D-0054). lib/flatzinc/compile.ml
   therefore packs these without [~row:], and PB conflict analysis (M2-L6) falls back to
   1UIP clause learning for a conflict this instance reports. That is what [Search]'s
   fallback rate counts, and is the same answer [Ne] gives for the same
   reason. The rows are not thereby uncitable: each inner [Linear.t] names its own with
   [Explanation.Model_row], so every [pol] this instance's prunings emit is still
   anchored to a row the .opb actually contains.

   IDEMPOTENCE AT THE INTERFACE (I-P2: run again at the engine's fixpoint, a propagator
   changes nothing). [propagate] re-dispatches once if the entailment piece has just
   fixed the reifier, and only then. That is bounded by
   construction: the reifier is a bool, so it can be fixed at most once, and the second
   pass takes an enforcement branch which cannot move it again.

   For BOTH authors shipped today the second pass provably prunes nothing, so the
   re-dispatch is not load-bearing. Case 3
   fires because the current domains already entail the condition, so enforce-hold has
   nothing left to take away from them; case 4 fires because they already refute it, so
   enforce-not-hold has nothing either. The equality author's case 3 is stronger
   still, firing only with every condition variable fixed. The re-dispatch is a guard
   for a future author whose entailment test is cheaper than its enforcement, not a
   path this suite exercises; even without it nothing would be lost but a queue
   round-trip, since the reifier is in [vars] and the engine re-wakes on it.

   COST. A run reads the reifier once ([decided], a constant
   constructor, no [Domain.value] option) and then costs what the author's piece costs:
   for [Reif_lin_le] one or two [Linear] runs, O(n) each. The dispatcher builds no
   closure per run, and the authors hand it closures of their own arity rather than
   partial applications. Both properties come from the file-by-file review of the
   propagators' hot paths (M16-file-review-T2, D-0190), whose levers changed no output
   byte. *)

module Domain = Domain
module Store = Store

type t = {
  r_b : Var.t;
      (* The reifier. [Compile] has already checked it is a `var bool`; [make] checks
         again, for the hand-built callers every unit test is. *)
  r_positive : bool;
  r_vars : Var.t list; (* the condition's variables, without the reifier *)
  r_hold : Store.t -> Propagator.result;
  r_not_hold : Store.t -> Propagator.result;
  r_entail : Store.t -> Propagator.result;
}

let make ~reifier ~positive ~vars ~hold ~not_hold ~entail store =
  let d = Store.get store reifier in
  if Domain.lo d <> 0 || Domain.hi d <> 1 then
    invalid_arg
      (Printf.sprintf
         "Reif.make: `%s` is declared over %s, but a reifier must be a `var bool`, i.e. \
          the order encoding on [0, 1] (docs/DECISIONS.md D-0007)."
         (Store.name store reifier) (Domain.to_string d));
  {
    r_b = reifier;
    r_positive = positive;
    r_vars = vars;
    r_hold = hold;
    r_not_hold = not_hold;
    r_entail = entail;
  }

(* The reifier first: it is the variable the engine will most often have just moved. *)
let vars t = t.r_b :: t.r_vars

(* Whether the reification literal is decided, and which way. This is the only place
   [r_positive] is read. A constant constructor read off [Domain.is_fixed] and
   [Domain.lo] allocates nothing, and [decided] and [go] are top-level, so a run builds
   no closure. (It used to be [Some true] / [Some false] / [None] built from
   [Domain.value]'s [Some v], two allocations per run of every reified constraint;
   M16-file-review-T2.) *)
type decision = Holds | Fails | Open

let decided t store =
  let d = Store.get store t.r_b in
  if not (Domain.is_fixed d) then Open
  else if Domain.lo d = 1 = t.r_positive then Holds
  else Fails

let rec go t store again =
  match decided t store with
  | Holds -> t.r_hold store
  | Fails -> t.r_not_hold store
  | Open -> (
      match t.r_entail store with
      | Propagator.Conflict c -> Propagator.Conflict c
      | Propagator.Fixpoint -> (
          (* The contrapositive just landed: the entailment piece decided the
             reifier, so the matching enforcement piece has not run yet. *)
          match decided t store with
          | (Holds | Fails) when again -> go t store false
          | Holds | Fails | Open -> Propagator.Fixpoint))

let propagate t store = go t store true

(* ---------------------------------------------------------------------------
   The RUNG PIECE (D-0314): a guarded bound of one order variable, which is a clause
   ---------------------------------------------------------------------------

   When the condition of a reification is ONE variable on the order encoding compared
   with a constant, each of its guarded rows says "if the reifier is at this value then
   x >= k" (or "then x <= k"), and over the order encoding that is a clause of two
   literals, the reifier's and ONE rung of x's ladder:

     [b <> on]  \/  [x >= k]          or          [b <> on]  \/  [x <= k]

   lib/flatzinc/compile.ml writes that clause in the .opb in place of the big-M row over
   the whole ladder (its section "the rung form of a reification" has the rule and what
   it leaves alone), and a [rung] is that row as an author piece: both authors
   (lib/core/prop/reif_lin_le.ml, lib/core/prop/reif_lin_eq.ml) build their pieces out of
   it where they build them out of [Linear] instances over the big-M rows. It lives here,
   beside the dispatcher, because it is the one thing the two authors share.

   WHAT IT DOES is what [Linear] does on the big-M row it replaces, case for case (the
   row is `x + K b <= k + K`, or its mirror image, with K the smallest constant that
   works):

     b at [on],  bound literal false   conflict                (the row's slack < 0)
     b at [on],  bound literal open    x is moved to the bound (the row prunes x)
     b open,     bound literal false   b is moved off [on]     (the row prunes b)
     otherwise                         nothing

   test/unit/test_prop.ml ([test_d0314_rung_form]) compares the two on every box of a
   small variable. So the consistency level is the author's, unchanged.

   THE REASON a step records is [Linear]'s too, by default ([Bound]): the reifier's
   value, or the bound x HAS when the piece runs (`x >= 7` although the clause needed
   only `x >= 4`). With the same prunings and the same facts the search is the one the
   big-M rows give, node for node, which is what lets the two forms be compared on the
   checker alone. [Rung] records the clause's own literal instead (`x >= 4`), the
   weakest fact that forces the step, so a learned clause that resolves through it is
   more general and the search differs (BAGUETTE_REIF_REASON=bound|rung, measured in
   D-0314).

   THE JUSTIFICATION is a [Clause]: the claim and the negation of the facts the step
   recorded, so the two halves of a pruning are about the same thing by construction
   (D-0026). Under [Rung] that clause is the row itself. Under [Bound] it is the row
   with its rung replaced by the bound x had, which follows from the row and one walk
   along the ladder. Either way the trace line is RUP against the row and the ladder,
   and a line that cites this step's derivation gets a `rup` of that clause. No row id
   is kept, because nothing is cited: a clause states its own content (the reason
   lib/core/prop/clause.ml gives for the same choice), and no [Explanation] constructor
   is added. The thunk closes over the facts, which are values, and never over the
   store (I-X6). *)

module Lit = Baguette_proof.Lit

type rung_reason = Bound | Rung

type rung = {
  g_b : Var.t;
  g_bname : string;
  g_on : int; (* the reifier's value at which the clause enforces the bound *)
  g_x : Var.t;
  g_xname : string;
  g_dlo : int; (* x's DECLARED bounds, frozen at [rung] (D-0010) *)
  g_dhi : int;
  g_ge : bool; (* the bound: `x >= g_k` when true, `x <= g_k` when false *)
  g_k : int;
  g_reason : rung_reason;
}

(* [on] is the reifier's value at which `x >= k` ([at_least]) or `x <= k` is enforced.
   Reads x's declared domain out of the store, so it inherits [Linear.make]'s
   requirement: call it before anything has narrowed a domain. The bound must be one
   the ladder has a rung for, which is to say neither entailed nor refuted by the
   declared domain; lib/flatzinc/compile.ml posts those cases as constants. *)
let rung ~reason store ~reifier ~on ~x ~at_least k =
  let d = Store.get store x in
  let dlo = Domain.lo d and dhi = Domain.hi d in
  if (at_least && (k <= dlo || k > dhi)) || ((not at_least) && (k < dlo || k >= dhi)) then
    invalid_arg
      (Printf.sprintf "Reif.rung: `%s %s %d` is not a rung of %s, declared over %d..%d"
         (Store.name store x)
         (if at_least then ">=" else "<=")
         k (Store.name store x) dlo dhi);
  if on <> 0 && on <> 1 then invalid_arg "Reif.rung: the reifier's value is 0 or 1";
  {
    g_b = reifier;
    g_bname = Store.name store reifier;
    g_on = on;
    g_x = x;
    g_xname = Store.name store x;
    g_dlo = dlo;
    g_dhi = dhi;
    g_ge = at_least;
    g_k = k;
    g_reason = reason;
  }

let rung_guard_off g =
  if g.g_on = 1 then Lit.bool_false g.g_bname else Lit.bool_true g.g_bname

let rung_bound g = if g.g_ge then Lit.ge g.g_xname g.g_k else Lit.le g.g_xname g.g_k

(* The clause, which is the .opb row: lib/flatzinc/compile.ml writes the row from this
   list, so the row and the piece cannot state different things. *)
let rung_lits g = [ rung_guard_off g; rung_bound g ]

(* The reifier sits at [on]. *)
let rung_guard_fact g =
  if g.g_on = 1 then Reason.at_least ~name:g.g_bname ~decl:0 1
  else Reason.at_most ~name:g.g_bname ~decl:1 0

(* The bound literal is false: under [Bound] the bound x has ([Linear]'s fact for the
   term, [Reason.bound_for_coeff]'s case split), under [Rung] the rung itself. *)
let rung_false_fact g dx =
  if g.g_ge then
    Reason.at_most ~name:g.g_xname ~decl:g.g_dhi
      (match g.g_reason with Bound -> Domain.hi dx | Rung -> g.g_k - 1)
  else
    Reason.at_least ~name:g.g_xname ~decl:g.g_dlo
      (match g.g_reason with Bound -> Domain.lo dx | Rung -> g.g_k + 1)

(* claim \/ ~facts, built when asked for. [facts] is a list of values. *)
let rung_justified ~concludes ~claim facts =
  Reason.because ~concludes facts
    (Explanation.deferred (fun () ->
         Explanation.clause (claim @ List.map Lit.negate (Reason.lits_of_facts facts))))

let rung_result = function
  | Store.Conflict e -> Propagator.Conflict e
  | Store.Changed | Store.Unchanged -> Propagator.Fixpoint

let run_rung g store =
  let dx = Store.get store g.g_x in
  let falsified = if g.g_ge then Domain.hi dx < g.g_k else Domain.lo dx > g.g_k in
  let db = Store.get store g.g_b in
  if Domain.is_fixed db then
    if Domain.lo db <> g.g_on then Propagator.Fixpoint
    else if falsified then
      (* x's fact first, then the reifier's: the order of the big-M row's terms. *)
      Propagator.Conflict
        (Store.conflict store
           (rung_justified ~concludes:None ~claim:[]
              [ rung_false_fact g dx; rung_guard_fact g ]))
    else if g.g_ge then
      if Domain.lo dx >= g.g_k then Propagator.Fixpoint
      else
        rung_result
          (Store.set_lo store g.g_x g.g_k
             (rung_justified
                ~concludes:(Some (Reason.at_least ~name:g.g_xname ~decl:g.g_dlo g.g_k))
                ~claim:[ rung_bound g ]
                [ rung_guard_fact g ]))
    else if Domain.hi dx <= g.g_k then Propagator.Fixpoint
    else
      rung_result
        (Store.set_hi store g.g_x g.g_k
           (rung_justified
              ~concludes:(Some (Reason.at_most ~name:g.g_xname ~decl:g.g_dhi g.g_k))
              ~claim:[ rung_bound g ]
              [ rung_guard_fact g ]))
  else if falsified then
    let facts = [ rung_false_fact g dx ] in
    if g.g_on = 1 then
      rung_result
        (Store.set_hi store g.g_b 0
           (rung_justified
              ~concludes:(Some (Reason.at_most ~name:g.g_bname ~decl:1 0))
              ~claim:[ rung_guard_off g ]
              facts))
    else
      rung_result
        (Store.set_lo store g.g_b 1
           (rung_justified
              ~concludes:(Some (Reason.at_least ~name:g.g_bname ~decl:0 1))
              ~claim:[ rung_guard_off g ]
              facts))
  else Propagator.Fixpoint
