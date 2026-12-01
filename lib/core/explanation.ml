(* Explanations: HOW THE CHECKER IS CONVINCED that a value could be removed -- the
   derivation, as a cutting-planes expression the proof layer renders into `pol` and
   `rup` lines (lib/core/justify.ml does the rendering).

   This is the design centre of the project. Read docs/SPEC.md section 3.3 and
   docs/ARCHITECTURE.md section 4 before changing it.

   The contract -- the two halves of a pruning, the rule on constructors, and the types
   with what each constructor means -- is in explanation.mli (M22-review-T8, D-0293).

   The sections below take the constructors in the order a reader meets them:
     [Model_row], [Combine] and its summands [Term] and [Weaken]: the derivation of a
       bound (D-0013);
     [Decision]: an assumption of the search, never citable;
     [Defining]: the summand that cites the line establishing a literal;
     [Linear_term]: a term of a linear row as the snapshot it read, rendered for the
       order or the bits encoding;
     [Resolve]: resolution on a choice encoding's selectors in one `pol`;
     [Deferred]: computed only when asked;
   then the memory rules: a written thunk releases its tree, a row's citation is one
   shared block, and a run of row citations is one [Rows] summand (D-0275: [combine] keeps
   its summands in a canonical form whose every reader reads the run it abbreviates, so
   the proof is the same bytes; "runs of row citations", above [combine]); and, for what
   the hash-consing table keeps (D-0277), a node's citation at coefficient 1 is one block
   kept in its [cite] field ("a citation of a node is one shared block", above [term]), a
   written clause's literals and a written [Weaken]'s pairs are a pool's ("a written
   clause's literals are SHARED", above [table]), both once the table is large
   ([share_from]), and the bits arm lets go of a linear row's flat tree once its line is
   written ([forget]); and a written [Combine]'s summands are an array, the list it was
   built with until then (D-0284, "a written [Combine]'s summands are an ARRAY", above
   [combine]). [Clause],
   [Linear] and [Cut] are the first constructors, kept for their single-row uses; their
   comments in the type say what each renders to.

   -------------------------------------------------------------------------------
   [Model_row], [Combine], [Weaken]: the derivation of a bound (D-0013, M1-T12)
   -------------------------------------------------------------------------------

   D-0013 verified, against the checker, the actual derivation a bounds conflict at
   the root needs: weaken every *other* variable out of the model row with literal
   axioms (sound per D-0009 -- an axiom can never assert a bound, but it *can* weaken
   one away), or, where that variable sits at a bound some earlier step already
   derived, cite that derivation's id instead; then divide by the pushed variable's
   own coefficient. [Linear] and [Cut] cannot say this (nor could [Trivial], deleted
   since, see the next section):

     - [Linear] carries literals but no constraint id, so it cannot cite "the id that
       already established this bound" (D-0009).
     - [Cut] has two multipliers and no divisor, so it cannot express the division,
       which the first records on bound facts (D-0010, D-0011) had left out.
     - Nothing distinguishes "still at the declared bound, weaken it away" from
       "sitting at a bound some earlier step derived, cite that id" -- D-0013's whole
       point is that these are different operations with a different source.

   [Combine (summands, divisor)] is one [pol] step: every summand added, then (unless
   [divisor = 1]) divided. A [summand] is either [Term (c, e)] -- recursively emit
   [e], the way [Cut] already does, and cite its id scaled by [c] -- or [Weaken lits]
   -- a sum of individually-scaled *literal axioms*, which cancel a term whose
   variable is still sitting at its declared bound. [Weaken] is not a [t]: it is not
   a value anyone can point at and say "this holds", only a piece of arithmetic valid
   solely inside a [Combine]'s sum, which is exactly the D-0009 distinction made
   structural instead of a convention someone has to remember.

   [Model_row id] names a row explicitly because a [Combine] can cite an explanation
   another propagator *instance* built. The deleted [Trivial] meant "whatever
   [ctx.model_id] currently points at", a single ambient pointer good for exactly one row
   at a time, and D-0011 (one propagator instance, one model row) had already found that
   two instances justify against two different rows. A [Combine] can legitimately hold, in
   one tree, an explanation this instance built (whose own base is its own row) *and* a
   cited explanation another instance built earlier (whose base is *that* instance's row)
   -- two different rows, resolved simultaneously, which one mutable ambient pointer
   cannot do. [Model_row id] names the row explicitly and renders to [id] directly, no
   lookup, so each instance's own base survives being embedded inside someone else's
   derivation.

   -------------------------------------------------------------------------------
   [Decision], and why there is no [Trivial] (M1-T31, M1-T50, D-0037)
   -------------------------------------------------------------------------------

   [Decision lit] is the order literal the search assumed: an assumption, not a
   consequence of any row. Two consequences follow, and both are the point:

   - **It has no constraint id, and never will.** Nothing in the proof establishes a
     decision. D-0009 is why: a [pol] cannot assert a literal (a bare literal in one
     is the trivial axiom [lit >= 0]) and a [rup] cannot derive one that is not a
     consequence. The decisions enter the proof in exactly one place, negated, in the
     branch's nogood -- D-0018 and lib/core/trace.ml's header say so already. A
     [Decision] is therefore not citable, and [term]/[cut] below refuse to build a
     summand out of one rather than leaving [Justify] to discover it.
   - **It is not silent.** Its [lits] is [[lit]], so a reason set that rests on a
     decision names it. A reason that named nothing there would make a learned clause
     unsound (D-0035).

   [Justify.ctx] has no [model_id] field at all: the ambient row is not "discouraged", it
   is unrepresentable. Every row a derivation names, it names with [Model_row].

   History in one paragraph: until M1-T31 and M1-T50 a constructor [Trivial] meant "the
   model constraint itself justifies this", with two producers, [Linear.make] without a
   [row_id] (now impossible, [~row_id] is required) and search.ml's two decision pushes.
   For a decision that sentence is false, and calling it [Trivial] let [Justify.emit]
   answer [ctx.model_id ()] and emit `pol <own row> <own row> +`, a proof step that did
   not say what the explanation said (M1-T50). [Trivial]'s [lits] was [[]], the silent
   omission above. D-0037 deleted it.

   -------------------------------------------------------------------------------
   [Defining], and why it is a SUMMAND (D-0009, M4-T7)
   -------------------------------------------------------------------------------

   D-0009's sentence is "a bound fact in a [pol] needs a constraint id, not a literal",
   and until M4-T7 this type could say only the first half of it. [Weaken lits] puts a
   bare literal into a [pol] as the TRIVIAL AXIOM [l >= 0] -- which asserts nothing and,
   arithmetically, cancels the term at the cost of one unit of degree per copy.
   [Defining (c, l)] is the other half: [c] copies of the id of the line that
   ESTABLISHES [l], which cancels the same term and KEEPS the degree. The two are the
   same shape of arithmetic with the two different sources D-0013 says are different
   operations, and they now sit next to each other instead of one of them being a gap.

   It is a [summand] and not a [t], for exactly the reason [Weaken] is: it is a piece of
   arithmetic valid only inside a [Combine]'s sum, not a value anyone can point at and
   say "this holds". Nobody may [emit] it on its own, no [Cut] may take it as an
   operand, and conflict analysis never has to decide what a bare one means.

   THE LINE IT CITES IS ALWAYS A UNIT, by construction: [Justify] resolves it through
   [defining_lit], which is [defining_line] on the one-literal clause, and states [l]
   outright as a unit if no line has. That is what makes it sound to cancel with, and it
   is also the whole difference from the [Explanation.clause [lit]] stand-in M4-T1 used,
   whose cost D-0061 recorded. A [Clause] summand may cite a clause of any width, whose
   cancellation does NOT behave, which is why lib/core/search.ml's [rests_on_a_clause]
   conservatively refuses to let a root conflict rest on one; a [Defining] cites a unit,
   the cancellation is exact, and the row really does come out contradicting. The stand-in
   was the right arithmetic wearing the wrong label, and the label is what the search
   reads.

   WHO MAY BUILD ONE. A caller must know that [l] is a consequence of the MODEL, not of
   a decision -- a unit line for a decision-established bound would be a false claim and
   the checker would refuse it (rightly). lib/core/prop/alldiff.ml's test is the level at
   which the bound was established ([Store.lo_support] / [Store.level_of_index]), not the
   level the solver is at now, which is the difference between "sound only at level 0"
   and "sound for anything the root fixpoint established, at any level".

   -------------------------------------------------------------------------------
   [Linear_term]: ONE summand for a term of a linear row, carrying the term's SNAPSHOT
   rather than its rendering (D-0132, M8-bits-encoding-T2)
   -------------------------------------------------------------------------------

   A term of a linear row reaches the derivation as what [Linear] READ -- its coefficient,
   its name, its declared bounds, the bound value at the snapshot and the explanations
   that bound rests on -- and lib/core/justify.ml renders it for whichever encoding the
   variable is on. D-0132 section 2.4 is this constructor's decision record (it grew
   D-0130 section 8's [Weaken_declared], designed for the declared and assumed cases
   only, to cover the cited case too).

   Why a snapshot and not a rendering: what a term contributes to the D-0013 derivation
   was, until M8-bits-encoding-T2, decided by [Linear] at construction: a [Weaken] of the
   full declared-range axiom chain when the bound it read was the declared one or rested
   on a decision, one [Term] per cited explanation otherwise. Both renderings spell the
   ORDER encoding -- the chain is Theta(w) literals named `x_ge_v`, and a [Term] expects
   the cited line to be D-0013's full-range row -- and a variable on the BITS encoding has
   neither: no `x_ge_v` in the .opb, and a cited line that is a clause over atoms. So a
   term is now carried as what [Linear] READ -- its coefficient, its name, its declared
   bounds, the bound value at the snapshot and the explanations that bound rests on -- and
   the TWO renderings live in lib/core/justify.ml: the order arm renders a [Linear_term]
   exactly as it rendered the [Weaken]/[Term] it replaces (the `pol` text at `--bits-above
   none` is byte-identical, the determinism gate holds it), and the bits arm cites the
   term's bridge ([Encoding.ensure_atom]) or bound line ([Encoding.bound_lines]) once,
   whatever the width. The substrate contract of D-0130 section 3.1 (no propagator may
   name a variable's representation) holds as a type: no field here names one, and nothing
   in lib/core/prop/ can spell a bit.

   [Weaken], [Term] and [Defining] stay, with their other producers: the enumerating
   families (alldiff, gcc, element, cumulative), which are order-only by D-0130
   section 3.4, and [Pb_analysis]'s reductions.

   -------------------------------------------------------------------------------
   [Resolve]: the sum of saturated derivations -- resolution on a choice encoding's
   selectors, in one `pol` (D-0134, M8-bits-encoding-T3)
   -------------------------------------------------------------------------------

   A family whose order encoding is one clause row per VALUE (maxmin, D-0095) cannot post
   those rows over a bits variable (its atoms do not exist when the .opb is closed, D-0130
   section 3.4), so over bits it posts one big-M SELECTOR row per operand and a clause
   over the selectors, and a pruning that was one row restated becomes a derivation: each
   selector row plus the bounds it reads, saturated to a clause on its selector, the
   clauses summed with the selector clause, saturated. [Resolve] is that shape as data: a
   list of derivations to saturate and sum. It is the first constructor whose parts'
   [Linear_term]s include the CLAIM variable, carrying the negation of the claim as the
   bound assumed, because the claim is cancelled inside every part and not left over as
   the one term a [Combine] divides and then closes with the pruned variable's atom.
   D-0134 section 2.2 is this constructor's decision record.

   -------------------------------------------------------------------------------
   [Deferred]: computed only when asked
   -------------------------------------------------------------------------------

   [Deferred] exists because most prunings are never asked for a reason. Computing a full
   explanation eagerly for every pruning is the standard way to make a proof-logging
   solver an order of magnitude slower than its unlogged sibling. Forcing memoises: a
   reason can be demanded more than once during conflict analysis.

   -------------------------------------------------------------------------------
   Releasing a written thunk (D-0168, M11-complexity-T13)
   -------------------------------------------------------------------------------

   Once [Justify.emit] has written a thunk's derivation, the thunk records the line
   ([line]: the id, the level, and what [Justify] needs to tell whether the line is still
   on the page) and drops its tree (until M11-complexity-T15 the memo cells that emission
   made for nodes the closure BUILT were taken out with it; since T15 every node carries
   its own line). Until then the tree stayed reachable from [forced], from the closure
   [force] put in place of the original, and from the memo's keys, for as long as the
   trail entry stood: 1.16 GB of all_different derivations on 2011_black-hole_9 at node 40
   (D-0166 section 4). The release is D-0166 section 5's option B, chosen by D-0167 item
   6.

   Why every proof byte is the same, reader by reader:

   - A later [emit] of the thunk. The memo answered it (or its forced head) with the id
     for as long as no wipe had reached the level it was written at; the line answers
     under exactly that condition ([Justify.live]).
   - [emit] after that level was wiped. The same physical tree used to be written again,
     every cell of it gone with the wipe. Now the closure is forced again and that tree
     is written. It is the same derivation because a thunk closes over a SNAPSHOT (I-X6);
     under BAGUETTE_DEBUG every release forces the closure a second time and refuses to
     go on unless [same_derivation] holds, and every later forcing is compared with the
     original, which a released thunk then keeps. The memo answers the two trees alike
     because a node of the tree either is CAPTURED -- a value the closure did not build,
     like another entry's eager explanation, held physically by both forcings -- and
     carries its own line, so it is found as before; or is BUILT, new at every forcing
     and reachable from nothing but its tree, so that no lookup can present it again.
   - [lits] (the D-0026 agreement walk, under BAGUETTE_DEBUG), [Pb_analysis.cited_ids],
     and the readers that match on a forced head: [force] forces a released thunk again,
     without memoising, and they read the same derivation.

   M11-complexity-T15 removed what T13 needed to tell CAPTURED from BUILT nodes (a frame
   recording every build while a thunk was forced, and a second forcing at the release
   when the tree might hold a node the closure had not built): that split existed to
   take a released tree's memo cells out of a table, and since T15 a node's line is a
   field of the node, so no table holds a node and there is nothing to take out. T13
   measured, and the sentence stays true, that a thunk is not the only shared node of a
   derivation (39 captured cells on the suite: an eager [Combine] the trace had already
   written as another entry's line); with the line on the node that sharing needs no
   bookkeeping, since the node is the same value for every derivation that holds it.

   -------------------------------------------------------------------------------
   A row's citation is shared, and what keeps a written tree alive (D-0223,
   M21-memory-T3)
   -------------------------------------------------------------------------------

   [model_row id] and [term 1 (model_row id)] return ONE block per id for the ids the
   writer had handed out when [Justify.create] ran (the .opb's rows and the proof's opening
   lines): the citations a counting family's derivation is made of (one per ladder rung it
   walks) cost their list cell, not eight words. The bytes are the same by construction,
   see [cite_row].

   What D-0223 found holding written trees (99 % of tdtsp_10_53's live heap, D-0218) is
   not the hash-consing table but a WRAPPER: a thunk whose closure returns another
   thunk ([Element]'s [justified]). Forcing the wrapper memoises the tree on the INNER
   thunk, the release above drops the wrapper's copy only, and the wrapper's closure
   keeps the inner thunk for the life of the trail entry. Not memoising the inner thunk
   frees it, but a released wrapper is written again after a wipe, and the tree rebuilt
   then finds lines the kept one did not: fewer `pol` lines, other bytes, and the
   closure's cost again. D-0223 measures that rule and leaves it to the user. *)

module Lit = Baguette_proof.Lit

type t =
  | Decision of Lit.t
    (* An assumption the search made: [lit] holds *because we said so*, on this
       branch only. Nothing derives it, so it has no constraint id and can never be
       a [pol] operand -- see the module header. *)
  | Clause of {
      mutable lits : Lit.t list;
      mutable line : line;
      hid : int;
      mutable cite : summand;
    }
    (* These literals together imply the pruning. Renders to rup. *)
  | Linear of {
      terms : (int * Lit.t) list;
      rhs : int;
      mutable line : line;
      hid : int;
      mutable cite : summand;
    }
    (* sum a_i l_i >= b. Renders to pol over the model constraint. *)
  | Cut of {
      e1 : t;
      e2 : t;
      c1 : int;
      c2 : int;
      mutable line : line;
      hid : int;
      mutable cite : summand;
    }
    (* Linear combination: c1 * e1 + c2 * e2, the cutting-planes workhorse. Kept for
       existing single-row uses; D-0013's cross-row, divided combination is
       [Combine], below -- see the module header. *)
  | Model_row of int
    (* The id (a Baguette_proof.Writer.cid) of a model constraint already loaded by
       the checker's [f] rule, named explicitly rather than resolved through
       whatever [ctx.model_id] happens to point at right now. See the module
       header. *)
  | Combine of {
      mutable pieces : summand list;
      mutable packed : summand array;
          (* the canonical summands, in order (D-0284): in [pieces], the list [combine]
             was handed, until the node enters the hash-consing table, then in [packed],
             an array of exactly as many, and [pieces] is [[]]. Exactly one of the two is
             non-empty. Read them through [summands_iter] and its siblings; see "a written
             [Combine]'s summands are an ARRAY" above [combine]. *)
      divisor : int;
      mutable line : line;
      hid : int;
      mutable cite : summand;
    }
    (* sum of summands, then divide by the int (>= 1; 1 means "do not divide" --
       Justify skips emitting a division step rather than a no-op "1 d"). One
       [Combine] is one [pol] step (D-0013). *)
  | Resolve of { parts : t list; mutable line : line; hid : int; mutable cite : summand }
    (* M8-bits-encoding-T3, D-0134 section 2.2: the SUM of the listed derivations, each
       first saturated to the clause it derives (a [Combine] is summed, divided and
       saturated; a [Model_row] is cited as it stands), saturated again -- resolution on
       the literals that cancel between them, as ONE `pol` step. The literals that
       cancel are a choice encoding's selectors: maxmin's `b_i -> m <= x_i` rows summed
       with `\/ b_i` (and, by the same shape, int_lin_ne's A/B pair on `_neN`). The
       clause it derives is the union of its parts' literals less the cancelled pairs,
       and every part's [Linear_term] is read for that clause -- including the one that
       carries the NEGATION of the claim as the bound it assumed (section 2.3): no atom
       is added for the claim at the end, unlike a [Combine]'s bits rendering. Rendered
       by the bits arm ([Justify.emit_bits_pruning]) as an entry's trace line; a bare
       [Justify.emit] meets one only as a CITATION from an order-arm derivation and
       answers the line stating the clause it derives (D-0134 section 5). *)
  | Deferred of thunk
(* Computed only if actually needed.

   M11-complexity-T15 (the DAG spike): the five constructors a line is written for
   ([Clause], [Linear], [Cut], [Combine], [Resolve]) carry that line ([line]: [No_line]
   until [Justify] writes one, the same record a thunk keeps) and an identity [hid] (its
   content hash; 0 under BAGUETTE_HASHCONS=0, see "hash-consing" below). The memo that was
   a table in [Justify] keyed by physical identity is this field: a node remembers its own
   line, so a lookup is a field read and nothing outside the node holds it. Build them
   through the smart constructors; a pattern reads the fields it needs and ends in [_].

   [cite] (D-0277, M21-memory-T3): the ONE [Term (1, node)] block every citation of this
   node at coefficient 1 shares, made by the first [term 1 node] and read by every later
   one ([no_cite] until then). It is not content: no reader, key or equality looks at it
   (see "a citation of a node is one shared block", above [term]). *)

and summand =
  | Term of int * t
    (* coeff * (recursively emit this explanation and cite its resulting id). *)
  | Weaken of (int * Lit.t) list
    (* sum of coeff_i * axiom(lit_i): weakens a variable's contribution out of the
       row it is added to. See the module header -- never meaningful outside a
       [Combine]'s summand list. *)
  | Defining of int * Lit.t
    (* coeff * the id of the line that ESTABLISHES this literal -- D-0009's missing
       half, resolved by [Justify.defining_lit] and always a UNIT line. Cancels the
       same term [Weaken] would and keeps the degree. Like [Weaken], it is not a [t]:
       see the module header. *)
  | Linear_term of linear_term
  (* One term of [Linear]'s row, as the snapshot it took of it (M8-bits-encoding-T2,
     D-0132 section 2.4 -- the module header says why). Like [Weaken] and [Defining] it
     is not a [t]; it is rendered only inside a [Combine]. *)
  | Rows of { first : int; last : int }
(* D-0275 (M21-memory-T3): a RUN of row citations at coefficient 1, [Term (1, Model_row
   first)], [Term (1, Model_row (first + s))], ..., [Term (1, Model_row last)], with the
   step [s] = +1 when [first < last] and -1 when [first > last]; never fewer than two
   rows. It is how [combine] stores what a counting family cites when it walks a ladder,
   one rung after the next, and it stands for exactly that sequence of [Term]s: every
   reader renders, cites, hashes and compares it as the run it abbreviates. Built only by
   [combine] (and the run builder [cite_rows]); see "Runs of row citations" below. *)

and linear_term = {
  lt_coeff : int; (* the row's own coefficient on this variable; never 0 *)
  lt_name : string; (* the FlatZinc identifier, frozen (a reason must be spellable) *)
  lt_decl_lo : int;
  lt_decl_hi : int;
  lt_value : int;
      (* the bound the row read at the snapshot: lo for [lt_coeff >= 0], hi otherwise
         (D-0013's case split, [Reason.bound_for_coeff]) *)
  lt_cited : t list;
      (* the derivations that bound rests on -- the entry that moved it and any hole its
         settle walked over (M1-T44) -- or [] when it is the declared bound or rests on a
         decision (I-X9's exception: weakened over its declared range, the trace line
         carries the claim) *)
}

and thunk = {
  mutable forced : t option;
  compute : unit -> t;
      (* the ORIGINAL closure, never replaced: a released thunk is forced again through
         it (M11-complexity-T13, D-0168) *)
  mutable mark : int;
  mutable line : line;
  tid : int; (* M11-complexity-T15: the identity a hash-consed parent hashes it by *)
}
(* [mark]: the walk that last visited this thunk ([lits] below). A thunk is the shared
   node of a derivation that matters -- a trail entry's explanation is one thunk cited by
   every later derivation that rests on it (an eager explanation can be shared too, see
   "releasing a written thunk" above) -- so marking thunks is what makes a walk linear in
   the DAG rather than exponential in its depth of sharing. Found on 2010_depot_placement
   under BAGUETTE_DEBUG, where [Store.agreement_holds] walks every pruning's derivation:
   a 60 s run was still walking after 22 h, all of it in [lits].

   [line]: the line [Justify.emit] wrote for this thunk, once it has written one, and
   then [forced] is [None] for good: the thunk is RELEASED (see the section on releasing
   below). *)

(* The line a released thunk's derivation was written as: its constraint id, the
   writer's level when it was written, and what [Justify] needs to tell whether that line
   is still on the page ([epoch], [owner]: its own wipe count and its own identity, so a
   line written through one [Justify.ctx] is never cited by another). This module only
   stores it; [Justify] alone writes and reads it. *)
and line = No_line | Line of { cid : int; level : int; epoch : int; owner : int }

type expl = t

(* A node's [cite] before its first citation at coefficient 1 (D-0277): a constant block,
   never a [Term], so [term] tells it apart by its constructor. *)
let no_cite = Weaken []

(* A [Combine]'s summands, in order, from whichever of its two fields holds them (D-0284):
   the readers outside this module go through these and never name the fields. *)
let combine_only f = invalid_arg ("Explanation." ^ f ^ ": not a Combine")

let summands_iter f = function
  | Combine { pieces = []; packed; _ } -> Array.iter f packed
  | Combine { pieces; _ } -> List.iter f pieces
  | _ -> combine_only "summands_iter"

let summands_exists f = function
  | Combine { pieces = []; packed; _ } -> Array.exists f packed
  | Combine { pieces; _ } -> List.exists f pieces
  | _ -> combine_only "summands_exists"

let summands_for_all f = function
  | Combine { pieces = []; packed; _ } -> Array.for_all f packed
  | Combine { pieces; _ } -> List.for_all f pieces
  | _ -> combine_only "summands_for_all"

(* As a list: the build's own list, or one made from the array. *)
let summands_list = function
  | Combine { pieces = []; packed; _ } -> Array.to_list packed
  | Combine { pieces; _ } -> pieces
  | _ -> combine_only "summands_list"

(* ------------------------------------------------------ hash-consing

   Every node a line can be written for is HASH-CONSED when it is built: a node whose
   content equals a node whose line is on the page IS that node, so an identical
   derivation built twice is one value, its line is written once and every later build
   cites it ([Justify.memoized]). It replaces D-0158's share mode, which found the same
   lines by rendering every miss: here the identical node is found at its build and its
   emission is one field read. The key is SHALLOW: the constructor, its integers and
   literals, and every operand by its own identity ([hid] for a node, [tid] for a thunk,
   the id for a [Model_row]), which is sound because the operands are themselves
   hash-consed, so two equal operands are one value. The table holds the written nodes
   only (see [table]). This is D-0172 (M11-complexity-T15), which built item J1 of the
   complexity inventory, D-0140.

   A node's [hid] is its content hash (D-0192, M16-file-review-T4), computed once at its
   build, so every later lookup of the node ([hc_written], [hc_wipe]) hashes it in one
   read; equality still compares the operands by identity. The table and its two walks
   are written out ([Hc], [summands_hash], [same_summands]) rather than built from
   [Hashtbl.Make] and [List.fold_left]/[List.equal] over closures. The answers are the
   same, so the bytes are: 2011_cyclic-rcpsp_easy_6 with the proof, whose alldiff hands
   this module 2.27 M [Combine] builds and 51 M summands in 2 000 nodes (2.0 M of them
   identical to a written node), went from 52.7 to 47.3 G instructions, the same proof.

   ON BY DEFAULT (D-0172, decided by the orchestrator on the user's delegation, D-0167
   item 3). BAGUETTE_HASHCONS=0 turns it off for comparison: [hid] and [tid] are then 0,
   nothing is hashed, every build is a value of its own and each copy writes its own line,
   which is the proof main wrote before D-0172 byte for byte. [set_hashcons] is the same
   switch for a test. *)
let hashcons =
  ref (match Sys.getenv_opt "BAGUETTE_HASHCONS" with Some "0" -> false | _ -> true)

let stats_on =
  match Sys.getenv_opt "BAGUETTE_MEMO_STATS" with
  | Some ("1" | "true" | "yes" | "on") -> true
  | _ -> false

let hid_counter = ref 0

let fresh_hid () =
  if !hashcons || stats_on then (
    incr hid_counter;
    !hid_counter)
  else 0

let mix h x = (h * 31) + x

let lit_hash (l : Lit.t) =
  let k, x, v =
    match l.Lit.v with
    | Lit.Ge (x, v) -> (0, x, v)
    | Lit.Eq (x, v) -> (1, x, v)
    | Lit.Bit (x, i) -> (2, x, i)
  in
  mix (mix (mix (Hashtbl.hash x) v) k) (Bool.to_int l.Lit.positive)

let[@inline] operand_id = function
  | Clause r -> r.hid
  | Linear r -> r.hid
  | Cut r -> r.hid
  | Combine r -> r.hid
  | Resolve r -> r.hid
  | Deferred th -> th.tid
  | Model_row i -> mix 4 i
  | Decision l -> lit_hash l

let[@inline] same_operand a b =
  a == b || match (a, b) with Model_row i, Model_row j -> i = j | _ -> false

let same_terms = List.equal (fun (c, l) (d, m) -> c = d && Lit.equal l m)

let same_summand s t =
  match (s, t) with
  | Term (c, a), Term (d, b) -> c = d && same_operand a b
  | Weaken ls, Weaken ms -> same_terms ls ms
  | Defining (c, l), Defining (d, m) -> c = d && Lit.equal l m
  | Linear_term r, Linear_term q ->
      r.lt_coeff = q.lt_coeff && r.lt_value = q.lt_value && r.lt_decl_lo = q.lt_decl_lo
      && r.lt_decl_hi = q.lt_decl_hi
      && String.equal r.lt_name q.lt_name
      && List.equal same_operand r.lt_cited q.lt_cited
  | Rows r, Rows q -> r.first = q.first && r.last = q.last
  | _ -> false

(* M16-file-review-T4 (D-0192): the two walks a lookup makes over a [Combine]'s summands,
   written as loops. They were [List.fold_left] and [List.equal] over a closure, one
   [caml_apply2] and two calls per summand; alldiff's derivations hand this module 51 M
   summands in 2 000 nodes of 2011_cyclic-rcpsp_easy_6. A summand physically shared by
   the two lists is equal without being read. *)
let summand_hash h = function
  | Term (c, e) -> mix (mix (mix h 1) c) (operand_id e)
  | Weaken ls -> List.fold_left (fun h (c, l) -> mix (mix h c) (lit_hash l)) (mix h 2) ls
  | Defining (c, l) -> mix (mix (mix h 3) c) (lit_hash l)
  | Linear_term r ->
      List.fold_left
        (fun h e -> mix h (operand_id e))
        (mix (mix (mix (mix h 4) (Hashtbl.hash r.lt_name)) r.lt_coeff) r.lt_value)
        r.lt_cited
  | Rows { first; last } -> mix (mix (mix h 6) first) last

(* Over a packed node's ARRAY (D-0284): the same fold, element by element in order, as the
   list walks below, so the same hash and the same answer. *)
let summands_hash h (a : summand array) =
  let h = ref h in
  for i = 0 to Array.length a - 1 do
    h :=
      match Array.unsafe_get a i with
      | Term (c, e) -> mix (mix (mix !h 1) c) (operand_id e)
      | s -> summand_hash !h s
  done;
  !h

let same_summands (a : summand array) (b : summand array) =
  let n = Array.length a in
  n = Array.length b
  &&
  let rec go i =
    i = n
    ||
    match (Array.unsafe_get a i, Array.unsafe_get b i) with
    | Term (c, x), Term (d, y) -> c = d && same_operand x y && go (i + 1)
    | s, t -> (s == t || same_summand s t) && go (i + 1)
  in
  go 0

(* The same walks over a node's [pieces] (D-0284): a build is hashed on its list, and
   compared, list against array, with the written nodes, whose summands are packed. The
   same folds, element by element in order, so the same hash and the same answer whatever
   field each side holds its summands in. *)
let rec summands_hash_l h = function
  | [] -> h
  | Term (c, e) :: rest -> summands_hash_l (mix (mix (mix h 1) c) (operand_id e)) rest
  | s :: rest -> summands_hash_l (summand_hash h s) rest

let same_summands_l (l : summand list) (b : summand array) =
  let n = Array.length b in
  let rec go i = function
    | [] -> i = n
    | s :: rest -> (
        i < n
        &&
        match (s, Array.unsafe_get b i) with
        | Term (c, x), Term (d, y) -> c = d && same_operand x y && go (i + 1) rest
        | s, t -> (s == t || same_summand s t) && go (i + 1) rest)
  in
  go 0 l

let rec same_summands_ll a b =
  match (a, b) with
  | [], [] -> true
  | Term (c, x) :: a', Term (d, y) :: b' ->
      c = d && same_operand x y && same_summands_ll a' b'
  | s :: a', t :: b' -> (s == t || same_summand s t) && same_summands_ll a' b'
  | _ -> false

(* Two nodes' summand sequences, each from the field that holds it ([same_summand] is
   symmetric, so a list against an array is one walk either way round). *)
let same_sequence xl xa yl ya =
  match (xl, yl) with
  | [], [] -> same_summands xa ya
  | l, [] -> same_summands_l l ya
  | [], l -> same_summands_l l xa
  | l, m -> same_summands_ll l m

let rec parts_hash h = function
  | [] -> h
  | e :: rest -> parts_hash (mix h (operand_id e)) rest

let rec same_parts a b =
  match (a, b) with
  | [], [] -> true
  | e :: a', f :: b' -> same_operand e f && same_parts a' b'
  | _ -> false

(* The content hashes, one per constructor a line is written for: the constructor, its
   integers and literals, and every operand by its [operand_id]. *)
let clause_hash lits = List.fold_left (fun h l -> mix h (lit_hash l)) 1 lits land max_int

let linear_hash terms rhs =
  List.fold_left (fun h (c, l) -> mix (mix h c) (lit_hash l)) (mix 2 rhs) terms
  land max_int

let cut_hash e1 e2 c1 c2 =
  mix (mix (mix (mix 3 c1) c2) (operand_id e1)) (operand_id e2) land max_int

let combine_hash summands divisor = summands_hash (mix 5 divisor) summands land max_int

let combine_hash_l summands divisor =
  summands_hash_l (mix 5 divisor) summands land max_int

let resolve_hash parts = parts_hash 7 parts land max_int

(* M16-file-review-T4 (D-0192): a node's [hid] IS its content hash, computed once when it
   is built. It was a counter, an identity, and the table hashed the node's content at
   every lookup, five times over for a node that is written and wiped (its build, the two
   lookups of [hc_written] and the two of [hc_wipe]). An operand's [hid] serves its parent's
   hash as the counter did: two operands that are one value have one [hid]. Two DIFFERENT
   values may now share one -- the twins of a content written twice, [hc_written] below --
   and their parents' hashes then collide, which [hc_equal] tells apart, since it compares
   operands by identity as before. 0 when hash-consing is off (unless the stats are on),
   as before: nothing is hashed. *)
let hashing () = !hashcons || stats_on

(* A node built while hash-consing was off has [hid] 0 (a test switches with
   [set_hashcons]); its content hash is computed when asked, so it hashes as it did. *)
let content_hash e =
  match e with
  | Clause r -> clause_hash r.lits
  | Linear r -> linear_hash r.terms r.rhs
  | Cut r -> cut_hash r.e1 r.e2 r.c1 r.c2
  | Combine { pieces = []; packed; divisor; _ } -> combine_hash packed divisor
  | Combine { pieces; divisor; _ } -> combine_hash_l pieces divisor
  | Resolve r -> resolve_hash r.parts
  | Model_row _ | Decision _ | Deferred _ -> 0

(* [x.hid <> y.hid] with both nonzero: two contents hashed apart, unequal. *)
let[@inline] apart (h : int) (k : int) = h <> k && h <> 0 && k <> 0

(* Equal content: the constructor, its integers and literals, the operands by identity. *)
let hc_equal a b =
  a == b
  ||
  match (a, b) with
  | Clause x, Clause y -> (not (apart x.hid y.hid)) && List.equal Lit.equal x.lits y.lits
  | Linear x, Linear y ->
      (not (apart x.hid y.hid)) && x.rhs = y.rhs && same_terms x.terms y.terms
  | Cut x, Cut y ->
      (not (apart x.hid y.hid))
      && x.c1 = y.c1 && x.c2 = y.c2 && same_operand x.e1 y.e1 && same_operand x.e2 y.e2
  | Combine x, Combine y ->
      (not (apart x.hid y.hid))
      && x.divisor = y.divisor
      && same_sequence x.pieces x.packed y.pieces y.packed
  | Resolve x, Resolve y -> (not (apart x.hid y.hid)) && same_parts x.parts y.parts
  | _ -> false

let hc_hash e =
  let h = operand_id e in
  match e with
  | (Clause _ | Linear _ | Cut _ | Combine _ | Resolve _) when h <> 0 -> h
  | _ -> content_hash e

(* M16-file-review-T4 (D-0192): the table is written out here rather than taken from
   [Hashtbl.Make], whose code calls [equal] and [hash] as unknown closures ([caml_apply2]
   for every bucket entry compared). Buckets of nodes, at most one node of a content (the
   only writer is [hc_enter], which replaces), doubled when it holds twice as many nodes
   as buckets, as [Hashtbl] does. It is never iterated, so its layout reaches no byte. *)
module Hc = struct
  (* [epoch] counts the times a node LEFT the table: a wipe that took one out, a
     twin that replaced it, a reset. Adding a node displaces no node of another content,
     so a node seen in the table at an epoch is still there while the epoch has not
     moved ([reuse_epoch], [rebuilds_to], "reusing a build" below, D-0216). *)
  type tbl = { mutable buckets : t list array; mutable size : int; mutable epoch : int }

  let create n = { buckets = Array.make n []; size = 0; epoch = 0 }
  let length t = t.size
  let index t h = h land (Array.length t.buckets - 1)

  let reset t =
    t.buckets <- Array.make 4096 [];
    t.size <- 0;
    t.epoch <- t.epoch + 1

  let find_opt t e =
    let rec go = function
      | [] -> None
      | x :: r -> if hc_equal e x then Some x else go r
    in
    go t.buckets.(index t (hc_hash e))

  let mem t e = Option.is_some (find_opt t e)

  let resize t =
    let old = t.buckets in
    let b = Array.make (2 * Array.length old) [] in
    t.buckets <- b;
    Array.iter
      (List.iter (fun x ->
           let i = index t (hc_hash x) in
           b.(i) <- x :: b.(i)))
      old

  (* [e] in the place of the node of its content, or added. *)
  let replace t e =
    let i = index t (hc_hash e) in
    let rec take = function
      | [] -> None
      | x :: r -> (
          if hc_equal e x then Some r
          else match take r with Some r' -> Some (x :: r') | None -> None)
    in
    match take t.buckets.(i) with
    | Some rest ->
        t.buckets.(i) <- e :: rest;
        t.epoch <- t.epoch + 1
    | None ->
        t.buckets.(i) <- e :: t.buckets.(i);
        t.size <- t.size + 1;
        if t.size > 2 * Array.length t.buckets then resize t

  (* [e] itself out, if it is the node of its content. *)
  let remove_node t e =
    let i = index t (hc_hash e) in
    if List.memq e t.buckets.(i) then (
      t.buckets.(i) <- List.filter (fun x -> x != e) t.buckets.(i);
      t.size <- t.size - 1;
      t.epoch <- t.epoch + 1)

  (* [e] itself is the node of its content in the table. *)
  let holds t e = List.memq e t.buckets.(index t (hc_hash e))
end

(* The table holds the nodes whose LINE is on the page, by the content of the node, and
   only those. [Justify] enters a node when it writes its line ([hc_written], at the
   writer's level) and takes it out when that level is wiped ([hc_wipe]), so a build
   whose content equals a written node returns that node, and [Justify] cites its line.
   Two other scopings were tried and measured, and both are wrong for a reason worth
   keeping:

   - a WEAK table (a node stays while anything reaches it): the answer then depends on
     whether the collector has run, and the proof's bytes moved with every allocation
     anywhere (the same run with BAGUETTE_MEMO_STATS on wrote a different proof);
   - a table scoped by the STORE's level at the build: it never answers, because the
     identical rebuilds come after the level that built the first copy was undone, while
     the first copy's line, written at a shallower level, is still on the page
     (2013_rcpsp_11 at 300 nodes: 0 identical builds found, against 67 264 with the weak
     table).

   What the table answers is a function of the lines on the page, so the bytes are a
   function of the search. *)

(* A written clause's literals are SHARED (D-0277, M21-memory-T3): when a [Clause] enters
   the table, each literal of it is replaced by the pool's literal of the same content,
   so the clauses the table keeps hold one [Lit.t] (and one [Lit.pbvar]) per distinct
   literal. On 2020_whirlpool_d29 at node 75 the table's 2.89 M clauses held 5.78 M
   literal records, 48 bytes each, for 101 200 distinct literals: all_different's pairs,
   rebuilt with fresh literals by every pruning (D-0274) and kept for their line.

   Why the bytes are the same: a [Lit.t] is immutable and compared by [Lit.equal] or by
   structure everywhere (the renderers, the claim index's packed words, [hc_equal]'s
   [List.equal Lit.equal]); no reader asks for a literal's identity. The list is replaced
   by an equal list, and [hid] is the content hash, unchanged. Only a clause entering the
   table pays (a hash per literal); a build that the table answers, or that is never
   written, is untouched. The pool is content only, so it may be emptied at any time; it
   is, once it holds [lit_pool_cap] literals, which bounds what it keeps alive. *)
module Lit_pool = Hashtbl.Make (struct
  type t = Lit.t

  let equal = Lit.equal
  let hash l = lit_hash l land max_int
end)

let lit_pool : Lit.t Lit_pool.t = Lit_pool.create 1024
let lit_pool_cap = 1 lsl 20

let pooled l =
  match Lit_pool.find_opt lit_pool l with
  | Some p -> p
  | None ->
      if Lit_pool.length lit_pool >= lit_pool_cap then Lit_pool.reset lit_pool;
      Lit_pool.add lit_pool l l;
      l

let rec all_pooled = function [] -> true | l :: r -> pooled l == l && all_pooled r

(* The same for a written [Combine]'s [Weaken] summands (D-0277): each (coefficient,
   literal) pair is the pool's pair of that content, its literal the pool's literal. On
   whirlpool d29 at node 75 the table's [Weaken]s held 2.83 M pairs over 48 415 distinct
   literals (alldiff's literal axioms of single-holder values, D-0274 rule 3), 68 MB of
   pairs and 136 MB of literals. A [Weaken] is compared by [same_terms], by content, and
   rendered by content, so an equal list is the same summand; only a [Combine] holding a
   [Weaken] with a pair not yet pooled has that summand replaced, in its own array (D-0284),
   by an equal one. *)
module Pair_pool = Hashtbl.Make (struct
  type t = int * Lit.t

  let equal (c, l) (d, m) = c = d && Lit.equal l m
  let hash (c, l) = mix (lit_hash l) c land max_int
end)

let pair_pool : (int * Lit.t) Pair_pool.t = Pair_pool.create 1024

let pooled_pair ((c, l) as p) =
  match Pair_pool.find_opt pair_pool p with
  | Some q -> q
  | None ->
      if Pair_pool.length pair_pool >= lit_pool_cap then Pair_pool.reset pair_pool;
      let q = if pooled l == l then p else (c, pooled l) in
      Pair_pool.add pair_pool q q;
      q

let rec all_pairs_pooled = function
  | [] -> true
  | p :: r -> pooled_pair p == p && all_pairs_pooled r

(* A written [Combine]'s summands are its own array (D-0284, [pack] runs first), so a
   [Weaken] with a pair not yet pooled is replaced IN PLACE by an equal one holding the
   pool's pairs. *)
let share_lits = function
  | Clause r -> if not (all_pooled r.lits) then r.lits <- List.map pooled r.lits
  | Combine r ->
      Array.iteri
        (fun i -> function
          | Weaken ps when not (all_pairs_pooled ps) ->
              r.packed.(i) <- Weaken (List.map pooled_pair ps)
          | _ -> ())
        r.packed
  | Linear _ | Cut _ | Resolve _ | Decision _ | Model_row _ | Deferred _ -> ()

(* A [Combine] entering the table moves its summands from its list to its array (D-0284):
   the same sequence, in order. *)
let pack = function
  | Combine ({ pieces = _ :: _ as l; _ } as r) ->
      r.packed <- Array.of_list l;
      r.pieces <- []
  | _ -> ()

(* THE TABLES OF ONE SOLVE (M22-review-T11, D-0297): the hash-consing table and its index of
   the written nodes by level. A [Justify.ctx] owns one
   ([For_justify.fresh_tables], called by [Justify.create], which makes it the current
   one); [cur] points at the tables in use, so two solves in one process, each with its
   own context, share no node through them. Until D-0297 these were three process-wide
   values. The literal and pair pools above stay process-wide: they are content-only and
   may be emptied at any time, so sharing them between solves changes nothing. Every
   lookup reads [!cur], one load more than the global did: measured within +0.03 %
   instructions per node on the scaling lane and +0.015 % on five lane instances. *)
type solve_tables = { tbl : Hc.tbl; mutable by_level : t list array; mutable hi : int }

let new_tables () = { tbl = Hc.create 4096; by_level = Array.make 64 []; hi = -1 }
let cur = ref (new_tables ())

let fresh_tables () =
  let t = new_tables () in
  cur := t;
  t

(* WHEN the memory rules of D-0277 apply: once the table holds [!share_from] written nodes.
   They are content only, so applying them or not changes no byte, and what they save is
   proportional to the table: on whirlpool d29 (4.27 M nodes at node 75) 1.3 GB, on a run
   whose table stays small a few MB, for a cost per node that is not small there (costas13,
   free search with the proof, +0.85 % instructions per node with the rules always on, a
   table of a few thousand nodes). A ref so that a test can apply them to a small table. *)
let share_from = ref (1 lsl 16)
let[@inline] sharing () = Hc.length !cur.tbl >= !share_from

let rec hc_written e level =
  let twin_at_or_below =
    match Hc.find_opt !cur.tbl e with
    | Some x when x != e -> (
        match x with
        | Clause { line = Line { level = l; _ }; _ }
        | Linear { line = Line { level = l; _ }; _ }
        | Cut { line = Line { level = l; _ }; _ }
        | Combine { line = Line { level = l; _ }; _ }
        | Resolve { line = Line { level = l; _ }; _ } ->
            l <= level
        | _ -> false)
    | _ -> false
  in
  (* Two nodes of one content are both written when the second was built before the first
     was written. The table keeps the one whose line lives longer, the shallower. *)
  if not twin_at_or_below then hc_enter e level

and hc_enter e level =
  pack e;
  if sharing () then share_lits e;
  Hc.replace !cur.tbl e;
  if level >= Array.length !cur.by_level then (
    let a = Array.make (2 * (level + 1)) [] in
    Array.blit !cur.by_level 0 a 0 (Array.length !cur.by_level);
    !cur.by_level <- a);
  !cur.by_level.(level) <- e :: !cur.by_level.(level);
  if level > !cur.hi then !cur.hi <- level

let hc_wipe level =
  for l = level to !cur.hi do
    List.iter (fun e -> Hc.remove_node !cur.tbl e) !cur.by_level.(l);
    !cur.by_level.(l) <- []
  done;
  if !cur.hi >= level then !cur.hi <- level - 1

(* For a test that needs both modes in one process: switch, and forget every written
   node (a node written under the other mode must not answer a build under this one). *)
let set_hashcons on =
  hashcons := on;
  Hc.reset !cur.tbl;
  !cur.by_level <- Array.make 64 [];
  !cur.hi <- -1

(* BAGUETTE_MEMO_STATS: how many nodes of each constructor were built, and how many of
   those builds were IDENTICAL to a node still reachable (a hash-consing hit), per
   constructor and per producer -- the propagator running when the node was built
   ([producer], set by [Engine] around a run and by [Trace] around an entry's lines). The
   identical builds are counted whether or not hash-consing is on: off, the table is
   still consulted when the stats are asked for, and a hit is counted and discarded. *)
(* The instance id of the propagator building now, or -1; [producer_name] is [Engine]'s
   [name_of], installed when the stats are on. *)
let producer = ref (-1)
let producer_name : (int -> string) ref = ref (fun _ -> "other")
let producer_label () = if !producer < 0 then "other" else !producer_name !producer
let hc_by : (string, int ref * int ref) Hashtbl.t = Hashtbl.create 32

let tag = function
  | Clause _ -> "clause"
  | Linear _ -> "linear"
  | Cut _ -> "cut"
  | Combine _ -> "combine"
  | Resolve _ -> "resolve"
  | _ -> "other"

let count key hit =
  let b, h =
    match Hashtbl.find_opt hc_by key with
    | Some p -> p
    | None ->
        let p = (ref 0, ref 0) in
        Hashtbl.replace hc_by key p;
        p
  in
  incr b;
  if hit then incr h

(* Off, with the stats asked for, the table still takes the written nodes: a build
   identical to one of them is counted, and the value returned is still the new build, so
   nothing the solver writes changes. *)
(* The table is looked into only when it holds something: under `--no-proof`, and before
   the first line, nothing is ever written, so a build pays one length read and is not
   hashed (the scaling lane measured rcpsp_11 without the proof +0.68 % of its late cost per
   node with the hash paid on every build, D-0172 section 8). *)
let built e =
  if !hashcons then (
    let e' =
      if Hc.length !cur.tbl = 0 then e
      else match Hc.find_opt !cur.tbl e with Some x -> x | None -> e
    in
    if stats_on then count (producer_label () ^ "\t" ^ tag e) (e' != e);
    e')
  else if stats_on then (
    count (producer_label () ^ "\t" ^ tag e) (Hc.mem !cur.tbl e);
    e)
  else e

(* ------------------------------------------------- reusing a build

   A caller that builds a node as a DETERMINISTIC function of a key may keep the node and
   hand it back instead of building again, when building again would return that very
   node; [rebuilds_to] says when. The rule is D-0216's (M11-complexity-T18), and the cost
   it removes is this. A build that hits the table costs the build: the operands are made,
   the summand list is allocated and hashed, and the bucket is compared, all to be handed
   back a node that already exists. Alldiff's Hall derivations are rebuilt per pruning
   (D-0172 section 1), so most of their builds are hits: on 2011_black-hole_10 under
   native `table`, the 156 removals one 47-variable Hall set licenses rebuild 8.3 M
   pairwise at-most-one nodes, nearly all of them hits (78 468 `pol` lines are written in
   all), 55 G instructions at the root. Building as a deterministic function of a key
   means the same leaves and the same operands obtained the same way. Building again
   returns the kept node exactly when the node is the table's node of its content and so
   is every node it cites: [built] then answers each operand's rebuild and the node's own
   rebuild with those nodes, one level at a time. [rebuilds_to] checks that, SHALLOWLY:
   the node and its direct operands. The caller supplies the induction below them by
   having obtained those operands the same way (a reused node, or a build). A thunk or a
   decision operand answers [false]: it is cited by identity and a rebuild makes a new
   one.

   [reuse_epoch] is [Hc]'s count of nodes that left the table, or -1 when no build can hit
   (hash-consing off, the table empty, or BAGUETTE_MEMO_STATS, whose counts are of builds):
   a node checked at an epoch is still in the table while the epoch is unchanged, so a
   caller re-checks only after a node left. Nothing here changes what a build returns, so
   the bytes are the builds' bytes. *)
let reuse_epoch () =
  if !hashcons && (not stats_on) && Hc.length !cur.tbl > 0 then !cur.tbl.Hc.epoch else -1

let operand_held = function
  | (Clause _ | Linear _ | Cut _ | Combine _ | Resolve _) as e -> Hc.holds !cur.tbl e
  | Model_row _ -> true
  | Decision _ | Deferred _ -> false

let summand_held = function
  | Term (_, e) -> operand_held e
  | Weaken _ | Defining _ | Rows _ -> true
  | Linear_term r -> List.for_all operand_held r.lt_cited

let rebuilds_to e =
  reuse_epoch () >= 0
  &&
  match e with
  | Clause _ | Linear _ -> Hc.holds !cur.tbl e
  | Cut r -> Hc.holds !cur.tbl e && operand_held r.e1 && operand_held r.e2
  | Combine _ -> Hc.holds !cur.tbl e && summands_for_all summand_held e
  | Resolve r -> Hc.holds !cur.tbl e && List.for_all operand_held r.parts
  | Model_row _ | Decision _ | Deferred _ -> false

let () =
  if stats_on then
    at_exit (fun () ->
        let rows = Hashtbl.fold (fun k (b, h) acc -> (k, !b, !h) :: acc) hc_by [] in
        let rows = List.sort (fun (_, _, a) (_, _, b) -> compare b a) rows in
        List.iter
          (fun (k, b, h) ->
            Printf.eprintf "baguette: hashcons\t%s\tbuilt=%d\tidentical=%d\n" k b h)
          rows)

let decision lit = Decision lit

let clause lits =
  built
    (Clause
       {
         lits;
         line = No_line;
         hid = (if hashing () then clause_hash lits else 0);
         cite = no_cite;
       })

(* M21-memory-T3 (D-0273): building a clause LATER, as the node [clause] would answer NOW.
   [built] returns its argument unchanged exactly when [built_is_identity ()]: hash-consing
   is off, or the table is empty (nothing written yet: a model row made by the compile),
   and the memo stats are not counting builds. In that state [clause lits] is a fresh node
   that nothing else can reach, so a caller may keep [lits] instead and build the same
   node with [fresh_clause] when it is first asked for, whatever the table holds by then.
   lib/core/prop/pb.ml's [expl_all] is the one caller: a model clause that never prunes
   never builds its clause. Outside that state the caller must build with [clause] now,
   because WHEN a node is built decides which node [built] answers. *)
let built_is_identity () = (not stats_on) && ((not !hashcons) || Hc.length !cur.tbl = 0)

let fresh_clause lits =
  Clause
    {
      lits;
      line = No_line;
      hid = (if hashing () then clause_hash lits else 0);
      cite = no_cite;
    }

let linear terms rhs =
  built
    (Linear
       {
         terms;
         rhs;
         line = No_line;
         hid = (if hashing () then linear_hash terms rhs else 0);
         cite = no_cite;
       })

(* M21-memory-T3 (D-0223): the citation of a model row is SHARED, one block per id. A
   counting family cites a ladder as one [Term (1, Model_row id)] per rung, and on
   2026_tdtsp_10_53 the trees kept alive held 26 M of them, 8 words each (the [Model_row]
   block, the [Term] block, the list cell) for one integer of content (D-0218 section 5,
   OCaml's factor 8 on this kind). Interned, a citation costs its list cell. Nothing can
   tell a shared one from a fresh one: [Model_row] and [Term] are immutable, every reader
   matches them by structure, and the hash-consing key compares a [Model_row] by its id
   ([summand_hash], [hc_equal]), never by identity. So the bytes are the same by
   construction. *)
let intern_cap = 1 lsl 22
let chunk_bits = 8
let no_row = Weaken []

(* Only the ids below [intern_below] are shared: the .opb's rows and the lines the proof
   opens with, which is what a ladder citation names, cited again by derivation after
   derivation. [Justify.create] sets it from the writer it is given; before that (and under
   `--no-proof`, where nothing is written) it is 0 and every citation is built fresh, as
   before D-0223. A line the search derives is cited by few derivations, and sharing it costs
   more than it saves: interning every id was +2.0 % instructions on rcpsp11_60 with the
   proof, and kept one citation alive per id ever cited (+93 MB on travelling-thief r49 at
   1 000 nodes). Two levels, chunks of 256 allocated where an id is cited; ids at or above
   [intern_cap] (4 M) are built fresh. *)
let intern_below = ref 0
let cited_rows : summand array array = Array.make (intern_cap lsr chunk_bits) [||]

let cite_row id =
  if id < 0 || id >= !intern_below then Term (1, Model_row id)
  else
    let k = id lsr chunk_bits in
    let chunk =
      match Array.unsafe_get cited_rows k with
      | [||] ->
          let c = Array.make (1 lsl chunk_bits) no_row in
          Array.unsafe_set cited_rows k c;
          c
      | c -> c
    in
    let i = id land ((1 lsl chunk_bits) - 1) in
    match Array.unsafe_get chunk i with
    | Term _ as s -> s
    | _ ->
        let s = Term (1, Model_row id) in
        Array.unsafe_set chunk i s;
        s

(* [Justify.create]: share the citations of every id the writer has handed out so far. *)
let intern_up_to n =
  intern_below := Stdlib.max !intern_below (Stdlib.min intern_cap (n + 1))

let model_row id =
  if id >= 0 && id < !intern_below then
    match cite_row id with Term (_, m) -> m | _ -> Model_row id
  else Model_row id

let weaken lits = Weaken lits

(* [defining c l]: cite, [c] times, the line that establishes [l]. The coefficient is
   checked here rather than inside [Justify] so that a caller building nonsense hears
   about it where it built it -- the same bargain [combine] makes. *)
let defining coeff lit =
  if coeff < 1 then invalid_arg "Explanation.defining: coefficient must be >= 1";
  Defining (coeff, lit)

(* The guard that keeps M1-T50 from coming back by a different route.

   A [Cut] operand and a [Combine]'s [Term] are both "emit this explanation and cite
   the id it produced" (lib/core/justify.ml's [emit_cut] and [emit_summand]). A
   [Decision] has no id to cite -- it is an assumption, not a derivation -- so there
   is no id for either of them to name, and the old code's answer was to fall through
   to whatever row was ambient. This refuses at the point the mistake is made, not
   several layers down inside [Justify] where the cited value is no longer in view.

   The caller's correct move is the one lib/core/prop/linear.ml makes: a term whose
   bound rests on a decision is *weakened* out of the row with declared-width axioms
   (D-0009 -- an axiom cannot assert a bound but it can weaken one away), and the
   decision's literal is carried by the D-0018 trace line instead. *)
let refuse_decision what l =
  invalid_arg
    (Printf.sprintf
       "Explanation.%s: a decision (%s) has no constraint id and cannot be cited. Weaken \
        the term out of the row instead -- see explanation.ml's header."
       what (Lit.to_string l))

(* Inlined (M16-file-review-T4, D-0192): it is asked once per summand alldiff builds, and
   was 1.5 % of 2011_cyclic-rcpsp_easy_6's samples as a call. *)
let[@inline] citable what e = match e with Decision l -> refuse_decision what l | e -> e

let cut e1 e2 c1 c2 =
  let e1 = citable "cut" e1 and e2 = citable "cut" e2 in
  built
    (Cut
       {
         e1;
         e2;
         c1;
         c2;
         line = No_line;
         hid = (if hashing () then cut_hash e1 e2 c1 c2 else 0);
         cite = no_cite;
       })

(* A citation of a node is one shared block (D-0277, M21-memory-T3).

   [term 1 e] for a node [e] (the five constructors a line is written for) returns the
   one [Term (1, e)] block [e] keeps in its [cite] field, made at the first call. A
   hash-consed node is cited by every derivation that rebuilds it: on 2020_whirlpool_d29
   at node 75 the written nodes held 41.5 M [Term (1, node)] blocks for 4.1 M distinct
   nodes (all_different's pairs and lines cited by each pruning's `pol`, D-0274), 996 MB
   of a 3.2 GB table, and sharing them leaves one block per node.

   Why every byte is the same, by construction: a [Term] is immutable, and no reader asks
   for its physical identity. [emit_summand], [cited_ids], [lits], the owners walks,
   [same_derivation] and [to_string] match it by structure; the hash-consing key hashes
   its coefficient and its operand's identity ([summand_hash]) and the equality compares
   the same two ([same_summand]), so [same_summands]'s [s == t] is a shortcut that answers
   what the comparison would. Two citations of one node were already equal summands; they
   are now also one block. What it costs: a word per node, and a write barrier the first
   time a node is cited. *)
let[@inline] shared_cite e s =
  match s with
  | Term _ -> s
  | _ ->
      let t = Term (1, e) in
      (match e with
      | Clause r -> r.cite <- t
      | Linear r -> r.cite <- t
      | Cut r -> r.cite <- t
      | Combine r -> r.cite <- t
      | Resolve r -> r.cite <- t
      | Decision _ | Model_row _ | Deferred _ -> ());
      t

let term coeff e =
  match e with
  | Model_row id when coeff = 1 -> cite_row id
  | Clause r when coeff = 1 && sharing () -> shared_cite e r.cite
  | Linear r when coeff = 1 && sharing () -> shared_cite e r.cite
  | Cut r when coeff = 1 && sharing () -> shared_cite e r.cite
  | Combine r when coeff = 1 && sharing () -> shared_cite e r.cite
  | Resolve r when coeff = 1 && sharing () -> shared_cite e r.cite
  | _ -> Term (coeff, citable "term" e)

(* [resolve parts]: the parts are cited (summed) and so cannot be decisions; two is the
   least that can resolve on anything (D-0134 section 2.2). *)
let resolve parts =
  (match parts with
  | [] | [ _ ] -> invalid_arg "Explanation.resolve: at least two derivations to resolve"
  | _ -> ());
  let parts = List.map (citable "resolve") parts in
  built
    (Resolve
       {
         parts;
         line = No_line;
         hid = (if hashing () then resolve_hash parts else 0);
         cite = no_cite;
       })

(* [Linear_term] and its readings (M8-bits-encoding-T2). The term is DECLARED when the
   bound it read is the declared one in its own direction, and then has no literal:
   [Reason.lit_of_fact]'s rule, restated here because this module cannot see [Reason]
   (reason.ml depends on this one). *)
let linear_term ~coeff ~name ~decl_lo ~decl_hi ~value cited =
  if coeff = 0 then
    invalid_arg "Explanation.linear_term: a zero coefficient is not a term";
  Linear_term
    {
      lt_coeff = coeff;
      lt_name = name;
      lt_decl_lo = decl_lo;
      lt_decl_hi = decl_hi;
      lt_value = value;
      lt_cited = List.map (citable "linear_term") cited;
    }

let lt_declared r =
  if r.lt_coeff >= 0 then r.lt_value <= r.lt_decl_lo else r.lt_value >= r.lt_decl_hi

(* The bound fact as a literal: [x >= value] for a positive coefficient, [x <= value]
   for a negative one; [None] at the declared bound. *)
let lt_lit r =
  if lt_declared r then None
  else if r.lt_coeff >= 0 then Some (Lit.ge r.lt_name r.lt_value)
  else Some (Lit.le r.lt_name r.lt_value)

let lt_width r = r.lt_decl_hi - r.lt_decl_lo

(* The literals of D-0013's declared-range weakening of this term, in the order
   [Order_reason.weaken_declared] lists them: the ORDER arm's rendering of a term whose
   bound is not cited (declared, or resting on a decision), kept here so [lits] can say
   what that rendering names without calling into prop/. Empty for a fixed variable. *)
let lt_axiom_lits r =
  let width = lt_width r in
  if width <= 0 then []
  else if r.lt_coeff > 0 then
    List.init width (fun i -> Lit.ge r.lt_name (r.lt_decl_lo + 1 + i))
  else List.init width (fun i -> Lit.le r.lt_name (r.lt_decl_lo + i))

(* ------------------------------------------------- runs of row citations (D-0275)

   A counting family walks a ladder one rung at a time, and its derivation cites every
   rung it walks: [Term (1, Model_row id)] for id, id + 1, id + 2, ... (the rungs of one
   variable are consecutive rows of the .opb). On 2026_tdtsp_inst_20_56_00 at the 4 GiB
   crossing the trail's [Element] derivations held 152 M summands, 151 M of them such
   citations in 318 000 runs, and the hash-consing table 52 M more: 3 words of list cell
   per rung, 5.0 GB, the whole of that run's heap (D-0275 section 2).

   THE RULE. [combine] stores its summands in CANONICAL form: every maximal run of two or
   more row citations at coefficient 1 whose ids step by +1 (or by -1) is one [Rows]
   block, the runs taken greedily from the left. The canonical form is a function of the
   EXPANDED sequence, the [Term]s the summands stand for, so two builds have equal summand
   lists iff their expanded sequences are equal, whatever pieces their producers handed
   over: hashing and comparing the canonical form ([summand_hash], [same_summands]) answer
   exactly what hashing and comparing the expanded lists answered before. A producer may
   hand over [Term]s or the pieces [cite_rows] builds; [combine] merges across the
   boundaries.

   WHY EVERY BYTE IS THE SAME. A [Rows] is read as the run it abbreviates, by every reader
   of a [Combine]'s summands: [Justify.emit_summand] renders one fragment per row, in
   order, exactly the fragments the [Term]s rendered, and the line's origin counts the
   expanded summands ([summand_count]); the bits arm expands it ([expand_rows]) before
   reading; [Pb_analysis.cited_ids] cites every row of it, in order; the owners walks
   ([lits], [top_weaken_owners], [Store.reverse_owners]) skip it as they skip a [Term]
   over a model row; [same_derivation] and [to_string] read the run. No reader asks for a
   row citation's physical block (a [Model_row] is compared by its id everywhere, D-0223).
   So the proof, the hash-consing table's answers and every decision taken on a derivation
   are those of the expanded list; what changes is that a run costs one block of 3 words
   where it cost 3 words per rung.

   COST. One scan of the summands at each build (no allocation unless two adjacent pieces
   merge), against the list cell per rung the producers no longer allocate when they use
   [cite_rows]. *)

let[@inline] row1 = function Term (1, Model_row i) -> i | _ -> -1

(* The run builder, written as loops over immutable accumulators (no mutable record, so
   no write barrier): [out] the pieces already closed, reversed; the run being extended,
   [rf .. rl] with step [rs] (0 while it has one row), or none when [rf < 0]; [u] the
   original summand of a one-row run, handed back as it came when the run closes at one
   row ([no_row] otherwise). *)
let close_run out rf rl u =
  if rf < 0 then out
  else
    (if rf = rl then match u with Term _ -> u | _ -> cite_row rf
     else Rows { first = rf; last = rl })
    :: out

(* Can the run [rf .. rl] (step [rs]) take [id] as its next row? *)
let[@inline] extends rf rl rs id =
  rf >= 0 && if rs = 0 then id = rl + 1 || id = rl - 1 else id = rl + rs

let rec canon out rf rl rs u = function
  | [] -> List.rev (close_run out rf rl u)
  | Rows { first; last } :: rest ->
      (* a run of two or more rows, read greedily as its expansion would be *)
      let step = if first < last then 1 else -1 in
      if extends rf rl rs first then
        let rs' = if rs = 0 then first - rl else rs in
        if rs' = step then canon out rf last rs' no_row rest
        else
          let f = first + step in
          canon
            (close_run out rf first no_row)
            f last
            (if f = last then 0 else step)
            no_row rest
      else canon (close_run out rf rl u) first last step no_row rest
  | (Term (1, Model_row id) as s) :: rest ->
      if extends rf rl rs id then
        canon out rf id (if rs = 0 then id - rl else rs) no_row rest
      else canon (close_run out rf rl u) id id 0 s rest
  | s :: rest -> canon (s :: close_run out rf rl u) (-1) 0 0 no_row rest

(* Whether two adjacent pieces could merge: the canonical form differs from the list only
   then, so a list without such a pair is kept as it is, unallocated. *)
let[@inline] last_row = function Rows { last; _ } -> last | s -> row1 s
let[@inline] first_row = function Rows { first; _ } -> first | s -> row1 s

let rec mergeable = function
  | a :: (b :: _ as rest) ->
      let l = last_row a in
      (l >= 0
      &&
      let f = first_row b in
      f >= 0 && (f = l + 1 || f = l - 1))
      || mergeable rest
  | [ _ ] | [] -> false

let canonical summands =
  if mergeable summands then canon [] (-1) 0 0 no_row summands else summands

(* [cite_rows f lo hi]: the citations [Term (1, Model_row (f u))] for u = lo .. hi, in
   order, as the canonical pieces ([] when [lo > hi]): what [List.map (fun u -> term 1
   (model_row (f u))) (range lo hi)] built, without the list cell per rung. [f] is called
   in increasing [u], as [List.map] called it. *)
let cite_rows f lo hi =
  let rec go u out rf rl rs =
    if u > hi then List.rev (close_run out rf rl no_row)
    else
      let id = f u in
      if extends rf rl rs id then go (u + 1) out rf id (if rs = 0 then id - rl else rs)
      else go (u + 1) (close_run out rf rl no_row) id id 0
  in
  if lo > hi then [] else go lo [] (-1) 0 0

(* The expanded sequence, for a reader that walks summands one [Term] at a time (the bits
   arm, a test), as a list in the array's order. Allocates the list, and the run's
   [Term]s; the hot readers walk the array, and a [Rows] in place. *)
let expand_rows e =
  let run first last acc =
    (* the run's rows, first .. last, consed from the last one *)
    let step = if first < last then 1 else -1 in
    let rec go i acc =
      let acc = cite_row i :: acc in
      if i = first then acc else go (i - step) acc
    in
    go last acc
  in
  match e with
  | Combine { pieces = []; packed; _ } ->
      Array.fold_right
        (fun s acc ->
          match s with Rows { first; last } -> run first last acc | s -> s :: acc)
        packed []
  | Combine { pieces; _ } ->
      if List.exists (function Rows _ -> true | _ -> false) pieces then
        List.fold_right
          (fun s acc ->
            match s with Rows { first; last } -> run first last acc | s -> s :: acc)
          pieces []
      else pieces
  | _ -> combine_only "expand_rows"

(* How many summands of the expanded sequence one summand stands for, and how many the
   whole expanded sequence has: what [List.length] answered. *)
let summand_width = function Rows { first; last } -> abs (last - first) + 1 | _ -> 1

let summand_count e =
  let n = ref 0 in
  summands_iter (fun s -> n := !n + summand_width s) e;
  !n

(* [f id] for every row of a run, in order. *)
let iter_rows f first last =
  let step = if first < last then 1 else -1 in
  let rec go i =
    f i;
    if i <> last then go (i + step)
  in
  go first

(* ------------------------------ a written [Combine]'s summands are an ARRAY (D-0284)

   THE LAYOUT. A [Combine] holds its canonical summands (the pieces above, [Rows]
   included) in one of two fields. [pieces] is the list [combine] was handed, canonical;
   [packed] is an array of the same summands in the same order, exactly as many. A node is
   BUILT with its list ([packed] is the shared empty array, no allocation), and when it
   ENTERS the hash-consing table ([hc_enter], its line written) [pack] copies the list
   into the array and drops the list. One word per summand and one header per node,
   where a list cell is three words: on whirlpool d29 at node 75 the table's 1.38 M
   [Combine]s held 47.7 M summands, 1 145 MB of list cells (D-0277 section 2).

   THE INVARIANT. Exactly one of [pieces] and [packed] is non-empty (a [Combine] has at
   least one summand), and [pieces = []] iff the node was packed, which happens once, at
   its entry in the table, and is never undone (a node wiped from the table keeps its
   array). After the pack an element of [packed] is written only by [share_lits]
   (D-0277), with an EQUAL summand. No other value holds the array. So a node's summand
   sequence never changes, whichever field holds it.

   WHY EVERY BYTE IS THE SAME. Every reader reads the sequence through [summands_iter],
   [summands_exists], [summands_for_all], [summands_list] or [expand_rows], which walk the
   list or the array from the first summand to the last, the order the list was always
   walked in: [Justify.combine_line] emits and adds the fragments left to right, the bits
   arm reads [expand_rows], the owners walks, [cited_ids], [same_derivation] and
   [to_string] read the same sequence. The hash is the same fold over either field
   ([summands_hash_l] at the build, [summands_hash] for a packed node) and the table's
   equality compares the two sequences element by element whatever field each is in
   ([same_sequence]), so the table answers every build as it did.

   WHY ONLY THE WRITTEN NODES. The first version packed every node at its build (D-0284
   section 5): the table shrank the same, but a build of more than 256 summands (the bits
   arm's row derivations, one [Linear_term] per term of a row of up to 400) allocated its
   array straight in the major heap, which kept the young tree it points to alive past
   the next minor collection; on 2013_nmseq_395 the promoted words tripled and the peak
   RSS rose by 1 GB. The table's nodes are the ones that live (D-0277 section 2), and a
   build the table answers, or one never written, now pays exactly what it paid before.

   WHAT IT COSTS IN CLARITY. Two fields where there was one, and the readers outside this
   module go through the five functions above instead of matching the field. The two
   walks the table makes exist over both layouts ([summands_hash] and [summands_hash_l],
   [same_summands], [same_summands_l] and [same_summands_ll]). A word per [Combine]: the
   second field. *)
let combine summands divisor =
  if divisor < 1 then invalid_arg "Explanation.combine: divisor must be >= 1";
  (match summands with
  | [] -> invalid_arg "Explanation.combine: summands must be non-empty"
  | _ -> ());
  let pieces = canonical summands in
  built
    (Combine
       {
         pieces;
         packed = [||];
         divisor;
         line = No_line;
         hid = (if hashing () then combine_hash_l pieces divisor else 0);
         cite = no_cite;
       })

let born : (int, int) Hashtbl.t = Hashtbl.create (if stats_on then 4096 else 1)

let deferred compute =
  let tid = fresh_hid () in
  if stats_on then Hashtbl.replace born tid !producer;
  Deferred { forced = None; compute; mark = 0; line = No_line; tid }

(* The line a node remembers ([No_line] for a [Decision], a [Model_row] or a thunk, whose
   line [Justify] reads through [line_of]), and the writing of it. *)
let node_line = function
  | Clause r -> r.line
  | Linear r -> r.line
  | Cut r -> r.line
  | Combine r -> r.line
  | Resolve r -> r.line
  | Decision _ | Model_row _ | Deferred _ -> No_line

let set_node_line e l =
  match e with
  | Clause r -> r.line <- l
  | Linear r -> r.line <- l
  | Cut r -> r.line <- l
  | Combine r -> r.line <- l
  | Resolve r -> r.line <- l
  | Decision _ | Model_row _ | Deferred _ ->
      invalid_arg "Explanation.set_node_line: not a node a line is written for"

(* One fresh mark per walk; a thunk's [mark] equals it iff this walk has seen it. *)
let marks = ref 0

let fresh_mark () =
  incr marks;
  !marks

(* How many times a RELEASED thunk was forced again (M11-complexity-T13), for
   [BAGUETTE_MEMO_STATS]: [reforced_emit] counts the forcings [Justify] made to write the
   derivation again after its line was wiped, [reforced] every one. *)

(* [same_derivation a b]: [a] and [b] are the same derivation -- the question
   BAGUETTE_DEBUG asks of a thunk's tree and a second forcing of it when [Justify]
   releases the thunk, and of every forcing after (I-X6). A thunk is compared by identity,
   never descended into: a cited thunk is a shared node, and the second forcing must cite
   the same one. Everything else is compared by structure; the [line] a node carries is
   not part of what it derives and is not compared. *)
let same_derivation a b =
  let rec go a b =
    a == b
    ||
    match (a, b) with
    | Deferred x, Deferred y -> x == y
    | Decision l, Decision m -> Lit.equal l m
    | Clause x, Clause y -> List.equal Lit.equal x.lits y.lits
    | Linear x, Linear y -> x.rhs = y.rhs && same_terms x.terms y.terms
    | Cut x, Cut y -> x.c1 = y.c1 && x.c2 = y.c2 && go x.e1 y.e1 && go x.e2 y.e2
    | Model_row i, Model_row j -> i = j
    | Combine x, Combine y ->
        x.divisor = y.divisor && List.equal summand (summands_list a) (summands_list b)
    | Resolve x, Resolve y -> List.equal go x.parts y.parts
    | _ -> false
  and summand s t =
    match (s, t) with
    | Term (c, a), Term (d, b) -> c = d && go a b
    | Weaken ls, Weaken ms -> same_terms ls ms
    | Defining (c, l), Defining (d, m) -> c = d && Lit.equal l m
    | Linear_term r, Linear_term q ->
        r.lt_coeff = q.lt_coeff
        && String.equal r.lt_name q.lt_name
        && r.lt_decl_lo = q.lt_decl_lo && r.lt_decl_hi = q.lt_decl_hi
        && r.lt_value = q.lt_value
        && List.equal go r.lt_cited q.lt_cited
    | Rows r, Rows q -> r.first = q.first && r.last = q.last
    | _ -> false
  in
  go a b

(* The counters this module writes (lib/core/counters.ml, D-0297), read through a
   module-local alias so an update costs what [incr] on a local ref did. *)
let tally = Counters.c

(* Force to a non-deferred head. Nested [Deferred] is allowed: a thunk may return another
   thunk, and memoisation records the fully forced result at each level.

   The original closure is kept, never replaced by one returning the result: a RELEASED
   thunk (one whose line [Justify] has written, [line <> No_line]) holds no tree, and a
   later read forces it again through the closure, without memoising, so that the tree is
   collectable again as soon as that reader is done with it. The closure is the snapshot
   I-X6 says it closes over (a thunk never reads live domains), and D-0164 measured what
   the closures hold on 2011_black-hole_9 at node 40: about 15 MB. (Until
   M11-complexity-T13 the closure was replaced once forced, to free what it captured.)

   Under BAGUETTE_DEBUG a released thunk keeps its original tree ([release]), and every
   forcing again is compared with it ([same_derivation]): the measurement of the claim
   the release rests on. The tree returned is the new one in both modes. *)
let rec force = function
  | Deferred th -> (
      match th.line with
      | No_line -> (
          match th.forced with
          | Some e -> e
          | None ->
              let e = compute th in
              th.forced <- Some e;
              e)
      | Line { cid; _ } ->
          tally.reforced <- tally.reforced + 1;
          let e = compute th in
          (match th.forced with
          | Some original when not (same_derivation original e) ->
              failwith
                (Printf.sprintf
                   "invariant violated: I-X6 (M11-complexity-T13): the released thunk of \
                    line %d, forced again, is not the derivation it was written from"
                   cid)
          | _ -> ());
          e)
  | e -> e

(* Force [th]'s closure once more, outside the memoisation and the counts: what a re-forcing
   would return. For BAGUETTE_DEBUG's check when [Justify] releases. *)
and reforce th = compute th

and compute th =
  if stats_on then (
    (* a build inside the closure is the producer's that made the thunk *)
    let p = !producer in
    (match Hashtbl.find_opt born th.tid with Some b -> producer := b | None -> ());
    let v = th.compute () in
    producer := p;
    force v)
  else force (th.compute ())

(* The line of a released thunk, or [No_line]. *)
let line_of th = th.line

(* Whether [th] was released (its line is written); [No_line] is not buildable outside. *)
let is_released th = th.line <> No_line

(* RELEASE [th]: record the line its derivation was written as and drop the tree (kept
   under BAGUETTE_DEBUG, see [force]). Since M11-complexity-T15 nothing else has to let go
   of the tree: every node of it carries its own line, and no table holds a node. *)
let release th (l : line) =
  (match l with No_line -> invalid_arg "Explanation.release: no line" | Line _ -> ());
  if th.line = No_line then tally.released <- tally.released + 1;
  th.line <- l;
  if not Debug.enabled then th.forced <- None

(* FORGET a bits-arm tree once its line is on the page (D-0277, M21-memory-T3): drop the
   tree memoised on an UNRELEASED thunk [why] when that tree is a FLAT [Combine] that was
   never written as a node, so that the next forcing builds it again from the closure.

   Flat: every summand is a row ([Term (_, Model_row _)] or [Rows]) or a [Linear_term] --
   the shape of a linear row's derivation, the one [Trace.bits_derived] writes on the bits
   arm. A flat tree holds no node of its own below its head, so the head is the only value
   a rebuild could make differently, and a head that was never written ([No_line]) is in
   no table and carries no line anyone cites.

   Why the bytes are the same. The bits arm reads the tree's CONTENT (the rows, the
   terms' snapshots), never a node's identity or line, and a rebuild is the same content
   (I-X6: the closure reads its snapshot, and the [Linear_term]s cite the same arena
   values). The one reader that asks for identity is an order-arm derivation citing this
   thunk ([Justify.emit_thunk]): it writes the kept head as a new line, since that head
   has none; the rebuilt head goes through the table first ([built]), and is answered by
   a written node only if one of the same content, citing the same arena values by
   identity, is on the page. Such a node is the derivation of another pruning on the same
   row from the same snapshot and supports, so of the same bound on the same branch,
   which is no pruning; so the rebuilt head misses where the kept one would have been
   written, and the line is the same.

   Why: nmseq (2013_nmseq_395) was refused at node 8 with 7.9 GB live after a full major,
   1.6 GB at the next node: the first conflict's trace forced and kept every entry's row
   derivation, about 400 [Linear_term]s each, for as long as the entries stood. *)
let forget why =
  let flat = function
    | Term (_, Model_row _) | Rows _ | Linear_term _ -> true
    | Term _ | Weaken _ | Defining _ -> false
  in
  match why with
  | Deferred
      ({ line = No_line; forced = Some (Combine { line = No_line; _ } as c); _ } as th)
    when summands_for_all flat c ->
      th.forced <- None
  | _ -> ()

let is_forced = function Deferred { forced = None; _ } -> false | _ -> true

(* The forced value if it is already available, without running any thunk. Useful for
   debug printing, which must not have side effects on the memo table. *)
let peek = function Deferred th -> th.forced | e -> Some e

(* Literals mentioned by an explanation, after forcing, without duplicates. Conflict
   analysis walks this. *)
let lits e =
  let seen = Hashtbl.create 16 in
  let acc = ref [] in
  let add l =
    if not (Hashtbl.mem seen l) then (
      Hashtbl.add seen l ();
      acc := l :: !acc)
  in
  let mark = fresh_mark () in
  let rec go e =
    match e with
    | Deferred th when th.mark = mark -> ()
    | Deferred th ->
        th.mark <- mark;
        head (force e)
    | e -> head e
  and head = function
    (* A decision's reason set is exactly the literal it assumed. [Trivial]'s was
       empty, which is the dependency D-0035 says becomes unsoundness in M2-T3. *)
    | Decision l -> add l
    | Model_row _ -> ()
    | Clause r -> List.iter add r.lits
    | Linear r -> List.iter (fun (_, l) -> add l) r.terms
    | Cut r ->
        go r.e1;
        go r.e2
    | Combine _ as c -> summands_iter go_summand c
    | Resolve r -> List.iter go r.parts
    | Deferred _ -> assert false (* force returns a non-deferred head *)
  and go_summand = function
    | Term (_, e) -> go e
    | Weaken lits -> List.iter (fun (_, l) -> add l) lits
    (* The literal a [Defining] cites is a bound fact the derivation RESTS on, so it
       belongs in the reason set at least as much as a weakened one does (D-0035). *)
    | Defining (_, l) -> add l
    (* What the ORDER rendering would name: the axiom chain where nothing is cited, the
       cited derivations otherwise. The bits rendering names the term's one atom instead,
       but [owners] is what every caller reads and it is the same either way. *)
    | Linear_term r -> (
        match r.lt_cited with
        | [] -> List.iter add (lt_axiom_lits r)
        | es -> List.iter go es)
    (* model rows: no literal, as [Term (_, Model_row _)] above *)
    | Rows _ -> ()
  in
  go e;
  List.rev !acc

(* The FlatZinc identifiers this derivation mentions, after forcing, without
   duplicates -- [lits] projected through [Lit.owner].

   D-0026 split the reason off this type, and the two halves then have to be checked
   against each other rather than kept in agreement by a comment. Literal-for-literal
   they do NOT agree and must not: the reason states where a bound currently *sits*,
   while a [Weaken] summand states the variable's whole *declared* range (D-0013), so
   the two projections of one pruning share no literal for a weakened term. What they do
   share is the variable scope, and that is what [Store.apply]'s D-0026 check compares:
   a reason naming a variable this derivation never mentions is a reason for a different
   pruning. See [Reason.owners] for the other side of the comparison. *)
let owners e =
  List.sort_uniq String.compare (List.map (fun l -> Lit.owner l.Lit.v) (lits e))

(* The variables this derivation WEAKENS out of its own row, at the top level only.

   "Weakens out" is the D-0009 move: an axiom cannot assert a bound but it can cancel a
   term whose variable is still where it was, so a [Weaken] summand is the derivation
   saying "I read this variable and chose not to cite anything for it". Such a variable
   must therefore appear in the reason -- if it does not, the trace line claims its bound
   over a shorter tail than the pruning actually rested on: a factless trace line, the
   I-P5 failure (every bound move carries the facts its trace line negates) that [int_ne]
   shipped between M1-T9 and M1-T17 and that M1-T50 found on the decision path.

   TOP LEVEL ONLY, and that is not a shortcut. Recursing through a [Term] would descend
   into an explanation *another propagator instance* built, whose own [Weaken] summands
   are about that row's other variables and have nothing to do with this pruning's reason
   (that is exactly what [Model_row] exists for -- explanation.ml's header). There is no
   way to tell "my own sub-derivation" from "someone else's cited one" in the tree, so
   the check stays where the question is well posed. *)
let top_weaken_owners e =
  match force e with
  | Combine _ as c ->
      List.sort_uniq String.compare
        (List.concat_map
           (function
             | Weaken lits -> List.map (fun (_, l) -> Lit.owner l.Lit.v) lits
             (* A cited bound fact is read by this derivation exactly as a weakened one
                is, and the reason owes the same account of it -- more so, since the
                derivation names the line that established it. *)
             | Defining (_, l) -> [ Lit.owner l.Lit.v ]
             | Term _ | Rows _ -> []
             (* An uncited term is weakened out of the row (declared or assumed), and the
                reason owes the same account of it a [Weaken] got. *)
             | Linear_term r -> if r.lt_cited = [] then [ r.lt_name ] else [])
           (summands_list c))
  | _ -> []

let rec to_string e =
  match e with
  | Decision l -> "decision(" ^ Lit.to_string l ^ ")"
  | Clause { lits = ls; _ } ->
      "clause(" ^ String.concat " " (List.map Lit.to_string ls) ^ ")"
  | Linear { terms; rhs; _ } ->
      Printf.sprintf "linear(%s >= %d)"
        (String.concat " "
           (List.map (fun (a, l) -> Printf.sprintf "%+d %s" a (Lit.to_string l)) terms))
        rhs
  | Cut { e1 = a; e2 = b; c1; c2; _ } ->
      Printf.sprintf "cut(%d*%s + %d*%s)" c1 (to_string a) c2 (to_string b)
  | Model_row id -> Printf.sprintf "model_row(%d)" id
  | Combine { divisor; _ } ->
      Printf.sprintf "combine(%s)%s"
        (String.concat " + " (List.map summand_to_string (summands_list e)))
        (if divisor = 1 then "" else Printf.sprintf " / %d" divisor)
  | Resolve { parts; _ } ->
      Printf.sprintf "resolve(%s)" (String.concat " | " (List.map to_string parts))
  | Deferred { forced = Some e; _ } -> "deferred[" ^ to_string e ^ "]"
  | Deferred { forced = None; line = Line { cid; _ }; _ } ->
      Printf.sprintf "deferred[released, line %d]" cid
  | Deferred { forced = None; _ } -> "deferred[?]"

and summand_to_string = function
  | Term (c, e) -> Printf.sprintf "%d*%s" c (to_string e)
  | Weaken lits ->
      "weaken("
      ^ String.concat " "
          (List.map (fun (c, l) -> Printf.sprintf "%d*%s" c (Lit.to_string l)) lits)
      ^ ")"
  | Defining (c, l) -> Printf.sprintf "%d*defining(%s)" c (Lit.to_string l)
  | Linear_term r ->
      Printf.sprintf "term(%+d*%s@%d in %d..%d%s)" r.lt_coeff r.lt_name r.lt_value
        r.lt_decl_lo r.lt_decl_hi
        (match r.lt_cited with
        | [] -> if lt_declared r then "" else ", assumed"
        | es -> ", cites " ^ String.concat " + " (List.map to_string es))
  (* the run, written as the [Term]s it stands for *)
  | Rows { first; last } ->
      let step = if first < last then 1 else -1 in
      let rec go i acc =
        let acc = Printf.sprintf "1*model_row(%d)" i :: acc in
        if i = last then List.rev acc else go (i + step) acc
      in
      String.concat " + " (go first [])

(* ------------------------------------------------------------------- arena *)

(* Explanations live in a side arena and the trail stores an index into it
   (docs/ARCHITECTURE.md section 3): trail records stay small and uniform, and
   invariant I-T3 - every trail entry's explanation index resolves - becomes something
   that can be checked with a bounds test.

   The arena is a stack. [truncate] is how backtracking discards the reasons for the
   prunings it is undoing; it is safe because nothing outside the trail holds an [id],
   and anything that wants to survive a backtrack (a learned clause) holds the forced
   [expl] value itself, which the GC keeps alive independently. *)
module Arena = struct
  type id = int
  type t = { mutable items : expl array; mutable len : int }

  (* Not a valid index; [get] on it raises. Lets containers hold a "no reason yet". *)
  let null : id = -1

  (* What an arena slot holds when nothing occupies it. [mem] bounds every [get], so
     it is never observable; it exists only so [truncate] can drop its references and
     let the GC collect what a discarded reason's thunk captured. [Trivial] played
     this role until M1-T31 deleted it, and the empty clause is a deliberate
     replacement rather than an arbitrary one: [Trivial] was a *plausible* reason, so
     a slot that leaked read as "the model row justifies this" and nothing complained,
     which is the failure mode this whole task is about. The empty clause renders as a
     claimed contradiction and fails at the checker on sight. *)
  let vacant : expl = Clause { lits = []; line = No_line; hid = 0; cite = no_cite }

  let create ?(capacity = 256) () =
    { items = Array.make (Stdlib.max 1 capacity) vacant; len = 0 }

  let length a = a.len
  let mem a (i : id) = i >= 0 && i < a.len

  let grow a =
    let bigger = Array.make (Stdlib.max 1 (2 * Array.length a.items)) vacant in
    Array.blit a.items 0 bigger 0 a.len;
    a.items <- bigger

  let add a (e : expl) : id =
    if a.len = Array.length a.items then grow a;
    a.items.(a.len) <- e;
    a.len <- a.len + 1;
    a.len - 1

  let get a (i : id) : expl =
    if not (mem a i) then
      invalid_arg
        (Printf.sprintf "Explanation.Arena.get: %d out of range (len %d)" i a.len);
    a.items.(i)

  (* Force in place, so the memoised result is what the arena holds from now on. *)
  let force_at a (i : id) : expl =
    let e = force (get a i) in
    a.items.(i) <- e;
    e

  let truncate a n =
    if n < 0 then invalid_arg "Explanation.Arena.truncate: negative length";
    if n < a.len then (
      (* Drop the references so the explanations, and anything their thunks captured,
         become collectable. *)
      Array.fill a.items n (a.len - n) vacant;
      a.len <- n)

  let clear a = truncate a 0
end

(* The internals the unit tests reach (the interface says so). *)
module For_tests = struct
  let fresh_model_row id = Model_row id
  let share_from = share_from
  let linear = linear
  let intern_cap = intern_cap
  let intern_below = intern_below
  let cut = cut
  let lt_axiom_lits = lt_axiom_lits
  let is_forced = is_forced
  let peek = peek
  let lits = lits
  let top_weaken_owners = top_weaken_owners
end

(* [Justify]'s side of a node's line (the interface says why it is a submodule). *)
module For_justify = struct
  let line ~cid ~level ~epoch ~owner = Line { cid; level; epoch; owner }
  let node_line = node_line
  let set_node_line = set_node_line
  let release = release
  let fresh_tables = fresh_tables
end
