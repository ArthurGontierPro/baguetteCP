(* array_int_element(idx, as, c): the 1-based index [idx] selects [as[idx]], which is
   [c]. [as] is an array of CONSTANTS (docs/SPEC.md 2.1's M4 row; a var-array element is
   not in the subset).

   Consistency level: DOMAIN (docs/SPEC.md 3.2, docs/GLOSSARY.md). It is not a claim
   made on the shape of the algorithm: for a constant array the two filtering rules
   below are the whole support condition, so the fixpoint IS the domain-consistent one,
   and the brute-force consistency oracle (BAGUETTE_CONSISTENCY=1, M2-T10) holds this
   module to it. (This was the first propagator to declare DOMAIN. D-0059, which made
   the tag checked, had predicted that the [Bounds]/[Domain] distinction would start
   doing separating work at an `all_different` or an `element`.)

   Proof shape (docs/SPEC.md 3.3): every pruning is one [Combine], a `pol` over the
   constraint's .opb rows, the index's channelling and the result's ladder rungs (see
   "The derivations" below). The trace line of a pruning is RUP once earlier lines are
   on the page, so nothing is written ahead of it; a conflict under a decision writes its
   derivation ahead of its line.

     dom(idx) := { p in dom(idx) : as[p] in dom(c) }
     dom(c)   := { as[p]        : p in dom(idx)    }

   Each value of [idx] has exactly one support in [c] and each value of [c] is supported
   by whichever positions carry it, so neither rule can leave an unsupported value
   behind and no third rule is missing. That is why [element] over constants is the
   cheap global: the matching a general element needs is a lookup here.

   ---------------------------------------------------------------------------
   The index is a VIEW onto the FlatZinc variable, not an auxiliary (D-0058)
   ---------------------------------------------------------------------------

   [pos] is [View.shift (View.of_var idx) (-1)]: the 0-based array offset, as a lens
   onto the 1-based FlatZinc variable. It is NOT an auxiliary variable with a
   channelling constraint. D-0058 decided that a view is a rendering onto its base's
   literals, with no literals of its own, and that distinction is the point of this
   module rather than a detail of it. An auxiliary [p = idx - 1] has a domain
   of its own, so every value this propagator excludes from [p] would have to travel
   back to [idx] through the channel -- a bounds-consistent step -- and the [Domain]
   claim above would be quietly false for [idx] itself. With a view there is no step at
   which to lose it: [View.remove] IS [Store.remove] on [idx] at the translated value,
   pushing one ordinary trail entry against [idx].

   The one constraint D-0058 leaves: a view's [=] is the BASE's [=]. So every literal and
   every id on the proof side is [idx]'s, at the base value [Lit.unapply imap p], and
   lib/flatzinc/compile.ml calls [Encoding.request_direct] on [idx] itself and never on
   the view. That is also why the rows below are spelled with [Encoding.ne_clause] on the
   base rather than with [Encoding.view_eq]: a view's [=] would resolve to the base's
   anyway, and the .opb has no direct literals to name in the first place (see the rows
   section).

   [res] is a view too, which is how a constant [c] is handled with no special case
   ([View.Const]): the rows below collapse to units through [Encoding.view_ge]'s
   [Holds]/[Fails], and a push against a constant reports the same [Store.outcome] a
   variable would. The index is always an [Affine] view -- compile.ml decomposes a
   constant index to an ordinary [int_eq] rather than admitting a second degenerate
   case here.

   ---------------------------------------------------------------------------
   The .opb rows, and why they are clauses over the ORDER encoding
   ---------------------------------------------------------------------------

   Per position [p] in [idx]'s declared domain, writing w = as[p]:

     r_ge(p)   ~idx_eq_p  \/  c >= w
     r_le(p)   ~idx_eq_p  \/  c <= w
     r_out(p)  ~idx_eq_p                        for p outside the array

   Two rows and not one because "c = w" is not a row: the .opb holds no equalities
   ([Encoding.add_constraint] refuses [Opb.Eq]), and the pair is exactly the split
   [Encoding.add_equality] already makes for the same reason. Each is spelled with
   [Encoding.view_ge]/[view_le], so a bound that the declared domain already forces
   drops out and the row degenerates to the unit [idx <> p] -- which is the right row
   for "position p asks c for a value c cannot hold", and it is the reason a model whose
   array leaves the result's declared range refutes by arithmetic rather than by luck.

   [~idx_eq_p] IS NOT WHAT THE ROWS SAY, and the difference is not cosmetic. The direct
   encoding does not exist in the .opb at all: [Encoding.start_proof] introduces it into
   the PROOF with [red], with its channelling, long after these rows are written, so a
   row naming [idx_eq_p] would name a variable the model file never defines and the .opb
   would stop deciding its own solutions. So the guard above is spelled
   [Encoding.ne_clause] -- "idx <> p" over the ORDER encoding, the same two-literal form
   lib/core/prop/ne.ml uses and the same one [Encoding.add_all_different] posts. The
   [~idx_eq_p] form every derivation below is written in is then RECOVERED by [pol], in
   [implies_ge]/[implies_le]/[implies_out]: adding the two channelling halves cancels
   both order literals and one division gives the unit. That is alldiff.ml's [pair_amo]
   trick, for the same reason (the next paragraph but one).

   ONLY THE INDEX NEEDS THE DIRECT ENCODING, and only the index gets one. The result is
   spoken about in order literals throughout: [c >= w], [c <= w], and for a hole the
   two-literal clause [~c_ge_v \/ c_ge_(v+1)] that lib/core/prop/ne.ml already derives.
   That halves the direct-encoding width this constraint costs (a justification's size
   is proportional to declared width, D-0028),
   and it is what lets the result's own ladder rungs ([Encoding.consistency_id]) do the
   telescoping every derivation below leans on.

   NO [Explanation.Clause] ON THE MAIN PATHS. The clause rows above are recovered by
   [pol], never by [rup], for the reason lib/core/prop/alldiff.ml's header gives (its
   item 1, D-0061): when this was written, search.ml routed a root conflict whose
   derivation rested on a clause to the empty clause instead (D-0022), so `conclusion
   UNSAT` did not depend on the [pol] arithmetic and every [pol] here would have been
   decorative (D-0057 and D-0060 found that by accident). That routing is gone since
   D-0131 (every root conflict closes on its trace), and the rule stands. The two places
   a clause does appear are named where they are used and are both about a hole SOMEONE
   ELSE punched.

   ---------------------------------------------------------------------------
   The derivations
   ---------------------------------------------------------------------------

   Every one is a [Combine] over model rows and ladder rungs. The two shapes:

   1. EXCLUDING A POSITION. w = as[p] is outside the result's current window, so p is
      impossible. Adding r_ge(p) to the rungs hi(c)+1 .. w-1, which telescope to
      [~c_ge_w \/ c_ge_(hi+1)], cancels c_ge_w and leaves

        ~idx_eq_p  \/  c_ge_(hi(c)+1)

      -- the pruning disjoined with the bound it read, globally valid at any level,
      which is the shape lib/core/prop/ne.ml's clause already has. Below the window is
      the mirror image through r_le(p). For w a HOLE in the result, r_ge(p) and r_le(p)
      together with the line that punched the hole pair off both of c's literals and
      leave [2 ~idx_eq_p >= 1], one division by 2 from the unit.

   2. PRUNING THE RESULT. Start from [Encoding.at_least_one_id] -- "idx takes one of its
      declared values", derived from the channelling at [start_proof], never asserted
      (PROOF-FORMAT section 3) -- and narrow it to the LIVE positions by adding one
      shape-1 line per dead position, each cancelling its own term. That gives

        sum_{p live} idx_eq_p  \/  <the bound literals the exclusions carried>  >=  1

      Then one line per live position, saying what that position forces about c, all
      concluding the SAME literal after their own rungs telescope. Every idx_eq_p pairs
      off against its negation, L of them for L live positions, and dividing by L leaves
      the single literal: a bound push, or -- padding the two sides up to a common
      coefficient with literal axioms (D-0009, the same [Weaken] use alldiff's [pair_amo]
      makes) -- the two-literal [c <> v] of an interior hole.

   A conflict is the L = 0 case and needs no separate argument: with every declared
   position excluded, the at-least-one line has nothing left and the sum IS [0 >= 1].
   That is why [propagate] checks for the emptying removal BEFORE making it rather than
   letting [Store.apply]'s [Failed] arm report it -- that arm would hand back the
   derivation of the ONE position it was removing, which is not contradicting.

   WHAT A CONFLICT READ, and why it says so (D-0101, built by M7-T25). An empty-index
   conflict is reached with exactly one position p still in dom(idx), and as[p] is not in
   dom(c). Its FACTS are, per declared position q, the facts behind whichever
   [pos_gone] arm excludes q: the result bound as[q] lies beyond ([c <= hi] or
   [c >= lo]); the index bound q lies beyond; for a hole in c at as[q], the REMOVER's
   facts (a hole is cited through its remover, never as a bound fact: D-0075 found the
   defect of reading a hole and stating only bounds, D-0084 its embedded form);
   for an interior index hole punched under a decision, its puncher's facts. Under a
   decision the derivation above then leaves exactly the negations of those facts --
   "not all of these bounds hold" -- so `rup ~facts >= 1` is unit propagation against it.
   [conflict_facts] collects them and [no_position_conflict] reports them under
   [Store.deriving_ahead], so the derivation is on the page before the line
   ([Store.conflict]'s [c_ahead], introduced for cumulative by D-0096). That is what
   lets 1UIP learning resolve from an element conflict; until M7-T25 the reason was
   [Reason.none] at every depth (D-0091) and nothing was learned.
   The line is ALSO RUP in sequence without the derivation, by the [Single_row] argument
   below: the one live position's rows plus the index ladder and the earlier trace lines
   of every index removal (measured, D-0101) -- the [pol] ahead is what makes that not a
   thing the line has to rely on. At the ROOT the reason stays [Reason.none]: there is no
   branch to learn from and the derivation itself closes to [0 >= 1].

   ---------------------------------------------------------------------------
   Trace lines: a [Single_row] family, on the [Ne] precedent
   ---------------------------------------------------------------------------

   I-X10 requires every trace line to be RUP against the .opb plus the lines before it.
   It holds by an enumeration over the propagator set, kept as a classification table in
   test/unit/test_trace.ml: a [Single_row] family's pruning follows from ONE model
   constraint, a [Needs_derivation] family's needs a derivation written ahead. The
   question I-X10 asks of a new member is whether its trace line is RUP once the facts on
   the line's own tail are assumed. It is, and the reason is the one [Ne] already relies
   on: "one model constraint" is a rule about the CONSTRAINT and not about the row count,
   and `array_int_element` is one constraint posted as 2n rows, the way `int_lin_ne` is
   one constraint posted as two big-M rows whose selector the checker's own unit
   propagation fills in.

     - an INDEX pruning: negate the claim, i.e. assume idx = p. The single row r_ge(p) or
       r_le(p) then forces a bound on the result that the result's own ladder refutes.
       One row and the ladder, and the ladder is the .opb's encoding of the variable
       itself rather than a second constraint (the distinction lib/core/prop/pb.ml's
       entry in test_trace.ml's table already draws).
     - a RESULT pruning: negate the claim and every position whose value disagrees is
       excluded by its own row; the index's ladder then has nothing left. Several rows,
       all of this constraint.

   MEASURED, not argued, for the second one: the result has no direct encoding at all,
   so [Trace.derive_ahead] did not fire for a result pruning even under the old
   trigger, and all seven element models
   plus a scene built to defeat it -- an index HOLE punched by an `int_ne`, so the result
   pruning rests on something [Reason.t] has no fact for -- verify with nothing written
   ahead of their lines. The hole case works because the hole's OWN trace line is already
   on the page: [Trace.emit] writes oldest first, and a trace line is RUP in sequence
   against the .opb plus earlier trace lines (D-0039; I-S4 for a hole's own line), the
   same support a settle line already leans on. It is
   not a second model constraint in I-X10's sense.

   AMENDED BY D-0075 (M7-T13), A HOLE READ UNDER A DECISION. "all seven element models
   plus a scene built to defeat it ... verify" was true of those scenes and false in
   general: the scene that defeats it needs the hole's own trace line to carry a TAIL (a
   hole punched under a decision, not at level 0) AND the pruning that reads the hole to
   fail deeper, so that a line is written for it at all. `2012_tpp` is that scene and
   test/models/element_index_hole_rup_sat.fzn is it reduced. The repair is on the REASON
   side ([index_hole_facts]/[result_hole_facts]), so the cost is that such a line is no
   longer a single-row consequence -- I-X10 gains a second member of the kind
   lib/core/trace.ml's header already names for a settle.

   The index side is measured the same way (D-0082, M7-T17). Before that,
   [derive_ahead] fired on [has_direct], which is true for the index because the
   derivations genuinely cite its direct ids, so a [pol] went ahead of every index line
   whether or not one was needed. The trigger is now [Store.entry]'s [ahead], which this
   module never sets, and every element model -- `element_index_hole_rup_sat`, SAT,
   among them -- verifies with nothing written ahead of an index line either. That is
   [Single_row] measured on both sides.

   AMENDED BY D-0084 (M7-T21), THREE TIMES, AND NONE OF THE THREE IS ABOUT A TRACE LINE.
   Each is about a DERIVATION that some other line embeds, which is how the 26 corpus
   rejections D-0080 found were invisible to every lane above: the trace lines were
   right.

     - A FOREIGN INDEX HOLE ([index_hole_clause]). The [pos_gone] arm for a position the
       index lost to someone else wrote the bare unit [~idx_eq_p]. That is RUP only for a
       level-0 hole. Under a decision it is the corpus's 23-of-26 shape
       `rup +1 ~<v>_eq_<k> >= 1 ;`, written when a second element's factless conflict
       forces this instance's [hole_expl] through [excl_hole]. It now carries the
       puncher's facts. test/models/element_foreign_hole_rup_sat.fzn.
     - ROOT RESIDUE ([alo_of]'s [cancel], [filter_index]). A pruning derivation kept
       every residue literal, so one embedded in another instance's ROOT conflict left
       literals nothing counted. Root-established residue is now cancelled where the
       derivation is built. test/models/element_shared_result_root_unsat.fzn.
     - CURRENCY ([in_order_currency]). An interior index removal concluded [~idx_eq_p],
       while [excl_hole] -- reached when this index is another instance's RESULT -- pairs
       off ORDER literals. It now concludes `~idx_ge_p \/ idx_ge_(p+1)`, like every other
       hole in the store. test/models/element_crossed_root_unsat.fzn.

   The case D-0084 left "not verified" is settled (M7-T22, D-0086): [excl_hole] trusts the
   remover's derivation to conclude the hole in the ORDER currency, and an element result
   that is also in an all_different scope can have its hole punched by Regin, whose
   removal used to conclude over the DIRECT encoding. alldiff.ml now converts an interior
   Regin removal to the order clause itself ([in_order_currency], the forward channelling
   row with divisor 1), so there is one convention for every hole in the store and nothing
   here bridges. test/models/alldiff_regin_hole_element_unsat.fzn is the lane.

   ---------------------------------------------------------------------------
   Snapshotting: a derivation reads the pruning's moment, never the live store (I-X6)
   ---------------------------------------------------------------------------

   Every derivation below is built from the domains as they stood at the moment of the
   pruning. Nothing inside a thunk reads a live domain. What the thunks do read is
   [Encoding]'s constraint ids, which [start_proof] writes once before the first decision
   and never moves -- the same exemption alldiff.ml's header argues.

   REASONS ON DEMAND (D-0214, built by M20-pernode-T2). A pruning reads nothing it does
   not need to DECIDE (which value goes, what the push concludes): it records a [frame]
   -- the index's and the result's domains (versions that read as they were while the
   pruning's entry is on the trail, D-0222), and the trail cut at the push
   ([Store.history], D-0124) -- and both halves of the pruning are built from that
   frame when they are first asked for. The reason is a [Reason.Later] (D-0124's
   channel for a reason materialised later from the trail's history, the one [Linear]
   uses); the derivation's [pos_gone] walk, the removers it looks up and the residue it
   cancels move inside the [Explanation.deferred] that already wrapped it. Every lookup
   that used to be "hoisted to its call site" for I-X6 ([Store.remover],
   [Store.lo_support], the level of an entry) is now answered by the history, which can
   only answer for positions below the pruning, so I-X6 holds by what the readers can
   see rather than by when they run. The frame section below argues why the values are
   the ones the eager code read; the proof bytes are the same on every test model
   (D-0214 section 2).

   ONE STORE CHANGE FOR A RESULT'S GAP (D-0268, M18-coverage-T9). The interior half of
   rule 2 removes every unsupported interior value of the result in ONE store change,
   [View.remove_interior] (store.ml's bulk rule), where it made one change per value. The
   values share a reason already (a pass reads the index's bounds and holes once,
   D-0155) and keep one derivation each, [hole_expl], built when asked and memoised per
   value. Each per-value derivation reads the frame taken before the change plus a
   [pending] record saying which of the change's values come before it, so it reads
   exactly what a per-value removal's own frame read: the values of the same pass below
   it as holes, each with its own derivation (see [frame]). The trace writes one line
   per value in ascending order with the shared facts, as before, so the proof is the
   same bytes (D-0268 measures it); what goes is one trail entry, one frame, one
   [Later] reason and one closure per value: 15.4 million entries of 657 bytes at the
   root of liner-sf fm3_11 (D-0265). A result that IS the index (one variable on both
   sides) keeps one change per value, since a removal there moves the index the next
   value's frame reads. What the closures of a pass keep is two sorted int arrays (the
   live positions and the carried values) and the frame, D-0275: see [mem_sorted].

   COST (the file-by-file review of the propagators, M16-file-review-T2, D-0190; and
   D-0214). A pass is O(n_decl + w_res). A pruning costs two domain reads and one
   history record; the O(n_decl) walk of the dead positions, and the hole facts, are
   paid only when a reason or a derivation is asked for (the trace, conflict analysis,
   or BAGUETTE_DEBUG's agreement check at the push). Without learning or proof nothing
   asks, and building them eagerly was 28 % of a javarouting node (D-0207, the per-node
   cost breakdown).

   ---------------------------------------------------------------------------
   The push log of the result's row: ONE log per store, of the LIVE pushes (D-0372)
   ---------------------------------------------------------------------------

   Under BAGUETTE_ELEMENT_ROW=on (off by default, and then nothing below is allocated,
   registered or read) [pb_row] answers "which push wrote trail entry [i]" from a record
   taken at the push (its side, its bound, the result's other bound and the index's window
   then; see [epush]). D-0359 kept that record in an array PER INSTANCE indexed by trail
   position, so the memory was the number of instances that push times the trail's length,
   and it exhausted the 8 GB heap budget on stable-goods s-d19 (12 654 element constraints)
   and yumi-dynamic p_7 (D-0368 section 7).

   THE LAYOUT. Every instance of one store shares ONE stack [slog], held in a flat int
   array of [stride] = 7 words per record, [| pos; owner; lower; bound; far; l; u |]:
   [pos] the trail position of the entry the push wrote, [owner] the pushing instance's
   [e_id], [lower] 1 for a push of the lower bound, then the four ints of [epush]. No
   record is a heap block of its own, and a push allocates nothing once the array has
   grown to the high-water mark of live pushes.

   THE INVARIANT. After [sync] (run by every push and every question, before anything
   else), the stack holds exactly one record for each trail entry now on the trail that an
   instance of this store wrote with a push of its result's bound, in increasing [pos], and
   nothing else. [sync] keeps it with the store's LOW-WATER MARK (store.ml
   [take_low_water], the reader the stack registers on its first push): every position
   below the mark has stayed on the trail unchanged since the previous [sync], every
   position at or above it may have been popped, so the records at or above it are popped.
   A push then lands at [trail_length - 1], above every record kept, which is why the
   positions stay increasing and a question is a binary search. No hook in the store is
   needed: the mark is exact (store.ml's comment at [take_low_water]) and costs the store
   one comparison per backtrack per registered reader, a reader that exists only once a
   push was logged with the switch on. So the memory is 7 words per live push, the array
   never shrinking below its high-water mark, whatever the number of instances.

   WHY THE ROWS ARE THE SAME BYTES as D-0359's array. The analysis asks [pb_row] of
   instance [t] only about an entry [t] wrote (its [prop], pb_analysis.ml and search.ml's
   [instance_clausal]), and every entry [t] writes that moves a bound of the result's base
   variable is a logged push ([View.set_lo], [View.set_hi] on [Changed]; the interior
   removal leaves both bounds, the per-value removal is the result-as-index case that logs
   nothing and asks nothing). For a logged push both layouts hold the record of that very
   push. For any other entry D-0359's slot held at most a STALE record of an earlier
   branch, which [pb_row]'s check against the trail entry refused (the entry is not a
   bound move of the result), and the stack holds none: both answer "not a logged push".
   [failed], the push that met the other bound, is one option per instance and stays
   there. *)

module Lit = Baguette_proof.Lit
module Encoding = Baguette_proof.Encoding
module Opb = Baguette_proof.Opb

(* The ids of this instance's own rows, by position. A position absent from [r_ge] has
   no such row because the row is VACUOUS -- [c >= as[p]] is forced by the result's
   declared domain, so the clause is the constant true. That is not a gap: the same
   condition makes the derivation that would have cited it unreachable, and [row_ge]
   below says so rather than handing back a wrong id. *)
type rows = {
  r_ge : (int, int) Hashtbl.t;
  r_le : (int, int) Hashtbl.t;
  r_out : (int, int) Hashtbl.t;
}

(* D-0372: the stack of the LIVE result pushes of every instance of one store, under
   BAGUETTE_ELEMENT_ROW=on. Layout and invariant: the header's last section. [s_store] is
   compared physically (one store in a solve; a unit test makes several, one after the
   other), [s_reader] is the low-water reader [sync] takes, [s_rec] holds [s_n] records of
   [stride] ints each. *)
type slog = {
  s_store : Store.t;
  s_reader : int;
  mutable s_rec : int array;
  mutable s_n : int;
}

type t = {
  pos : View.t; (* the 0-based array offset, as a view onto the index variable *)
  res : View.t;
  values : int array;
  enc : Encoding.t;
  rows : rows;
  ibase : Var.t;
  iname : string;
  imap : Lit.affine; (* base value = Lit.unapply imap position *)
  idlo : int;
  idhi : int; (* the INDEX BASE's declared bounds *)
  decl_pos : int list; (* every position the index may declare, ascending *)
  rname : string option; (* [None] for a constant result *)
  rdlo : int;
  rdhi : int;
  elog : elog; (* D-0359: the result pushes, for [pb_row] *)
}

(* D-0359, THE RECORD OF A RESULT PUSH for [pb_row], kept only under
   BAGUETTE_ELEMENT_ROW=on: the push's side, the bound it asked for, the index's window of
   positions [e_l, e_u] when it was made, and [e_far], the result's OTHER bound before the
   push (its upper bound for a lower push), where the row's thresholds stop. The pushes
   that wrote a trail entry live in the store's shared [slog] (D-0372, the header's last
   section), tagged with [e_id]; [e_home] is that log, found at this instance's first
   logged push. [failed] is the push that met the result's other bound, with the trail's
   length then. [pb_row] checks a record against the trail entry before using it. *)
and epush = { e_lower : bool; e_bound : int; e_far : int; e_l : int; e_u : int }

and elog = {
  e_id : int;
  mutable e_home : slog option;
  mutable failed : (int * epush) option;
}

let name = "array_int_element"
let consistency = Propagator.Domain
let vars t = View.vars t.pos @ View.vars t.res

(* ------------------------------------------------------------------- the .opb rows *)

(* Posted by lib/flatzinc/compile.ml before the .opb is written, over the views it is
   about to hand [make]. It lives here rather than in lib/proof/encoding.ml (where
   [add_all_different] is) so that the rows and the derivations that cite them are read
   together; [Encoding.add_constraint] is the committing door either way. *)
let post_rows enc ~(index_name : string) ~(imap : Lit.affine) ~(result : Encoding.view)
    ~(values : int array) ~(positions : int list) : rows =
  let rows =
    { r_ge = Hashtbl.create 16; r_le = Hashtbl.create 16; r_out = Hashtbl.create 4 }
  in
  let n = Array.length values in
  let post tbl p guard cond =
    match cond with
    | Encoding.Holds -> () (* the clause is the constant true: no row, and none needed *)
    | Encoding.Fails ->
        Hashtbl.replace tbl p (Encoding.add_constraint enc (Opb.clause guard))
    | Encoding.Cond l ->
        Hashtbl.replace tbl p (Encoding.add_constraint enc (Opb.clause (guard @ [ l ])))
  in
  List.iter
    (fun p ->
      let bp = Lit.unapply imap p in
      let lo, hi = Encoding.domain enc index_name in
      if bp >= lo && bp <= hi then
        (* "idx <> p", over the order encoding. Empty exactly when the index is declared
           fixed at [p], where it is the constant FALSE and the row degenerates to its
           result half -- which is right: the index IS p, so p's demand on c is
           unconditional. *)
        let guard = Encoding.ne_clause enc index_name bp in
        if p < 0 || p >= n then
          Hashtbl.replace rows.r_out p (Encoding.add_constraint enc (Opb.clause guard))
        else (
          post rows.r_ge p guard (Encoding.view_ge enc result values.(p));
          post rows.r_le p guard (Encoding.view_le enc result values.(p))))
    positions;
  rows

(* ------------------------------------------------------------------ construction *)

(* An instance's tag in the shared push log (D-0372): distinct for every instance made in
   this process, which is all [pb_row]'s owner check needs. *)
let next_id = ref 0

let fresh_id () =
  incr next_id;
  !next_id

(* Reads both views' domains, so it must be called before anything has narrowed them --
   the requirement [Linear.make] and [Alldiff.make] state, and for the same reason: a
   derivation speaks in the DECLARED ladder's currency (D-0010, a bound fact is a chain
   of order literals counted from the declared bound). *)
let make store enc ~rows ~(pos : View.t) ~(res : View.t) ~(values : int array) =
  let ibase =
    match View.base_var pos with
    | Some v -> v
    | None ->
        invalid_arg
          "Element.make: the index must be a view onto a variable -- a constant index is \
           decomposed to int_eq by lib/flatzinc/compile.ml"
  in
  let imap = match View.map_of pos with Some m -> m | None -> assert false in
  let d = Store.get store ibase in
  let idlo = Domain.lo d and idhi = Domain.hi d in
  let ends = [ Lit.apply imap idlo; Lit.apply imap idhi ] in
  let plo = List.fold_left Int.min (List.hd ends) ends in
  let phi = List.fold_left Int.max (List.hd ends) ends in
  let rd = View.domain store res in
  {
    pos;
    res;
    values;
    enc;
    rows;
    ibase;
    iname = Store.name store ibase;
    imap;
    idlo;
    idhi;
    decl_pos = List.init (phi - plo + 1) (fun i -> plo + i);
    rname = Option.map (Store.name store) (View.base_var res);
    rdlo = Domain.lo rd;
    rdhi = Domain.hi rd;
    elog = { e_id = fresh_id (); e_home = None; failed = None };
  }

(* The declared positions, which is what [post_rows] must be given so that every row a
   derivation may cite exists. Exposed because compile.ml posts the rows before [make]
   has anything to read them off. *)
let declared_positions store ~(pos : View.t) =
  match (View.base_var pos, View.map_of pos) with
  | Some v, Some m ->
      let d = Store.get store v in
      let a = Lit.apply m (Domain.lo d) and b = Lit.apply m (Domain.hi d) in
      let lo = Int.min a b and hi = Int.max a b in
      List.init (hi - lo + 1) (fun i -> lo + i)
  | _ ->
      invalid_arg "Element.declared_positions: the index must be a view onto a variable"

(* ------------------------------------------------------------------- explanations *)

let range a b = List.init (Int.max 0 (b - a + 1)) (fun i -> a + i)
let cite id = Explanation.term 1 (Explanation.model_row id)

let need what = function
  | Some id -> id
  | None ->
      invalid_arg
        (Printf.sprintf
           "Element: %s has no constraint id. Every id this module names is posted by \
            Element.post_rows or materialised by Encoding.start_proof from the \
            Encoding.request_direct calls lib/flatzinc/compile.ml makes for an \
            array_int_element's index and result; a forced explanation without one means \
            the two have drifted apart."
           what)

let row_ge t p = need "r_ge" (Hashtbl.find_opt t.rows.r_ge p)
let row_le t p = need "r_le" (Hashtbl.find_opt t.rows.r_le p)
let row_out t p = need "r_out" (Hashtbl.find_opt t.rows.r_out p)

(* [~x_ge_(u+1) \/ x_ge_u], the ladder rung every telescoping sum below is built from.
   It exists for every [u] strictly inside the declared range, which is exactly the
   range each caller asks over. *)
let res_rung t u =
  match t.rname with
  | None ->
      invalid_arg
        "Element: a constant result has no ladder -- no rung should be asked for"
  | Some x -> need "result ladder rung" (Encoding.consistency_id t.enc x u)

let idx_rung t u = need "index ladder rung" (Encoding.consistency_id t.enc t.iname u)
let base_of t p = Lit.unapply t.imap p

(* ---- recovering the direct form of a row (the [pair_amo] trick) ---- *)

(* The channelling halves of [idx = p] that EXIST. [direct_lo_id] is [None] at the
   declared lower bound and [direct_hi_id] at the declared upper one, where the
   implication is the constant true -- and [Encoding.ne_clause] drops exactly the same
   order literal at exactly the same bound, which is what keeps the sum below balanced
   without either side having to know about the other. *)
let idx_halves t p =
  let bp = base_of t p in
  List.filter_map Fun.id
    [ Encoding.direct_lo_id t.enc t.iname bp; Encoding.direct_hi_id t.enc t.iname bp ]

(* A row of this instance's, restated over the DIRECT literal of the index.

   The row says [idx <> p \/ R] with [idx <> p] spelled as up to two order literals;
   each channelling half [~idx_eq_p \/ <the negation of one of them>] cancels one of
   them and contributes one [~idx_eq_p]. With [h] halves present the sum is
   [R + h ~idx_eq_p >= 1], and dividing by [h] leaves [R \/ ~idx_eq_p] -- the form every
   derivation below is written in. [h = 0] is the declared-fixed index, where the row
   already IS [R] and the divisor is 1. *)
let restate t row p =
  let halves = idx_halves t p in
  let h = List.length halves in
  Explanation.combine (cite row :: List.map (fun id -> cite id) halves) (Int.max 1 h)

let implies_ge t p = restate t (row_ge t p) p
let implies_le t p = restate t (row_le t p) p
let implies_out t p = restate t (row_out t p) p

(* ---- shape 1: why a position is impossible ---- *)

(* [~idx_eq_p \/ c_ge_(hi+1)], for as[p] above the result's current window. *)
let excl_above t p ~bhi:hi =
  let w = t.values.(p) in
  Explanation.combine
    (Explanation.term 1 (implies_ge t p)
    ::
    (* Above the result's DECLARED range there is no [c >= w] literal to cancel and no
       ladder to walk down: [Encoding.view_ge] answered [Fails], so r_ge(p) is already
       the unit row and [implies_ge] already derives [~idx_eq_p] outright. Asking for a
       rung outside the declared range is how this read before it was measured, and
       [res_rung] refuses rather than inventing one. *)
    (if w > t.rdhi then [] else Explanation.cite_rows (res_rung t) (hi + 1) (w - 1)))
    1

(* [~idx_eq_p \/ ~c_ge_lo], for as[p] below it. *)
let excl_below t p ~blo:lo =
  let w = t.values.(p) in
  Explanation.combine
    (Explanation.term 1 (implies_le t p)
    :: (if w < t.rdlo then [] else Explanation.cite_rows (res_rung t) (w + 1) (lo - 1)))
    1

(* [~idx_eq_p], for as[p] a HOLE in the result: r_ge(p) and r_le(p) pair off against the
   hole's own two-literal line, leaving [2 ~idx_eq_p >= 1]. *)
let excl_hole t p ~hole =
  Explanation.combine
    [
      Explanation.term 1 (implies_ge t p);
      Explanation.term 1 (implies_le t p);
      Explanation.term 1 hole;
    ]
    2

let excl_out t p = implies_out t p

(* [~idx_eq_p \/ <the index bound that excluded p>], for a position outside the INDEX's
   own current window -- the same telescoping alldiff.ml's [excl] does, in the index's
   base-value space. *)
let idx_excl_below t p ~blo =
  let bp = base_of t p in
  Explanation.combine
    (cite (need "index d_hi" (Encoding.direct_hi_id t.enc t.iname bp))
    :: Explanation.cite_rows (idx_rung t) (bp + 1) (blo - 1))
    1

let idx_excl_above t p ~bhi =
  let bp = base_of t p in
  Explanation.combine
    (cite (need "index d_lo" (Encoding.direct_lo_id t.enc t.iname bp))
    :: Explanation.cite_rows (idx_rung t) (bhi + 1) (bp - 1))
    1

(* ---------------------------------------------------------------- the frame (D-0214)

   WHAT A PRUNING RECORDS, so that its reason and its derivation can be built when they
   are asked for rather than at the pruning. Most prunings are never asked: building
   them eagerly was 57 % of this module's samples on javarouting, about 28 % of a node
   without learning or proof (D-0207 section 5 item 3; the frame is M20-pernode-T2's).

   Everything the eager code read at a pruning was one of four things, and a [frame] holds
   each of them as of that moment:

     - the index's and the result's DOMAINS ([di], [dr]): VERSIONS (D-0222, a
       [Domain.t]'s holes are a prefix of a log that only grows while the pruning's
       entry is on the trail, lib/core/domain.ml), so holding the pointer IS holding the
       domain then. [dr] is the result BASE's domain, read through [View.lo_in] and its
       twins; for a constant result it is never read;
     - which trail entry REMOVED a value ([remover_at]), its ARENA explanation
       ([removal_explanation_at], the entry's derivation of that value: its arena
       explanation, or one value's of a bulk entry, D-0268) and whether a trail position
       is at the ROOT ([at_root_at]);
     - which entry SUPPORTS a bound ([Store.lo_support_at]/[hi_support_at]).

   The last three are answered from [h], the trail cut at the pruning ([Store.history],
   D-0124). While the pruning's entry is on the trail every position below it holds the
   record it held at the push (I-T1: a backtrack restores exactly, and nothing below a
   live entry is rewritten), so each of them answers exactly what the live store
   answered then: [Store.remover] with [~before] at the cut finds the same entry (the first
   entry on the variable whose [now] lost the value, kept iff it lies below the cut), a
   level mark below the cut is the same mark, and [support_before] walks back past the
   cut. So a reason or a derivation rebuilt from the frame is the one the eager code built,
   value for value; the bytes do not move (D-0214 section 2).

   The three readers ([Store.remover_at], [Store.removal_explanation_at], [Store.at_root_at])
   live in store.ml's history section (moved there by M21-memory-T3, D-0222, as D-0214
   had asked); each is one call on a position below the cut, and none can read past it. *)
type frame = { h : Store.history; di : Domain.t; dr : Domain.t; pend : pending option }

(* THE VALUES OF ONE BULK REMOVAL THAT COME BEFORE [p_upto] (D-0268). The interior rule
   removes its result's unsupported values as ONE store change ([Store.remove_interior])
   where it used to make one per value, ascending. Each per-value derivation used to read
   a frame taken just before its own removal, so it saw the values of the same pass
   below it as holes already, each with its own remover; a dead position carrying such
   a value is then excluded by [excl_hole] citing that value's derivation, where a value
   above it is still in the result. A per-value derivation of the bulk reads the frame
   taken before the bulk, plus this record: [w] counts as a hole iff [p_in w] (it is one
   of the bulk's values) and [w < p_upto] (it came before), and its remover's derivation
   is [p_expl w], the bulk's own, memoised. So [res_mem] and [hole_line] below answer
   exactly what the per-value frame answered, and the derivation is the same tree, value
   for value. Values are the VIEW's, as [res_mem]'s argument is. *)
and pending = { p_upto : int; p_in : int -> bool; p_expl : int -> Explanation.t }

let frame t store =
  let di = Store.get store t.ibase in
  {
    h = Store.history store;
    di;
    dr = (match View.base_var t.res with Some rv -> Store.get store rv | None -> di);
    pend = None;
  }

let pending_gone fr w =
  match fr.pend with Some p -> w < p.p_upto && p.p_in w | None -> false

let remover_at = Store.remover_at
let removal_explanation_at = Store.removal_explanation_at
let at_root_at = Store.at_root_at
let res_lo t fr = View.lo_in fr.dr t.res
let res_hi t fr = View.hi_in fr.dr t.res
let res_mem t fr w = View.mem_in fr.dr t.res w && not (pending_gone fr w)

(* The trail entry that punched [bp] out of the index, or [None]. [Store.remover]
   answers from the variable's own entry history by binary search (D-0088), and it is
   the entry a backward walk of the whole trail would find: the
   walk's predicate (on [ibase], [bp] in [old], not in [now]) is [Store.remover_scan]'s,
   started at the same position, and [Store.remover] agrees with that scan under
   [BAGUETTE_DEBUG] by physical equality. Read from the frame's history (I-X6, D-0214).
   (That walk was the code until D-0155, M11-complexity-T8: [index_hole_clause] and
   [conflict_facts] each repeated it over every dead position, O(positions x trail) per
   pruning.) *)
let index_hole_puncher t fr bp = remover_at fr.h ~var:t.ibase bp

(* The line that took [w] out of the result, or [None] when nothing did.

   Read from the frame's HISTORY, never from the live store: which trail entry witnesses a
   hole can change or vanish on a backtrack between the pruning and whenever the
   explanation is rendered, which is I-X6 and the trap lib/core/prop/linear.ml's
   [explain_cross_conflict] header describes at length. Until D-0214 that was ensured by
   reading it eagerly at the call site; the history answers the same entry later.

   The entry this finds always punched a HOLE rather than moved a bound, and that is
   forced by the caller's guard rather than checked here: the caller has already
   established [lo(c) <= w <= hi(c)], and a bound move that removed [w] would have left
   [w] outside the current bounds, since bounds only tighten. *)
let hole_line t fr w =
  match fr.pend with
  | Some p when w < p.p_upto && p.p_in w -> Some (p.p_expl w)
  | _ -> (
      match View.base_var t.res with
      | None -> None
      | Some rv ->
          let bw =
            match t.res with
            | View.Affine { map; _ } -> Lit.unapply map w
            | View.Const _ -> w
          in
          Option.map
            (fun e -> removal_explanation_at fr.h e bw)
            (remover_at fr.h ~var:rv bw))

(* An interior INDEX hole that this propagator did not punch, as the clause a summand
   may cite (D-0084, built by M7-T21).

   THE RULE: a hole punched at level 0 is the bare unit [~idx_eq_p]; a hole punched
   under a decision is `~idx_eq_p \/ ~<the puncher's facts>`.

   WHY. The bare unit was once used for both, asserted as a [rup]. It is RUP only when the
   hole is a consequence of the model alone, which is true of a hole punched at LEVEL 0
   and false of one punched under a decision: the hole's own trace line is `~idx_ge_p \/
   idx_ge_(p+1) \/ ~<the puncher's facts>`, and with nothing assumed but [idx_eq_p] those
   facts are not falsified, so unit propagation never fires it. 3.0.2 refuses the line,
   `test/models/element_foreign_hole_rup_sat.fzn` is the scene, and it is the 23-of-26
   shape D-0080 found in the corpus (`rup +1 ~<v>_eq_<k> >= 1 ;` at a level > 0, empty
   tail). The line is reached only when ANOTHER element's derivation embeds this one --
   [excl_hole] cites the result hole's remover's explanation, which is this module's
   [hole_expl] -- and that derivation is forced, which a factless conflict does when
   search.ml writes its derivation on the page (the arm D-0040 introduced).

   The repair is alldiff.ml's [Gone_hole] arm, verbatim in kind: carry the PUNCHER's
   facts into the clause, `~idx_eq_p \/ ~facts`, which is RUP against the hole's own
   trace line plus the channelling halves (assume idx_eq_p and the facts; the halves set
   idx_ge_p and ~idx_ge_(p+1); the hole's line is then falsified). The leftover literals
   stay in the row, which is the same globally valid "pruning disjoined with what it
   read" every other arm of [pos_gone] already derives. A level-0 hole keeps the bare unit
   -- it is RUP there, and keeping it leaves every proof that never reaches a deep foreign
   hole byte-identical. The remover is found from the frame's history (I-X6, D-0214).

   THE PUNCHER IS FOUND WHEN THIS IS CALLED, ITS LITERALS ARE NOT (M11-complexity-T11).
   The clause used to be materialised here, so every pruning of this instance copied every
   foreign hole's puncher's literals once per dead position -- O(dead x facts) words per
   entry, with facts growing along the branch. On 2011_black-hole_9 (--no-proof, node 40,
   the same trail of 24 928 entries) the live heap goes from 1 193 MB to 291 MB, the
   arena's share from 965 MB to 63 MB. What the thunk keeps is the puncher's [Reason.t],
   which is frozen data (a [Facts] list, or a [Later] reading a history that is live as
   long as the puncher is on the trail -- and the puncher is BELOW this pruning, so it
   outlives every arena slot that can hold this thunk). The literals, their order and the
   clause are the ones the eager call built, so every proof byte is the same. *)
let index_hole_clause t fr bp =
  let unit = Lit.negate (Lit.eq t.iname bp) in
  match index_hole_puncher t fr bp with
  | Some e when not (at_root_at fr.h e.Store.pos) ->
      let reason = e.Store.reason in
      Explanation.deferred (fun () ->
          Explanation.clause (unit :: List.map Lit.negate (Reason.lits reason)))
  | Some _ | None -> Explanation.clause [ unit ]

(* WHAT A SHAPE-1 LINE LEAVES BEHIND, so that a conflict can cancel it.

   Each arm of [pos_gone] derives [~idx_eq_p] disjoined with AT MOST ONE bound literal --
   the bound it read. For a PRUNING that residue is exactly right: it makes the derived
   row the globally valid "the pruning, disjoined with the bounds it rests on", the shape
   lib/core/prop/ne.ml's clause already has, sound at any level. For a CONFLICT it is
   fatal -- a row with literals left in it is not contradicting, which 3.0.2 says in as
   many words ("The constraint with ID n is not contradicting, as specified by the hint")
   and which this row measured on its own two-element scene before it was tracked.

   So the residue is carried out of [pos_gone] as data rather than recomputed, because
   the count has to be EXACT: one copy of the cancelling line per copy of the literal,
   and the arms that leave nothing (a value outside the result's DECLARED range, where
   the literal does not exist at all) must contribute nothing. Recomputing that from the
   domains at the conflict site is the kind of agreement-by-comment D-0026 exists to
   refuse (D-0026 keeps a pruning's reason and its justification as two values built
   together, so that they cannot drift). *)
type residue =
  | R_none
  | R_res_hi of int (* leaves [c_ge_(hi+1)]; cancelled by the line stating c <= hi *)
  | R_res_lo of int (* leaves [~c_ge_lo];    cancelled by the line stating c >= lo *)
  | R_idx_lo of int
  | R_idx_hi of int

(* Why position [p] is not available, as a line deriving [~idx_eq_p] -- possibly
   disjoined with bound literals of the result or of the index, which is the globally
   valid form and the one a PRUNING wants.

   The last two arms are the only [Explanation.Clause] in this module, and both are the
   case "an interior hole in the INDEX, punched by something that is not this
   propagator" -- today only [Ne] can do that. A clause is what alldiff.ml reaches for in
   the same position and for the same reason: [Explanation.t] cannot ask for "the id of
   the line that states this fact" (D-0009's open ADT gap), and [Justify.emit_clause]
   consults the claim index (M2-T9, literal to defining proof line, filled by [Trace])
   and mints nothing. The cost is stated rather than
   hidden: a conflict whose derivation reaches one of these arms rests on a clause.
   Until D-0131 that routed it the D-0022 way and left this module's [pol] decorative
   FOR THAT CONFLICT; every root conflict now closes on its trace instead. *)
let pos_gone t fr p =
  let n = Array.length t.values in
  (* WHICH ARM is decided from the frame; BUILDING it is deferred, and the split is not
     stylistic. The arm depends on the store and must be pinned at the moment of the
     pruning (I-X6), which the frame is (D-0214). The construction depends on [Encoding]'s constraint
     ids, which do not exist at all until [Encoding.start_proof] runs -- a unit test that
     propagates without writing a proof is the ordinary case, and forcing the lookup
     eagerly would make it raise [need]'s diagnostic where nothing is wrong. *)
  let later f = Explanation.deferred f in
  if p < 0 || p >= n then (later (fun () -> excl_out t p), R_none)
  else
    let w = t.values.(p) in
    let rlo = res_lo t fr and rhi = res_hi t fr in
    if w > rhi then
      ( later (fun () -> excl_above t p ~bhi:rhi),
        if w > t.rdhi then R_none else R_res_hi rhi )
    else if w < rlo then
      ( later (fun () -> excl_below t p ~blo:rlo),
        if w < t.rdlo then R_none else R_res_lo rlo )
    else if not (res_mem t fr w) then
      match hole_line t fr w with
      | Some hole -> (later (fun () -> excl_hole t p ~hole), R_none)
      | None -> (Explanation.clause [ Lit.negate (Lit.eq t.iname (base_of t p)) ], R_none)
    else
      (* as[p] is still available, so p left dom(idx) for a reason of the index's own. *)
      let bp = base_of t p in
      let dlo = Domain.lo fr.di and dhi = Domain.hi fr.di in
      if bp < dlo then (later (fun () -> idx_excl_below t p ~blo:dlo), R_idx_lo dlo)
      else if bp > dhi then (later (fun () -> idx_excl_above t p ~bhi:dhi), R_idx_hi dhi)
      else (index_hole_clause t fr bp, R_none)

(* ---- shape 2: what the live positions force about the result ---- *)

(* [sum_{p live} idx_eq_p \/ <lits> >= 1]: the declared at-least-one line, narrowed by
   one [pos_gone] per dead position. Each cancels its own term and leaves the degree at
   1, exactly as alldiff.ml's [alo_over] does over a Hall set. *)
(* A bound the SEARCH established, cited by [Explanation.Defining] (D-0064: a summand
   that carries the id of the unit line stating a bound fact; lib/core/explanation.ml's
   header, "[Defining], and why it is a SUMMAND"). M4-T3 built this module before that
   constructor existed and stood in with [Explanation.term c (Explanation.clause [l])] --
   the right arithmetic wearing the wrong label, per explanation.ml's own words -- which
   cancels the term but, because a [Clause] may be any width, is not an EXACT
   cancellation, and trips the search of that time into routing every conflict that used
   it the D-0022 way (`conclusion UNSAT` citing the empty clause, this module's own [pol]
   left decorative; that routing is gone since D-0131). [Explanation.defining] cites a
   UNIT line and is exact, so a root conflict built only from [Defining] summands closes
   on its own [pol].

   [established_at_root] mirrors lib/core/prop/alldiff.ml's function of the same name
   (kept as two functions because alldiff.ml was another task's file when this was
   written, and because this one reads a history where alldiff's reads the store):
   whether the trail entry supporting a bound was pushed at the root, true for a bound
   that has never moved. A bound the ROOT fixpoint set is a consequence of the model and
   stays true and citable at ANY search depth; one a DECISION set is not (D-0064's level
   rule) -- so, unlike the old blanket "only at [Store.level store] = 0", the check below
   is per LITERAL, not per conflict, and it fires above level 0 exactly when the specific
   bound cited happened to be a root one. It reads a HISTORY, never the store: the support
   arrays are live store state that a later backtrack can invalidate, which is why
   alldiff.ml's [snap_of] snapshots [s_lo_root]/[s_hi_root] before wrapping anything in
   [deferred]. [Store.lo_support_at] walks the support back to below the cut, and a level
   mark below the cut does not move while the cut is live, so the answer is the one the
   store gave at the cut (D-0214). The conflict paths pass the live history
   ([Store.history store]), where it is the store's own answer. *)
let established_at_root h v ~lower =
  let sup = if lower then Store.lo_support_at h v else Store.hi_support_at h v in
  sup = Store.no_support || at_root_at h sup

(* One cancelling line per copy of each residue literal, when established at root;
   otherwise the group contributes nothing and the residue's term stays in the
   at-least-one row uncancelled -- not a loss, because only a ROOT conflict's derivation
   must close to [0 >= 1] on its own, and under a decision the branch is closed by its
   nogood, which is RUP over the branch's trace lines (D-0018), regardless. The values are
   read off the residues rather than from the store, so the line cancelled is the bound
   the exclusion actually read, and the multiplicity is the number of exclusions that read
   it. Reads the frame only (see above), so it may run inside the [Explanation.deferred]
   its caller wraps around the combine (D-0214). *)
let residue_cancel t fr ~dead =
  let rn = match t.rname with Some x -> x | None -> "" in
  let group sel lit_of var_opt ~lower =
    match List.filter_map (fun (_, r) -> sel r) dead with
    | [] -> []
    | vs -> (
        match var_opt with
        | None -> []
        | Some var ->
            if established_at_root fr.h var ~lower then
              [ Explanation.defining (List.length vs) (lit_of (List.hd vs)) ]
            else [])
  in
  group
    (function R_res_hi h -> Some h | _ -> None)
    (fun h -> Lit.le rn h)
    (View.base_var t.res) ~lower:false
  @ group
      (function R_res_lo l -> Some l | _ -> None)
      (fun l -> Lit.ge rn l)
      (View.base_var t.res) ~lower:true
  @ group
      (function R_idx_lo l -> Some l | _ -> None)
      (fun l -> Lit.ge t.iname l)
      (Some t.ibase) ~lower:true
  @ group
      (function R_idx_hi h -> Some h | _ -> None)
      (fun h -> Lit.le t.iname h)
      (Some t.ibase) ~lower:false

(* Membership in [live] through a table (D-0155, M11-complexity-T8), where it was a
   [List.mem] per declared position -- O(|decl_pos| x |live|) on every pruning's eager
   explanation, and [filter_result] builds one per hole it punches. Same positions, same
   order: the walk is still over [t.decl_pos]. *)
(* Keyed by a value, hashed by the value itself (D-0384): [Int.hash] is the generic hash, a C
   call at every probe, and a removal's derivation memo below ([expl_of]) is asked once per
   hole every time a settle cites one -- 26 % of a proved 2015_is node. The identity keeps
   consecutive values in consecutive buckets, as [Writer.Itbl]'s does for consecutive ids
   (D-0369 section 1): a multiplicative hash was measured and gave back the gain (2015_is
   0.68 of main's cycles with the identity, 1.00 with the multiply). The tables are only
   asked [mem]/[find_opt] and told [replace]; nothing iterates them, so the bucket layout
   reaches no output. *)
module Int_tbl = Hashtbl.Make (struct
  type t = int

  let equal = Int.equal
  let hash (x : int) = x land max_int
end)

let int_set l =
  let s = Int_tbl.create ((2 * List.length l) + 1) in
  List.iter (fun x -> Int_tbl.replace s x ()) l;
  s

(* WHAT A PRUNING'S CLOSURES KEEP (D-0275, M21-memory-T3). A derivation built when asked
   reads the pass's LIVE POSITIONS, and a bulk removal's per-value derivations (D-0268) read
   which values the bulk removed. Each closure used to keep them as the pass built them for
   its own use: the live positions as a list (3 words a position) and a hash table of them
   ([int_set], built when first forced and kept), the values the live positions carry as a
   hash table (a 2^k bucket array and 4 words a value). On the warehouse instances that was
   6.2 KB per bulk entry, 200 MB of oly20's trail (D-0275 section 2). They are kept as
   SORTED INT ARRAYS now, one word a position or a value, and asked by binary search
   ([mem_sorted]); a closure turns its array back into the list it walks when it is forced.
   The positions are [t.decl_pos]'s, ascending, and the values are sorted and deduplicated
   when the array is built, so every membership answer, and the order of every walk, is the
   one the list and the tables gave: the derivations are the same trees. *)
let mem_sorted (a : int array) x =
  let rec go lo hi =
    if lo >= hi then false
    else
      let mid = (lo + hi) lsr 1 in
      let y = a.(mid) in
      if y = x then true else if y < x then go (mid + 1) hi else go lo mid
  in
  go 0 (Array.length a)

(* [alive] is the pass's live positions, ascending ([live_positions] filters [t.decl_pos]),
   as an array built once per pass for its two pushes and every hole it punches (a lever of
   the file-by-file review, M16-file-review-T2, D-0190, which shared one table; D-0275 made
   it the array). *)
let dead_positions t fr ~alive =
  List.filter_map
    (fun p -> if mem_sorted alive p then None else Some (pos_gone t fr p))
    t.decl_pos

(* [cancel] is [residue_cancel] over the same [dead], computed by the caller from the
   same frame (D-0084, M7-T21). THE RULE: a pruning's derivation cancels its
   root-established residue too, not only a conflict's. WHY: the argument that "only a
   ROOT conflict's derivation must close" is true of THIS module's conflicts and false of
   a derivation EMBEDDED in one: [excl_hole] cites the remover of
   a result hole by its explanation, which is another element instance's [hole_expl] when
   two elements share a result, and that instance's residue then arrives uncounted in a
   root conflict that must close. 3.0.2: "The constraint with ID n is not contradicting"
   (test/models/element_shared_result_root_unsat.fzn). Cancelling the root-established
   residue HERE makes a pruning derivation at the root exact, so whatever embeds it gets
   exactly `~idx_eq_p` or `c <> v` and nothing else. Above the root it cancels only what
   the root established, which leaves the row stronger and still globally valid. *)
let alo_of t ~dead ~cancel =
  Explanation.deferred (fun () ->
      Explanation.combine
        (cite (need "at-least-one" (Encoding.at_least_one_id t.enc t.iname))
         :: List.map (fun (e, _) -> Explanation.term 1 e) dead
        @ cancel)
        1)

(* [~idx_eq_p \/ ~c_ge_(b+1)] for a live position whose value is at most [b]. *)
let at_most_from t p ~b =
  Explanation.combine
    (Explanation.term 1 (implies_le t p)
    :: Explanation.cite_rows (res_rung t) (t.values.(p) + 1) b)
    1

(* [~idx_eq_p \/ c_ge_a] for a live position whose value is at least [a]. *)
let at_least_from t p ~a =
  Explanation.combine
    (Explanation.term 1 (implies_ge t p)
    :: Explanation.cite_rows (res_rung t) a (t.values.(p) - 1))
    1

(* The dead positions and the cancellation of their residue, read from the frame (D-0214)
   when the derivation is first forced rather than at the pruning. The [lazy] is kept by the
   closure, so a re-forcing after [Justify] releases the thunk cites the same position
   thunks the first forcing did, exactly as the list the eager code built and captured. *)
let dead_and_cancel t fr ~alive =
  lazy
    (Store.check_history fr.h;
     let dead = dead_positions t fr ~alive in
     (dead, residue_cancel t fr ~dead))

let push_hi_expl t fr ~alive ~b =
  let dc = dead_and_cancel t fr ~alive in
  Explanation.deferred (fun () ->
      let dead, cancel = Lazy.force dc in
      let live = Array.to_list alive in
      Explanation.combine
        (Explanation.term 1 (alo_of t ~dead ~cancel)
        :: List.map (fun p -> Explanation.term 1 (at_most_from t p ~b)) live)
        (List.length live))

let push_lo_expl t fr ~alive ~a =
  let dc = dead_and_cancel t fr ~alive in
  Explanation.deferred (fun () ->
      let dead, cancel = Lazy.force dc in
      let live = Array.to_list alive in
      Explanation.combine
        (Explanation.term 1 (alo_of t ~dead ~cancel)
        :: List.map (fun p -> Explanation.term 1 (at_least_from t p ~a)) live)
        (List.length live))

(* [~c_ge_v \/ c_ge_(v+1)] -- "c <> v" -- for a value no live position carries. The two
   halves arrive with different coefficients ([na] positions below [v], [nb] above), so
   each is padded up to their maximum with its own literal axiom before the division:
   D-0009's weakening, used exactly as alldiff.ml's [pair_amo] uses it. *)
let hole_expl t fr ~alive ~v =
  (* [m = 0] below is exactly no live position: [v] is carried by no live position, so
     every live position is below or above it. Refused here, at the pruning, as before
     D-0214. *)
  if Array.length alive = 0 then
    invalid_arg "Element.hole_expl: no live position, which is a conflict and not a hole";
  let rn = match t.rname with Some x -> x | None -> assert false in
  let dc = dead_and_cancel t fr ~alive in
  Explanation.deferred (fun () ->
      let dead, cancel = Lazy.force dc in
      let live = Array.to_list alive in
      let below = List.filter (fun p -> t.values.(p) < v) live in
      let above = List.filter (fun p -> t.values.(p) > v) live in
      let na = List.length below and nb = List.length above in
      let m = Int.max na nb in
      let pad k lit = if k > 0 then [ Explanation.weaken [ (k, lit) ] ] else [] in
      Explanation.combine
        (Explanation.term 1 (alo_of t ~dead ~cancel)
         :: List.map (fun p -> Explanation.term 1 (at_most_from t p ~b:(v - 1))) below
        @ List.map (fun p -> Explanation.term 1 (at_least_from t p ~a:(v + 1))) above
        @ pad (m - na) (Lit.negate (Lit.ge rn v))
        @ pad (m - nb) (Lit.ge rn (v + 1)))
        m)

(* ---------------------------------------------------------------------- reasons *)

(* The bounds this propagator reads. Both views, always, because both filtering rules
   read both -- and an over-stated fact is a weaker trace line, never an unsound one,
   where an under-stated one breaks I-P5 (every bound move carries the facts its trace
   line negates). [Reason.lit_of_fact] drops whichever are still at
   their declared value. The index's HOLES are not here and cannot be -- [Reason.t] has no
   fact for one. The discharge that used to be written here was WRONG, and D-0075 is the
   record of it: it said the checker re-derives the hole from this constraint's own
   rows or "from the hole's own earlier trace line", and the second half does not hold: a
   hole's trace line has a TAIL, and `rup` cannot fire it unless that tail is falsified.
   What closes the gap is [index_hole_facts]/[result_hole_facts] below, which put the
   PUNCHER's reason on this line's tail. Read them before the I-X10 section of the module
   header, whose measurement did not reach this case. *)
let bound_facts t fr =
  let idx =
    [
      Reason.at_least ~name:t.iname ~decl:t.idlo (Domain.lo fr.di);
      Reason.at_most ~name:t.iname ~decl:t.idhi (Domain.hi fr.di);
    ]
  in
  match t.rname with
  | None -> idx
  | Some rn ->
      idx
      @ [
          Reason.at_least ~name:rn ~decl:t.rdlo (res_lo t fr);
          Reason.at_most ~name:rn ~decl:t.rdhi (res_hi t fr);
        ]

(* ------------------------------------------------------------------ hole facts

   THE RULE (D-0075, built by M7-T13): a pruning that READ a hole carries, on its trace
   line's tail, the reason of the entry that punched the hole.

   WHY. [bound_facts] above cannot state the holes, and the old belief that the checker
   re-derives them "from the hole's own earlier trace line" is false; `2012_tpp` is where
   it was caught. A hole's own trace line is a clause with its own
   TAIL -- the facts the propagator that punched the hole read. [rup] is unit propagation,
   so that line only fires once its tail is falsified, and the tail is not falsified by
   negating a line that never mentions it. The reproducer is
   `test/models/element_index_hole_rup_sat.fzn`, where the result push had NO tail at all
   (every bound still at its declared value) and the line said, unconditionally, something
   the model does not entail.

   So the facts have to travel. [Reason.t] still has no fact for a hole -- and a hole fact
   could not go on a clause tail anyway, since the negation of `x <> v` is the CONJUNCTION
   `x >= v /\ x <= v` and a clause tail holds literals. What travels instead is the reason
   of the trail entry that PUNCHED the hole, which is bound facts and does fit. That is
   lib/core/trace.ml's [settle_facts] technique, applied one step earlier: there the line
   for a settled bound cites the hole's facts, here the line for a pruning that READ a hole
   cites them.

   Which holes: rule 2 (the result's bounds) reads dom(idx), so a result pruning carries
   the INDEX's holes; rule 1 reads dom(c), so an index pruning carries the RESULT's. Both
   are collected over the whole current window rather than over the holes the pruning
   provably leaned on -- an over-stated reason is a weaker line, never an unsound one, the
   same trade [bound_facts] makes. [None] from [Store.remover] is a hole behind no trail
   entry, which `lib/` cannot produce: since D-0072 a set domain's holes are punched by
   propagators at the root, so each has a remover (see [Store.remover]'s header). Citing
   nothing there is what trace.ml does and leaves the line exactly as strong as it was. *)
(* THE DEDUPLICATION, in first-occurrence order, in linear time (D-0155,
   M11-complexity-T8). Until D-0155 this was [List.mem f acc] then [acc @ [f]] per fact:
   quadratic in the facts collected, each step a POLYMORPHIC compare of records holding
   `X_INTRODUCED_` names, and 99 % of `2011_black-hole_10`'s run (measured in D-0151
   section 2). The list it returns is the one the old fold returned, element for element:
   the seed is kept whole and in order (duplicates inside it included, exactly as the fold
   never examined them), and every later fact is appended iff no equal fact precedes it.
   Equality is structural on the two constructors, which is what [List.mem]'s [=] was on
   this type; [Fact_tbl] only makes it monomorphic and hashed. The ORDER is load-bearing:
   it is the order of a trace line's tail, which the proof diff compares byte for byte. *)
module Fact_tbl = Hashtbl.Make (struct
  type t = Reason.fact

  let equal (a : t) (b : t) =
    match (a, b) with
    | At_least x, At_least y ->
        x.value = y.value && x.decl = y.decl && String.equal x.name y.name
    | At_most x, At_most y ->
        x.value = y.value && x.decl = y.decl && String.equal x.name y.name
    | Differs x, Differs y -> x.value = y.value && String.equal x.name y.name
    | (At_least _ | At_most _ | Differs _), _ -> false

  let hash (f : t) =
    match f with
    | At_least { name; value; decl } -> Hashtbl.hash (0, name, value, decl)
    | At_most { name; value; decl } -> Hashtbl.hash (1, name, value, decl)
    | Differs { name; value } -> Hashtbl.hash (2, name, value, 0)
end)

type fact_acc = { seen : unit Fact_tbl.t; mutable rev : Reason.fact list }

let fact_acc seed =
  let seen = Fact_tbl.create 16 in
  List.iter (fun f -> Fact_tbl.replace seen f ()) seed;
  { seen; rev = List.rev seed }

let add_to acc fs =
  List.iter
    (fun f ->
      if not (Fact_tbl.mem acc.seen f) then (
        Fact_tbl.add acc.seen f ();
        acc.rev <- f :: acc.rev))
    fs

let acc_facts acc = List.rev acc.rev

(* [seed] followed by the facts of [fs] that are neither in [seed] nor earlier in [fs]. *)
let add_facts seed fs =
  match fs with
  | [] -> seed
  | _ ->
      let acc = fact_acc seed in
      add_to acc fs;
      acc_facts acc

(* The facts of the entry that removed [v]. NOT the hole itself `var <> v` under
   BAGUETTE_HOLE_FACTS (D-0325), unlike table, regular, inverse, member and circuit: this
   module's derivations are `pol`s that add the hole's OWN line ([hole_line], the
   remover's explanation, and [index_hole_clause]), whose result holds the remover's facts,
   so a tail stating `var <> v` instead is not RUP against them (veripb refused
   java-routing trip_6_2 under `values`). Citing the value literal here needs those
   summands to cite its definition instead, which is not built. *)
let remover_facts h ~var v =
  match remover_at h ~var v with None -> [] | Some e -> Reason.facts e.Store.reason

let holes_of d =
  List.filter (fun v -> not (Domain.mem d v)) (range (Domain.lo d + 1) (Domain.hi d - 1))

(* [d] is [var]'s domain in the frame [h] belongs to. *)
let hole_facts h ~var d =
  let acc = fact_acc [] in
  (* --time-limit inside the run (D-0278): one hole's remover and its facts, polled
     before each. A lazy reason forces this, inside a propagator's run (2017 crosswords
     19.05: a conflict reason over a domain of 29 000 values, 18 s past a 130 s limit with
     the proof) or when the reason is first read; either way before any line of it is
     written, so a stop here leaves nothing half done. *)
  List.iter
    (fun v ->
      Baguette_proof.Deadline.poll 16;
      add_to acc (remover_facts h ~var v))
    (holes_of d);
  acc_facts acc

(* The facts behind the INDEX's interior holes: what a RESULT pruning read beyond bounds. *)
let index_hole_facts t fr = hole_facts fr.h ~var:t.ibase fr.di

(* The facts behind the RESULT's interior holes: what an INDEX pruning read beyond bounds.
   Over the result's BASE domain, so no view value has to be translated back -- the facts
   are the same either way and this needs no [View] inverse. *)
let result_hole_facts t fr =
  match View.base_var t.res with None -> [] | Some rv -> hole_facts fr.h ~var:rv fr.dr

(* What a value removal concludes (the [Reason.fact] carried on its [justified] value,
   D-0043), on the INDEX's base variable: a removal at a
   bound settles and concludes the bound it settled to, an interior one concludes a
   two-literal clause, which is not a [Reason.fact] and is [None]. The same partition
   lib/core/prop/ne.ml's [removal_conclusion] makes, over the same [Domain] shape. *)
let removal_conclusion t d bw =
  if bw = Domain.lo d then (
    let v = ref (bw + 1) in
    while !v <= Domain.hi d && Domain.is_hole d !v do
      incr v
    done;
    Some (Reason.at_least ~name:t.iname ~decl:t.idlo !v))
  else if bw = Domain.hi d then (
    let v = ref (bw - 1) in
    while !v >= Domain.lo d && Domain.is_hole d !v do
      decr v
    done;
    Some (Reason.at_most ~name:t.iname ~decl:t.idhi !v))
  else None

(* ------------------------------------------------------------------- propagation *)

exception Found of Store.conflict

let live_positions t store = List.filter (fun p -> View.mem store t.pos p) t.decl_pos

(* The result's base variable is the index's (one variable on both sides). *)
let shares_index t =
  match View.base_var t.res with Some rv -> Var.equal rv t.ibase | None -> false

(* ------------------------------------------- the result pushes' log (D-0359) *)

(* BAGUETTE_ELEMENT_ROW=on|off (D-0359). [on] hands BAGUETTE_PB_ONLY's analysis
   ([q_pb_only]) the row a result push rests on ([pb_row] at the foot of this module) and
   keeps the log it reads; [off], the DEFAULT, hands none and keeps no log, so the
   propagator does exactly what it did before. No other analysis is ever handed the row. *)
let row_on =
  ref
    (match Sys.getenv_opt "BAGUETTE_ELEMENT_ROW" with
    | None | Some "off" -> false
    | Some "on" -> true
    | Some v ->
        Printf.eprintf
          "baguette: BAGUETTE_ELEMENT_ROW=%S is not a setting. Use on or off.\n%!" v;
        exit 2)

(* The index's window of positions now, for a result push about to be made. Read before
   the push, which moves the result only (the caller logs nothing when the result IS the
   index). *)
let window t store = (View.lo store t.pos, View.hi store t.pos)

(* THE SHARED STACK (D-0372; layout and invariant in the header's last section). [current]
   is the stack of the store the last instance to look one up pushed in; an instance keeps
   its own in [e_home], so instances of two stores used in turn (a unit test) each keep
   theirs. *)
let stride = 7
let current : slog option ref = ref None

let home t store =
  match t.elog.e_home with
  | Some s when s.s_store == store -> s
  | _ ->
      let s =
        match !current with
        | Some s when s.s_store == store -> s
        | _ ->
            let s =
              {
                s_store = store;
                s_reader = Store.register_low_water store;
                s_rec = Array.make (64 * stride) 0;
                s_n = 0;
              }
            in
            current := Some s;
            s
      in
      t.elog.e_home <- Some s;
      s

(* Pop every record at or above the low-water mark: those entries may have left the trail
   since the previous [sync], every entry below the mark has not. *)
let sync s =
  let lw = Store.take_low_water s.s_store s.s_reader in
  while s.s_n > 0 && s.s_rec.((s.s_n - 1) * stride) >= lw do
    s.s_n <- s.s_n - 1
  done

let log_push t store ~lower ~bound ~far (l, u) =
  if !row_on && not (shares_index t) then (
    let pos = Store.trail_length store - 1 in
    let s = home t store in
    sync s;
    (* the entry is the trail's newest and every record kept is below the mark *)
    assert (s.s_n = 0 || s.s_rec.((s.s_n - 1) * stride) < pos);
    if (s.s_n + 1) * stride > Array.length s.s_rec then (
      let grown = Array.make (2 * Array.length s.s_rec) 0 in
      Array.blit s.s_rec 0 grown 0 (s.s_n * stride);
      s.s_rec <- grown);
    let b = s.s_n * stride and r = s.s_rec in
    r.(b) <- pos;
    r.(b + 1) <- t.elog.e_id;
    r.(b + 2) <- (if lower then 1 else 0);
    r.(b + 3) <- bound;
    r.(b + 4) <- far;
    r.(b + 5) <- l;
    r.(b + 6) <- u;
    s.s_n <- s.s_n + 1)

(* The push instance [t] logged for trail entry [at], if that entry is on the trail and
   was one ([None] otherwise, and for an instance that never logged in [store]): a binary
   search over the live records, after [sync]. *)
let logged_push t store at =
  match t.elog.e_home with
  | Some s when s.s_store == store ->
      sync s;
      let r = s.s_rec in
      let rec find lo hi =
        if lo >= hi then None
        else
          let mid = (lo + hi) / 2 in
          let p = r.(mid * stride) in
          if p < at then find (mid + 1) hi
          else if p > at then find lo mid
          else
            let b = mid * stride in
            if r.(b + 1) <> t.elog.e_id then None
            else
              Some
                {
                  e_lower = r.(b + 2) = 1;
                  e_bound = r.(b + 3);
                  e_far = r.(b + 4);
                  e_l = r.(b + 5);
                  e_u = r.(b + 6);
                }
      in
      find 0 s.s_n
  | _ -> None

(* The number of records the store's stack holds after [sync], for the unit test that pins
   the invariant (0 when no instance logged in [store]). *)
let live_pushes store =
  match !current with
  | Some s when s.s_store == store ->
      sync s;
      s.s_n
  | _ -> 0

let log_fail t store ~lower ~bound ~far (l, u) =
  if !row_on && not (shares_index t) then
    t.elog.failed <-
      Some
        ( Store.trail_length store,
          { e_lower = lower; e_bound = bound; e_far = far; e_l = l; e_u = u } )

(* WHAT AN EMPTY-INDEX CONFLICT READ, per dead position, arm by arm (D-0101, M7-T25).

   This is [pos_gone]'s case split replayed to say which FACTS each arm's line rests on,
   rather than which line it is. It must agree with [pos_gone] arm for arm, because the
   conflict line `rup ~facts >= 1` is RUP only if every literal the derivation leaves
   behind is falsified by assuming the facts -- and what each arm leaves behind is:

     - outside the array, or a value outside the result's DECLARED range: nothing (the
       row is already the unit [~idx_eq_p]);
     - as[p] above hi(c): [c_ge_(hi+1)], so the fact [c <= hi];
     - as[p] below lo(c): [~c_ge_lo], so the fact [c >= lo];
     - as[p] a HOLE in c: [excl_hole] embeds the remover's own derivation, which leaves
       the remover's residue -- the negation of the REMOVER'S facts (a hole is cited
       through its remover, never as a bound fact: D-0075, D-0084); a declared hole
       leaves nothing;
     - p below lo(idx) / above hi(idx): [~idx_ge_lo] / [idx_ge_(hi+1)], so the index
       bound;
     - p an interior INDEX hole: [index_hole_clause] carries the puncher's facts negated
       when the puncher acted under a decision, and nothing for a level-0 hole.

   Each arm reads exactly what [pos_gone] reads (the same frame: [res_lo]/[res_hi],
   [hole_line]'s remover, [index_hole_puncher]), taken at the conflict and used at once.
   A fact at its declared value materialises to no literal, matching an arm that leaves
   none. Root-established residue that [residue_cancel] cancels is still listed: a root
   fact is harmless on a tail (Analysis drops root nodes from every cut), and listing it
   keeps this function free of a second copy of the cancellation rule. *)
(* This module's one test hook (M22-review-T9, D-0296), in a [For_tests] submodule as the
   D-0293 convention names them; nothing in lib/ or bin/ sets it.

   [break_hole_facts] is a BREAK, for test/unit/test_learn.ml alone: drop the result
   hole's remover's facts from the conflict's reason, which is the D-0075 mistake made
   again on this line. The conflict line then claims more than the derivation ahead of it
   supports, and 3.0.2 refuses it (test/models/element_learn_hole_sat.fzn). Never set
   outside that lane. A global rather than a [Search.test_hooks] field because a
   propagator does not see the search's config; the read is one load per hole arm of a
   conflict's reason. *)
module For_tests = struct
  let break_hole_facts = ref false
end

let conflict_facts t fr =
  let n = Array.length t.values in
  let rlo = res_lo t fr and rhi = res_hi t fr in
  let dlo = Domain.lo fr.di and dhi = Domain.hi fr.di in
  let puncher_facts bp =
    match index_hole_puncher t fr bp with
    | Some e when not (at_root_at fr.h e.Store.pos) ->
        Reason.facts e.Store.reason (* not `idx <> bp`: see [remover_facts] (D-0325) *)
    | Some _ | None -> []
  in
  let of_pos p =
    if p < 0 || p >= n then []
    else
      let w = t.values.(p) in
      let rn () = Option.get t.rname in
      if w > rhi then
        if w > t.rdhi then [] else [ Reason.at_most ~name:(rn ()) ~decl:t.rdhi rhi ]
      else if w < rlo then
        if w < t.rdlo then [] else [ Reason.at_least ~name:(rn ()) ~decl:t.rdlo rlo ]
      else if not (res_mem t fr w) then
        match View.base_var t.res with
        | None -> []
        | Some rv ->
            if !For_tests.break_hole_facts then [] else remover_facts fr.h ~var:rv w
      else
        let bp = base_of t p in
        if bp < dlo then [ Reason.at_least ~name:t.iname ~decl:t.idlo dlo ]
        else if bp > dhi then [ Reason.at_most ~name:t.iname ~decl:t.idhi dhi ]
        else puncher_facts bp
  in
  let acc = fact_acc [] in
  List.iter (fun p -> add_to acc (of_pos p)) t.decl_pos;
  acc_facts acc

(* Every declared position is impossible, so the at-least-one line has nothing left and
   the sum IS [0 >= 1] -- once the bound literals the exclusions carried are cancelled.

   AT THE ROOT: [Reason.none], deliberately. With no decision there is no branch to
   learn from, and every residue the root established is cancelled by [residue_cancel],
   so the derivation itself closes to [0 >= 1], and search.ml's root arm writes it on
   the page before the empty clause. The
   facts genuinely ARE none there in the sense that matters -- each one a root
   consequence of the model -- and keeping the arm factless keeps every root refutation
   byte-identical.

   UNDER A DECISION (D-0101, M7-T25): the facts [conflict_facts] collects, and the
   conflict is made under [Store.deriving_ahead]. Until M7-T25 this arm was factless too
   (D-0091's finding), which is sound -- search.ml wrote the factless conflict's
   derivation on the page (the arm D-0040 introduced) and the full decision nogood closed
   the branch -- but it handed [Learn.at_conflict] an
   empty cut, so no element conflict ever produced a 1UIP clause. With facts,
   [Trace.conflict_line] writes `rup ~facts >= 1`, and that line is the counting
   argument, NOT reverse unit propagation over the rows (each r_ge/r_le row leaves a
   two-literal [idx <> p] that unit propagation cannot sum). So the derivation goes on
   the page FIRST ([Store.conflict]'s [c_ahead], the mechanism D-0096 introduced, with
   cumulative.ml as the template): under a
   decision it derives "not all of these bounds hold", every literal of which is the
   negation of a fact listed here, and the `rup` is then unit propagation against that
   one line. *)
let no_position_conflict t store =
  (* A conflict is consumed where it is raised, so its reason is not deferred (D-0124,
     which made pruning reasons later, keeps conflicts eager); the frame is only the
     shared way of reading. *)
  let fr = frame t store in
  let dead = dead_positions t fr ~alive:[||] in
  let cancel = residue_cancel t fr ~dead in
  let why =
    Explanation.deferred (fun () ->
        Explanation.combine
          (cite (need "at-least-one" (Encoding.at_least_one_id t.enc t.iname))
           :: List.map (fun (e, _) -> Explanation.term 1 e) dead
          @ cancel)
          1)
  in
  if Store.level store = 0 then
    Store.conflict store (Reason.because ~concludes:None Reason.none why)
  else
    let facts = conflict_facts t fr in
    Store.deriving_ahead store (fun () ->
        Store.conflict store (Reason.because ~concludes:None facts why))

(* The three ways a pruning of the RESULT can run into a bound the result already has.
   Each derivation below concludes a single order literal, so the contradiction is that
   literal against the line that states its negation, walked to a common rung. Written
   out rather than routed through one helper because the three ladders run in different
   directions and collapsing them would hide which. *)

(* Pushing lo(c) to [a] against hi(c) = [h < a]: [c_ge_a] against [~c_ge_(h+1)], joined
   by the rungs between them. Above the declared range there is no [c_ge_a] at all and
   the derivation is already [0 >= 1]. *)
let lo_push_conflict t store ~expl ~a ~h =
  let cite_defining =
    Option.is_some t.rname && a <= t.rdhi
    && established_at_root (Store.history store)
         (Option.get (View.base_var t.res))
         ~lower:false
  in
  Explanation.deferred (fun () ->
      if not cite_defining then expl
      else
        let rn = Option.get t.rname in
        Explanation.combine
          (Explanation.term 1 expl
          :: Explanation.defining 1 (Lit.le rn h)
          :: Explanation.cite_rows (res_rung t) (h + 1) (a - 1))
          1)

let hi_push_conflict t store ~expl ~b ~l =
  let cite_defining =
    Option.is_some t.rname && b >= t.rdlo
    && established_at_root (Store.history store)
         (Option.get (View.base_var t.res))
         ~lower:true
  in
  Explanation.deferred (fun () ->
      if not cite_defining then expl
      else
        let rn = Option.get t.rname in
        Explanation.combine
          (Explanation.term 1 expl
          :: Explanation.defining 1 (Lit.ge rn l)
          :: Explanation.cite_rows (res_rung t) (b + 1) (l - 1))
          1)

(* Removing the last value: [~c_ge_v \/ c_ge_(v+1)] against the two lines that pin
   [c = v]. Either half is absent at a declared bound, where the residue it would cancel
   is the constant false and the derivation is that much closer to [0 >= 1] already; a
   half whose bound was established under a DECISION rather than the root is treated the
   same way -- omitted, not cited (D-0064's level rule: only a bound established at the
   root has a true unit line), which is why the two halves are
   checked independently rather than gating the whole function on one level. *)
let hole_conflict t store ~expl ~v =
  let lo_ok, hi_ok =
    match t.rname with
    | None -> (false, false)
    | Some _ ->
        let rv = Option.get (View.base_var t.res) in
        let h = Store.history store in
        ( v > t.rdlo && established_at_root h rv ~lower:true,
          v < t.rdhi && established_at_root h rv ~lower:false )
  in
  Explanation.deferred (fun () ->
      match t.rname with
      | None -> expl
      | Some rn -> (
          let halves =
            (if lo_ok then [ Explanation.defining 1 (Lit.ge rn v) ] else [])
            @ if hi_ok then [ Explanation.defining 1 (Lit.le rn v) ] else []
          in
          match halves with
          | [] -> expl
          | _ -> Explanation.combine (Explanation.term 1 expl :: halves) 1))

let conflict_of store why =
  Store.conflict store (Reason.because ~concludes:None Reason.none why)

(* ONE CURRENCY FOR A HOLE (D-0084, M7-T21). An INTERIOR index removal states
   `idx <> p` the way every other hole
   in the store is stated -- over the ORDER encoding, `~idx_ge_p \/ idx_ge_(p+1)` -- and
   not in this module's working currency [~idx_eq_p]. The forward channelling line
   [idx_eq_p \/ ~idx_ge_p \/ idx_ge_(p+1)] converts one into the other exactly.

   The trail entry's explanation is a CONTRACT with whoever embeds it, and the one
   embedder is [excl_hole]: when this index is ANOTHER element's RESULT, that instance
   excludes a position by citing this hole's remover's explanation and pairing it off
   against its own two order-literal rows. Handed `~idx_eq_p` instead, nothing cancelled
   and a root conflict did not close (test/models/element_crossed_root_unsat.fzn: two
   elements, each one's index the other's result). [pos_gone]'s own derivations are
   untouched: they build [~idx_eq_p] directly and never read this entry's explanation.
   A removal AT a bound is a bound move, which no one embeds, and keeps its form. *)
let in_order_currency t bw expl =
  match Encoding.direct_fwd_id t.enc t.iname bw with
  | None -> expl
  | Some fwd -> Explanation.combine [ Explanation.term 1 expl; cite fwd ] 1

(* Rule 1: dom(idx) := { p : as[p] in dom(c) }. Returns whether a removal landed.

   EVERY DEDUCTION IN ONE PASS (I-P6: a pass applies every deduction its reading
   justifies). This module takes no pass snapshot: every removal reads the store LIVE --
   [View.mem] for the position, [d] for the conclusion's shape, and its own [frame] for
   the reason ([bound_facts]/[result_hole_facts], built when asked, D-0214) -- so
   continuing after a landed removal reads exactly what a restarted pass would have read.
   Until M6-T19 the pass restarted at the first removal that landed, so an index with k
   dead positions cost k + 1 walks of [decl_pos]. *)
let filter_index t store =
  let n = Array.length t.values in
  let moved = ref false in
  (* The result's hole facts, read ONCE per pass rather than once per removal (D-0155,
     M11-complexity-T8). A removal here moves the INDEX and nothing else, so while the
     result's base variable is a different variable its holes and their removers are the
     same at every removal of the pass, and the list is the one each removal used to
     rebuild. Forced at the first removal, before which this pass has written nothing.
     When the result IS the index (one variable on both sides), every removal re-reads. *)
  let shares_index =
    match View.base_var t.res with Some rv -> Var.equal rv t.ibase | None -> false
  in
  (* The pass's FIRST removal's frame, and the result's hole facts read from it when a
     reason first asks (D-0214) -- the list the eager code built at that removal. *)
  let first = ref None in
  let res_holes fr =
    if shares_index then lazy (result_hole_facts t fr)
    else
      match !first with
      | Some l -> l
      | None ->
          let l = lazy (result_hole_facts t fr) in
          first := Some l;
          l
  in
  List.iter
    (fun p ->
      if View.mem store t.pos p then
        let dead = p < 0 || p >= n || not (View.mem store t.res t.values.(p)) in
        if dead then (
          (* The emptying removal is reported as the counting conflict rather than made,
             because the [Failed] arm would hand back this ONE position's derivation and
             that is not contradicting. *)
          if View.size store t.pos <= 1 then raise (Found (no_position_conflict t store));
          let fr = frame t store in
          let bw = base_of t p in
          (* The residue is cancelled where the ROOT established it and kept where a
             decision did: kept, the derived row is the globally valid "pruning
             disjoined with the bounds it read"; cancelled, a root derivation is exact,
             which is what [excl_hole] needs when it embeds this entry's explanation in
             another instance's root conflict (M7-T21, D-0084; see [alo_of]).

             The conclusion is decided now (the store checks it at the push, D-0214);
             the position's line, the cancellation and the facts are read from [fr] when
             first asked. [gone] is kept by the closure so that a re-forcing cites the same
             thunk, as the eager pair did. *)
          let concludes = removal_conclusion t fr.di bw in
          let gone =
            lazy
              (Store.check_history fr.h;
               let expl, r = pos_gone t fr p in
               (expl, residue_cancel t fr ~dead:[ (expl, r) ]))
          in
          let holes = res_holes fr in
          let j =
            Reason.because_later ~concludes ~empty:false
              (fun () ->
                Store.check_history fr.h;
                add_facts (bound_facts t fr) (Lazy.force holes))
              (Explanation.deferred (fun () ->
                   let expl, cancel = Lazy.force gone in
                   let exact =
                     if cancel = [] then expl
                     else Explanation.combine (Explanation.term 1 expl :: cancel) 1
                   in
                   if concludes = None then in_order_currency t bw exact else exact))
          in
          match View.remove store t.pos p j with
          | Store.Conflict c -> raise (Found c)
          | Store.Changed ->
              Propagator.count_deduction ();
              moved := true
          | Store.Unchanged -> ()))
    t.decl_pos;
  !moved

(* Rule 2: dom(c) := { as[p] : p in dom(idx) }. Returns whether a push landed. The two
   bound pushes and the hole removals are independent -- a bound push reads the other
   bound live, and the holes are interior to the domain read after both -- so they are
   applied in one pass (I-P6, one snapshot, every deduction) for [filter_index]'s
   reason. *)
let filter_result t store =
  let moved = ref false in
  let live = live_positions t store in
  if live = [] then raise (Found (no_position_conflict t store));
  let vals = List.map (fun p -> t.values.(p)) live in
  (* Built at the first pruning that needs it, once for the pass ([dead_positions]). *)
  let alive_cache = ref [||] in
  let alive () =
    if Array.length !alive_cache = 0 then alive_cache := Array.of_list live;
    !alive_cache
  in
  let a = List.fold_left Int.min (List.hd vals) vals in
  let b = List.fold_left Int.max (List.hd vals) vals in
  (* The index's hole facts, built at the first pruning that needs it, not on every pass
     (D-0155, M11-complexity-T8). Most passes prune nothing, and this list (one remover's
     reason per index hole, a [Later] materialised for each) was then built for nobody.
     Nothing in this pass writes the store before the first [justified] call, so the list
     is the one the eager [let] built.

     Since D-0214, not even then: the first pruning's FRAME is what the pass keeps, and
     the list is read from it when a reason is first asked for, then shared by every
     pruning of the pass, as the eager list was. [empty] is [false]: [bound_facts] states
     the index's two bounds whatever they are. Each pruning checks its OWN history, the
     one its entry sits on, which is above the first one's. *)
  let facts = ref None in
  let reason_of fr =
    let shared =
      match !facts with
      | Some l -> l
      | None ->
          let l = lazy (add_facts (bound_facts t fr) (index_hole_facts t fr)) in
          facts := Some l;
          l
    in
    Reason.Later
      {
        compute =
          (fun () ->
            Store.check_history fr.h;
            Lazy.force shared);
        empty = false;
      }
  in
  let justified fr ~concludes expl =
    let reason = reason_of fr in
    { Reason.reason; justification = Explanation.deferred (fun () -> expl); concludes }
  in
  (if a > View.lo store t.res then
     let h = View.hi store t.res in
     let fr = frame t store in
     let expl = push_lo_expl t fr ~alive:(alive ()) ~a in
     let concludes =
       Option.map (fun rn -> Reason.at_least ~name:rn ~decl:t.rdlo a) t.rname
     in
     let win = window t store in
     match View.set_lo store t.res a (justified fr ~concludes expl) with
     | Store.Conflict _ ->
         log_fail t store ~lower:true ~bound:a ~far:h win;
         raise (Found (conflict_of store (lo_push_conflict t store ~expl ~a ~h)))
     | Store.Changed ->
         log_push t store ~lower:true ~bound:a ~far:h win;
         Propagator.count_deduction ();
         moved := true
     | Store.Unchanged -> ());
  (if b < View.hi store t.res then
     let l = View.lo store t.res in
     let fr = frame t store in
     let expl = push_hi_expl t fr ~alive:(alive ()) ~b in
     let concludes =
       Option.map (fun rn -> Reason.at_most ~name:rn ~decl:t.rdhi b) t.rname
     in
     let win = window t store in
     match View.set_hi store t.res b (justified fr ~concludes expl) with
     | Store.Conflict _ ->
         log_fail t store ~lower:false ~bound:b ~far:l win;
         raise (Found (conflict_of store (hi_push_conflict t store ~expl ~b ~l)))
     | Store.Changed ->
         log_push t store ~lower:false ~bound:b ~far:l win;
         Propagator.count_deduction ();
         moved := true
     | Store.Unchanged -> ());
  (* Interior values no live position carries -- the half of DOMAIN consistency that
     [Bounds] would not do, and the reason D-0059 (which made the consistency tag
     checked) names [element] as a place the tag starts separating. Only reachable for a
     result with a variable behind it; a constant result is already decided by the two
     pushes above. *)
  (match t.rname with
  | None -> ()
  | Some _ -> (
      let d = View.domain store t.res in
      let carried = int_set vals in
      let lo = Domain.lo d and hi = Domain.hi d in
      let unsupported v = Domain.mem d v && not (Int_tbl.mem carried v) in
      (* --time-limit inside the run (D-0278): the interior walk below is the result's
         whole window, which can be 2^24 wide; polled before it pushes anything. *)
      Baguette_proof.Deadline.poll (Int.max 0 (hi - lo));
      if shares_index t then
        (* The result IS the index (one variable on both sides): a removal moves the index
           too, so each value's frame must be its own, and the values go one at a time. *)
        for v = lo + 1 to hi - 1 do
          if unsupported v then
            let fr = frame t store in
            let expl = hole_expl t fr ~alive:(alive ()) ~v in
            match View.remove store t.res v (justified fr ~concludes:None expl) with
            | Store.Conflict _ ->
                raise (Found (conflict_of store (hole_conflict t store ~expl ~v)))
            | Store.Changed ->
                Propagator.count_deduction ();
                moved := true
            | Store.Unchanged -> ()
        done
      else
        (* ONE store change for every unsupported interior value (D-0268): the values
           ascending, one reason (the pass's shared facts, which every per-value removal
           carried already), and a derivation per value, built when asked from the frame
           taken now plus the [pending] record (see [frame]). *)
        let buf = ref (Array.make 16 0) and n = ref 0 in
        for v = lo + 1 to hi - 1 do
          if unsupported v then (
            if !n = Array.length !buf then (
              let bigger = Array.make (2 * !n) 0 in
              Array.blit !buf 0 bigger 0 !n;
              buf := bigger);
            !buf.(!n) <- v;
            incr n)
        done;
        if !n > 0 then
          let vs = if !n = Array.length !buf then !buf else Array.sub !buf 0 !n in
          let fr = frame t store in
          (* [unsupported], kept small (D-0275): the domain is the frame's, read through the
             view as [d] was, and the carried values a sorted array. *)
          let carried_a = Array.of_list (List.sort_uniq Int.compare vals) in
          let p_in w =
            w > lo && w < hi && View.mem_in fr.dr t.res w && not (mem_sorted carried_a w)
          in
          let alive = alive () in
          let memo = ref None in
          let rec expl_of v =
            let tbl =
              match !memo with
              | Some tb -> tb
              | None ->
                  let tb = Int_tbl.create 16 in
                  memo := Some tb;
                  tb
            in
            match Int_tbl.find_opt tbl v with
            | Some e -> e
            | None ->
                (* The value's own derivation thunk, [inner], is made when [e] is first
                   forced and kept from then on (D-0275): a value whose derivation is only
                   CITED -- a settle walking over the hole, [Store.reasons_under] -- costs
                   [e] and its closure, not [inner], its frame and its lazy as well. [e]
                   answers [inner] at every forcing, so the tree is memoised on [inner] and
                   a forcing again after a release finds it, as when [inner] was made here. *)
                let inner = ref None in
                let e =
                  Explanation.deferred (fun () ->
                      match !inner with
                      | Some i -> i
                      | None ->
                          let fv =
                            { fr with pend = Some { p_upto = v; p_in; p_expl = expl_of } }
                          in
                          let i = hole_expl t fv ~alive ~v in
                          inner := Some i;
                          i)
                in
                Int_tbl.replace tbl v e;
                e
          in
          match View.remove_interior store t.res vs (reason_of fr) ~justify:expl_of with
          | Store.Conflict _ -> assert false (* an interior removal leaves both bounds *)
          | Store.Changed ->
              for _ = 1 to !n do
                Propagator.count_deduction ()
              done;
              moved := true
          | Store.Unchanged -> ()));
  !moved

let pass t store =
  Propagator.count_pass ();
  let a = filter_index t store in
  let b = filter_result t store in
  a || b

let rec to_fixpoint t store = if pass t store then to_fixpoint t store

let propagate t store =
  t.elog.failed <- None;
  try
    to_fixpoint t store;
    Propagator.Fixpoint
  with Found c -> Propagator.Conflict c

(* ------------------------------------------------- the row for PB conflict analysis *)

(* D-0359: THE ROW A RESULT PUSH RESTS ON, for BAGUETTE_PB_ONLY's analysis, under
   BAGUETTE_ELEMENT_ROW=on (off by default: no row, the entry's clause as before).

   A push [c >= a] says: the index lies in its window of positions [l, u] (its bounds at
   the push), and every live position there carries a value >= a. The clause of its facts
   says only that. The row says how c's lower bound grows as the index moves right. With
   [m(p) = min { as[q] : q in [p, u] }], the SUFFIX MINIMUM over the window (a position
   outside the array, or whose value is above c's declared range, counts as +infinity:
   its row is a unit over the index), the relation

     idx in [l, u]  ->  c >= m(idx)

   holds for every assignment, and as a row over order literals it is, for the thresholds
   k = s0 .. T (s0 the pivot's threshold, at most a; T = min(rdhi, m(u))),

     sum_k c_ge_k  +  sum_j n_j ~idx_ge_(p_j)  +  (T - s0 + 1) idx_ge_(u+1)  >=  T - s0 + 1

   where p_1 = l < p_2 < ... are the positions where m rises (t_j = m(p_j), t_1 = m(l) = a)
   and n_j counts the thresholds whose guard is p_j: [s0, a] for j = 1, (t_(j-1), t_j]
   capped at T after. It is the sum over k of the clauses K_k = [c_ge_k \/ ~idx_ge_(p(k))
   \/ idx_ge_(u+1)], p(k) the first position whose suffix minimum reaches k; K_a is the
   push's own clause over the index's bounds, the others are what the window says beyond
   it. Under the bounds just before the entry it forces c >= a once the analysis reads c's
   run as one term (its ladder lift, lib/core/ladder.ml, as for a [Linear] row: the row
   holds every rung of c from s0). A push [c <= b] is the mirror image, with the suffix
   MAXIMUM M and the literals ~c_ge_(v+1) for v = T' .. s0' (T' = max(rdlo, M(u))).

   THE DERIVATION, from .opb rows only (the positions' r_ge, r_le, r_out and c's ladder
   rungs), so I-S4's discharge in pb_analysis.ml holds: the clause at the top threshold of
   the LAST group, C_G = [c_ge_(t_G) \/ ~idx_ge_(p_G) \/ idx_ge_(u+1)], is the sum of the
   rows of positions p_G .. u (their index literals telescope to the two guards, the
   order encoding's [ne_clause] at each position), each row's c literal walked down to
   t_G by its rungs, divided by the number of c literals; C_j is the same over positions
   p_j .. p_(j+1) - 1 plus C_(j+1), whose literal is walked down too. Then the row is
   sum_j n_j C_j plus, per group, the rungs that spread n_j copies of its top literal over
   its n_j thresholds (multipliers n_j - 1, ..., 1). Deferred: built only for a row that
   is learned, and only with a proof.

   WHEN THERE IS NO ROW (the question declined, the entry's clause read instead): a push
   whose window holds a DEAD position with a value below a (resp. above b), since the row
   would then derive less than the push (a hole of the index is not an order literal, so
   it cannot guard the row); an entry this instance did not log or whose bound is not the
   logged one; a pivot past the logged bound (a settle over a hole of c); a conflict other
   than a push meeting the result's other bound; the result as the index; a constant
   result. NOTHING READ HERE COMES FROM A LIVE DOMAIN (I-X6): the window is the push's own
   record, the values are constants, and the store is asked for the trail's length, the
   entry and the low-water mark of the shared log ([sync], D-0372), to refuse a question
   about a pruning this instance did not record. *)
let rows_asked = ref 0
let rows_handed = ref 0
let rows_declined = ref 0
let rows_unlogged = ref 0

let () =
  match Sys.getenv_opt "BAGUETTE_DIAG" with
  | Some ("1" | "on") ->
      at_exit (fun () ->
          if !rows_asked > 0 then
            Printf.eprintf
              "diag: element-rows asked=%d handed=%d declined=%d not_a_logged_push=%d\n%!"
              !rows_asked !rows_handed !rows_declined !rows_unlogged)
  | _ -> ()

(* A position's value as the row reads it, [None] for an impossible position (outside
   the array, or a value outside c's declared range on the side asked: its row is then
   the unit [idx <> p] over the order encoding). *)
let side_val t ~lower q =
  let n = Array.length t.values in
  if q < 0 || q >= n then None
  else
    let w = t.values.(q) in
    if lower && w > t.rdhi then None
    else if (not lower) && w < t.rdlo then None
    else Some w

(* The .opb row of position [q] on a side: [r_out] outside the array, else [r_ge] (lower)
   or [r_le] (upper), and its terms as the .opb holds them, for the premises. A row the
   derivation cites always exists: every value in a window lies strictly inside c's
   declared range on the side asked (see [groups]). *)
let side_row t ~lower q =
  let n = Array.length t.values in
  let x = Option.get t.rname in
  let guard = Encoding.ne_clause t.enc t.iname (base_of t q) in
  if q < 0 || q >= n then (row_out t q, guard)
  else
    let w = t.values.(q) in
    if lower then (row_ge t q, if w > t.rdhi then guard else guard @ [ Lit.ge x w ])
    else
      (row_le t q, if w < t.rdlo then guard else guard @ [ Lit.negate (Lit.ge x (w + 1)) ])

let rung_row t u : Propagator.pb_row =
  let x = Option.get t.rname in
  {
    Propagator.r_terms = [ (1, Lit.ge x u); (1, Lit.negate (Lit.ge x (u + 1))) ];
    r_degree = 1;
    r_cid = res_rung t u;
    r_base = None;
  }

(* The groups of the window [l, u] for a side: [(p_j, s_j, n_j)] in position order, s_j the
   group's TOP threshold (lower: the largest k of its range; upper: the smallest v), n_j the
   number of its thresholds, the first group's range reaching the pivot's threshold [s0].
   [None] when the window's first suffix extremum does not reach [s0] (a dead position
   carries a value past the push). Lower thresholds run s0 .. T; upper values T' .. s0'. *)
let groups t ~lower ~l ~u ~s0 ~far =
  let len = u - l + 1 in
  let inf = if lower then max_int else min_int in
  let v q = match side_val t ~lower q with Some w -> w | None -> inf in
  let better a b = if lower then Int.min a b else Int.max a b in
  let m = Array.make len inf in
  for i = len - 1 downto 0 do
    m.(i) <- (if i = len - 1 then v (l + i) else better (v (l + i)) m.(i + 1))
  done;
  let t1 = m.(0) in
  (* the thresholds stop at c's declared range, at the window's last suffix extremum, and
     at c's other bound before the push (a threshold past it is a literal the push found
     false already, and the row stays short: c's domain then, not its declared range), but
     never before the pivot's *)
  let last =
    if lower then Int.max s0 (Int.min far (Int.min t.rdhi m.(len - 1)))
    else Int.min s0 (Int.max far (Int.max t.rdlo m.(len - 1)))
  in
  if
    t1 = inf
    || (lower && (t1 < s0 || t1 > last))
    || ((not lower) && (t1 > s0 || t1 < last))
  then None
  else
    (* group 1: [s0, t1] (lower) or [t1, s0] (upper); then each rise of m *)
    let gs = ref [ (l, t1, abs (t1 - s0) + 1) ] in
    let prev = ref t1 in
    let i = ref 1 in
    while !i < len && if lower then !prev < last else !prev > last do
      if (lower && m.(!i) > !prev) || ((not lower) && m.(!i) < !prev) then (
        let top = if lower then Int.min m.(!i) last else Int.max m.(!i) last in
        gs := (l + !i, top, abs (top - !prev)) :: !gs;
        prev := m.(!i));
      incr i
    done;
    Some (List.rev !gs, last)

let pb_row t store (q : Propagator.row_query) : Propagator.pb_row option =
  incr rows_asked;
  (* set when the question is about a push this instance logged, whatever follows *)
  let logged = ref false in
  let record =
    if (not !row_on) || (not q.Propagator.q_pb_only) || t.rname = None || shares_index t
    then None
    else if q.Propagator.q_at < 0 then
      match t.elog.failed with
      | Some (len, e) when len = Store.trail_length store ->
          logged := true;
          Some (e, e.e_bound)
      | _ -> None
    else
      match logged_push t store q.Propagator.q_at with
      | None -> None
      | Some e -> (
          let en = Store.trail_entry store q.Propagator.q_at in
          let rv = View.base_var t.res in
          let ok =
            Some en.Store.var = rv
            &&
            if e.e_lower then
              Domain.lo en.Store.old < e.e_bound && Domain.lo en.Store.now >= e.e_bound
            else Domain.hi en.Store.old > e.e_bound && Domain.hi en.Store.now <= e.e_bound
          in
          let x = Option.get t.rname in
          if ok then logged := true;
          match q.Propagator.q_pivot with
          | _ when not ok -> None
          | Some { Lit.v = Lit.Ge (nm, k); positive } when String.equal nm x ->
              if e.e_lower && positive && Domain.lo en.Store.old < k && k <= e.e_bound
              then Some (e, k)
              else if
                (not e.e_lower) && (not positive)
                && e.e_bound <= k - 1
                && k - 1 < Domain.hi en.Store.old
              then Some (e, k - 1)
              else None
          | _ -> None)
  in
  let decline () =
    if !row_on && q.Propagator.q_pb_only then incr rows_declined;
    None
  in
  (* the index's positions must map to its base values increasingly (compile.ml's
     [View.shift (-1)]); any other map gets no row *)
  let increasing = base_of t 1 > base_of t 0 in
  match record with
  | None when not !logged ->
      if !row_on && q.Propagator.q_pb_only then incr rows_unlogged;
      None
  | None -> decline ()
  | Some _ when not increasing -> decline ()
  | Some (e, s0) -> (
      let lower = e.e_lower and l = e.e_l and u = e.e_u in
      match groups t ~lower ~l ~u ~s0 ~far:e.e_far with
      | None -> decline ()
      | Some (gs, last) ->
          incr rows_handed;
          let x = Option.get t.rname in
          let bl = base_of t l and bu = base_of t u in
          let clit k = if lower then Lit.ge x k else Lit.negate (Lit.ge x (k + 1)) in
          let width = abs (last - s0) + 1 in
          let thresholds = if lower then range s0 last else range last s0 in
          let guard_terms =
            List.filter_map
              (fun (p, _, n) ->
                let bp = base_of t p in
                if p = l && bl <= t.idlo then None
                else Some (n, Lit.negate (Lit.ge t.iname bp)))
              gs
            @ if bu >= t.idhi then [] else [ (width, Lit.ge t.iname (bu + 1)) ]
          in
          let terms = List.map (fun k -> (1, clit k)) thresholds @ guard_terms in
          (* the rungs that walk a c literal from threshold [w] to [s] *)
          (* The rungs that walk c literals at thresholds [ws] onto [s], ONE citation per
             rung: rung u carries the number of literals that must pass it (lower: those
             above u, for u = s .. max - 1; upper: those below u, for u = min + 1 .. s). The
             telescoping is the same as one chain per literal; the derivation is the size of
             the range, not of the window times the range (tdtsp's 714-position element). *)
          let walk ws ~s =
            (* lower: rung u (s <= u < max) carries #{w > u}; upper: rung u (min < u <= s)
               carries #{w < u}. Mirrored onto distances d = |w - s| > 0, rung at distance
               i (1 .. dmax) carries #{d >= i}, counted down from the farthest. *)
            let ds =
              List.filter_map
                (fun w ->
                  let d = if lower then w - s else s - w in
                  if d > 0 then Some d else None)
                ws
            in
            match ds with
            | [] -> []
            | _ ->
                let dmax = List.fold_left Int.max 0 ds in
                let at = Array.make (dmax + 1) 0 in
                List.iter (fun d -> at.(d) <- at.(d) + 1) ds;
                let acc = ref [] and k = ref 0 in
                for i = dmax downto 1 do
                  k := !k + at.(i);
                  let u = if lower then s + i - 1 else s - i + 1 in
                  acc :=
                    Explanation.term !k (Explanation.model_row (res_rung t u)) :: !acc
                done;
                !acc
          in
          let arr = Array.of_list gs in
          let ng = Array.length arr in
          let expl =
            Explanation.deferred (fun () ->
                (* C_j from the last group back *)
                let cl = Array.make ng None in
                for j = ng - 1 downto 0 do
                  let p, s, _ = arr.(j) in
                  let stop =
                    if j = ng - 1 then u else (fun (p', _, _) -> p' - 1) arr.(j + 1)
                  in
                  let pos = range p stop in
                  let rows =
                    List.map
                      (fun q ->
                        Explanation.term 1
                          (Explanation.model_row (fst (side_row t ~lower q))))
                      pos
                  in
                  let ws =
                    List.filter_map (side_val t ~lower) pos
                    @
                    if j = ng - 1 then []
                    else
                      let _, s', _ = arr.(j + 1) in
                      [ s' ]
                  in
                  let next =
                    (if j = ng - 1 then []
                     else [ Explanation.term 1 (Option.get cl.(j + 1)) ])
                    @ walk ws ~s
                  in
                  let cnt =
                    List.length (List.filter (fun q -> side_val t ~lower q <> None) pos)
                    + if j = ng - 1 then 0 else 1
                  in
                  cl.(j) <-
                    Some
                      (if cnt = 0 then
                         Explanation.combine
                           (rows @ [ Explanation.weaken [ (1, clit s) ] ])
                           1
                       else Explanation.combine (rows @ next) cnt)
                done;
                (* the row: n_j C_j, spread over the group's thresholds by its rungs *)
                Explanation.combine
                  (List.concat
                     (List.mapi
                        (fun j (_, s, n) ->
                          Explanation.term n (Option.get cl.(j))
                          :: List.init (n - 1) (fun i ->
                                 let i = i + 1 in
                                 if lower then
                                   Explanation.term i
                                     (Explanation.model_row (res_rung t (s - n + i)))
                                 else
                                   Explanation.term (n - i)
                                     (Explanation.model_row (res_rung t (s + i)))))
                        gs))
                  1)
          in
          let key =
            -1 - (Hashtbl.hash (Var.to_int t.ibase, lower, s0, l, u) land 0xFFFFFF)
          in
          let premises =
            lazy
              (let pos_rows =
                 List.map
                   (fun q ->
                     let id, lits = side_row t ~lower q in
                     {
                       Propagator.r_terms = List.map (fun l -> (1, l)) lits;
                       r_degree = 1;
                       r_cid = id;
                       r_base = None;
                     })
                   (range l u)
               in
               (* every rung the derivation may cite: the walks and the spreads all lie
                  between the pivot's threshold and the window's farthest value *)
               let vals = List.filter_map (side_val t ~lower) (range l u) in
               let rungs =
                 if lower then range s0 (List.fold_left Int.max last vals - 1)
                 else range (List.fold_left Int.min last vals + 1) s0
               in
               pos_rows @ List.map (rung_row t) rungs)
          in
          Some
            {
              Propagator.r_terms = terms;
              r_degree = width;
              r_cid = key;
              r_base = Some { Propagator.b_expl = expl; b_premises = premises };
            })
