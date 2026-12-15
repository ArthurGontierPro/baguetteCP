(* The pseudo-Boolean encoding of a FlatZinc model: which variables exist, which
   encodings they have been given, and the constraints that keep those encodings
   consistent with one another.

   The contract -- PROOF-FORMAT section 3 is normative here, and the two encodings an
   integer gets -- is in encoding.mli (M22-review-T8, D-0293).

   The fork between the two is [ivar.repr]. On the proof side it is read by the
   declarations, the ladder ids ([consistency_id], [consistency_ids]: a bits variable
   has none), [ensure_direct] (which refuses a bits variable), [ensure_atom] and
   [bound_lines], the assignment ([push_assignment]) and the row expansions
   ([linear_terms_int_lin_le], [expand_int_lin_le], [row_magnitudes] and the
   `--no-proof` counters [discard_shape_ok], [count_discarded_row]); [is_bits] and
   [bits_n] expose it to lib/core/justify.ml, lib/core/trace.ml and
   lib/core/pb_analysis.ml. Eligibility (width AND scope) is lib/flatzinc/compile.ml's,
   computed from the model before any declaration.

   Beside those two, the *direct* encoding (`x_eq_v`, meaning `x = v`) is introduced
   lazily, into the .pbp, with [red], only for the variables an all_different or element
   propagator asked for ([request_direct]); exactly-one over it is *derived* from the
   channelling, never assumed.

   This module also owns the mapping from a model constraint to the id the [f] rule
   will give it. The .opb's line order and the proof's ids are the same thing, and
   keeping them in one place is the only way invariant I-X5 stays true (the .opb is
   complete before any .pbp rule cites it, and its constraint ids are fixed by its line
   order).

   ---------------------------------------------------------------------------
   No row whose arithmetic wrapped reaches the .opb (invariant I-X8, M1-T32)
   ---------------------------------------------------------------------------

   The invariant:

     **No row is committed to the .opb whose arithmetic wrapped.** Every integer this
     module or [Opb] derives from a posted linear row is representable in a native int.

   It is enforced by [check_lin_le_computable] / [check_lin_ne_computable] below, on the
   two functions that commit such a row: [add_int_lin_le] and [add_int_lin_ne]. They are
   preconditions, computed in [Arith]'s overflow-checked operations, and they RAISE
   [Unrepresentable]. They never decline: D-0029's asymmetry ("there is no 'decline'
   available for an artefact that must exist") applies with more force here than to a
   propagator, because this module is the thing that writes the artefact. Under
   [Compile]'s cap neither can fire, so the .opb of every model the CLI accepts is
   byte-for-byte what it was.

   Why it matters. A wrapped product makes a propagator prune wrongly AND makes the .opb
   row say something other than the model, computed from the same wrapping [*], so the
   two agree, and veripb, which only ever sees the .opb, accepts the refutation of a
   model nobody wrote. There is no independent oracle: [Model.check_assignment] wraps the
   same way, and on an UNSAT answer there is no assignment to check at all. D-0029 closed
   that gap with a compile-time cap ([Checked.limit], lib/flatzinc/compile.ml). This
   module and lib/proof/opb.ml then still computed unchecked and were safe only because
   [Compile] happened to be their only caller ("Compile is the only door"). Nothing
   stated that, and a second entry point (a future front end, or a test calling
   [add_int_lin_le] directly) could still write a corrupted row, so M1-T32 stated the
   invariant and added the guard.

   Three things this deliberately does NOT do, said here so they are not mistaken for
   oversights:

   1. **It does not call [Baguette_core.Checked], because it cannot.** [Checked] lives
      in lib/core, and the dependency runs core -> proof (ARCHITECTURE section 1,
      "Dependency direction"); lib/core/dune's `(libraries baguette_proof)` is the edge.
      Inverting it is not on the table. [Arith] below is therefore a local copy of the
      five primitives, and the copy is PINNED: test/unit/test_proof.ml asserts
      [Encoding.Arith] and [Baguette_core.Checked] agree operation by operation over an
      edge-case table. The test layer depends on both libraries even though neither
      depends on the other, which is what makes the duplication checkable rather than a
      second source of truth. [Checked]'s *policy* half -- [limit], [row_fits],
      [bound_fits], and the derivation of the factor 16 -- stays where it is and is NOT
      copied: a FlatZinc compile-time cap does not belong in the PB emitter, and a
      second statement of that envelope is exactly the "copies cannot all stay right"
      failure this tree has already paid for twice.

   2. **The guard is on the committing door, not on the pure expansion.**
      [expand_int_lin_le], [expand_int_lin_ne] and [linear_terms_int_lin_le] are
      documented as the inspect-before-committing forms and stay exactly as they were,
      wrapping arithmetic included. That is deliberate: it is what lets
      test/unit/test_prop.ml's [test_opb_row_wraps_identically] go on demonstrating the
      D-0029 defect on the row itself, which is the evidence this guard exists for.
      Inspecting an expansion is not writing a file.

   3. **It does not make a hand-built row safe.** A caller that assembles an
      [Opb.constr] itself and calls [add_constraint] is outside the guard, because by
      then there is no linear arithmetic left for this module to check. [add_constraint]
      is the lower-level door and always was.

   The bound the guard checks is an upper envelope, not the row itself, so it covers
   lib/proof/opb.ml as well -- [Opb.le]'s negation and [Opb.normalise]'s moving of
   coefficients to the right-hand side are both inside it. See [check_lin_le_computable]
   for the derivation. opb.ml is not read by this guard and needs no change. *)

type cid = Writer.cid

(* The truth value of a bound, once the encoding's constants are taken into account.
   [x >= l] is not a variable: it is the constant true. *)
type cond =
  | Holds (* vacuously true, no literal needed *)
  | Fails (* impossible, no literal exists *)
  | Cond of Lit.t

exception Undeclared of string

(* A second declaration of a name already declared, with other bounds, other holes or
   another representation: the variable, and what differs in words. An identical
   redeclaration is a no-op and raises nothing (M22-review-T5). *)
exception Redeclared of string * string
exception Empty_domain of string
exception No_direct_encoding of string
exception Direct_too_large of string * int

(* A declared domain whose order ladder is longer than this module will build.
   Carries the variable's name and its declared bounds -- not the width, because for
   extreme bounds [hi - lo] is itself not representable and the exception exists partly
   to report that case. See [max_order_width], the per-variable width cap M1-T54 added. *)
exception Width_too_large of string * int * int

(* A hole handed to [declare_int] that is not strictly inside the declared hull, so the
   clause that would punch it has no rung to hang on. Loud rather than filtered: a hole
   silently dropped is a value the .opb still admits and the store does not, which is
   the relaxation this whole mechanism exists to prevent: a set domain is encoded by
   punching its holes into the ladder as .opb rows, rather than refused (M7-T11,
   D-0072). *)
exception Hole_out_of_range of string * int

(* A row whose arithmetic cannot be carried out in a native int, so committing it to
   the .opb would write a different constraint from the one the caller posted. See the
   header's invariant I-X8. Loud by design: D-0029's "overflow raises; it never wraps and
   never quietly declines". *)
exception Unrepresentable of string

(* ---------------------------------------------------------------------------
   Overflow-checked arithmetic, local to this library.

   A LOCAL COPY of lib/core/checked.ml's five primitives, and the header says why it
   has to be one: core depends on proof, so [Baguette_core.Checked] is not nameable
   here. It is a copy of the OPERATIONS only -- none of [Checked]'s cap, envelope or
   [row_fits] policy is duplicated -- and test/unit/test_proof.ml pins it to the
   original by asserting the two agree case by case. If that test is deleted, this
   module has quietly become a second source of truth about 63-bit arithmetic.

   Every operation returns exactly what the native operator returns whenever the native
   operator is right, so nothing computed through these changes any emitted byte.
   --------------------------------------------------------------------------- *)
module Arith = struct
  let fail fmt = Printf.ksprintf (fun s -> raise (Unrepresentable s)) fmt

  let neg a =
    if a = min_int then fail "-(%d) overflows a 63-bit int (min_int has no negation)" a
    else -a

  let abs a =
    if a = min_int then fail "abs %d overflows a 63-bit int (min_int has no negation)" a
    else Stdlib.abs a

  (* Two's complement addition is exact modulo 2^63, so a sum is wrong exactly when
     both operands share a sign and the result does not. *)
  let add a b =
    let s = a + b in
    if a >= 0 = (b >= 0) && s >= 0 <> (a >= 0) then
      fail "%d + %d overflows a 63-bit int" a b
    else s

  let sub a b =
    let d = a - b in
    if a >= 0 <> (b >= 0) && d >= 0 <> (a >= 0) then
      fail "%d - %d overflows a 63-bit int" a b
    else d

  (* |a| and |b| below 2^30 bound the product by 2^60, which is every coefficient and
     bound a real model has; that fast path costs four comparisons where the exact one
     costs a division. Same split, and the same constant, as [Checked.mul]. *)
  let small = 0x3FFFFFFF

  let mul a b =
    if a >= -small && a <= small && b >= -small && b <= small then a * b
    else if a = 0 || b = 0 then 0
    else if a = -1 then neg b
    else if b = -1 then neg a
    else
      (* [a] is neither 0 nor -1 here, so this divides neither by zero nor by -1. *)
      let p = a * b in
      if p / a <> b then fail "%d * %d overflows a 63-bit int" a b else p
end

(* An .opb line [... = b] is two constraints as far as VeriPB is concerned, so it
   would shift every id after it. We never emit one; see [add_equality]. *)
exception Equality_in_opb

(* ---------------------------------------------------------------------------
   The width limits are options, off by default, and a wide domain warns (M7-T1)
   ---------------------------------------------------------------------------

   The DEFAULT BUILD REFUSES NOTHING on width: both limits below start as [None]. What
   it does instead is REPORT the cost: [declare_int] encodes the wide domain, writes a
   warning on stderr each time a single declaration crosses [width_warn_threshold]
   (which starts at the old cap, 10 000), and keeps counters on [t] that bin/main.ml
   prints under --stats.

   Why report rather than refuse. The order encoding is width-proportional: a variable
   of declared width w costs w - 1 ladder clauses, and every justification that cancels
   it is Theta(w) literals long (D-0028). That cost is PROOF SIZE and CHECKER TIME, and
   a large machine does not repeal it, so a model whose encoding nobody can check must
   still say so. A silent success would be exactly as wrong as the silent failure, and
   this module is the one that mints the cost, so it is the one that has to say so.

   Why not refuse. The two numbers below were hard refusals until M7-T1, because the
   laptop baguette was written on had 15 GB of RAM shared by every session. That is a
   fact about a laptop, not about the problem, and the MiniZinc corpus runs on a node
   with two terabytes.

   Both limits stay REACHABLE, defaulting off:

     --max-order-width=N     BAGUETTE_MAX_ORDER_WIDTH=N     (N, or "none")
     --max-direct-values=N   BAGUETTE_MAX_DIRECT_VALUES=N   (N, or "none")
     --width-warn=N          BAGUETTE_WIDTH_WARN=N          (N, or "none" to silence)

   The old constants keep their names and their values. They are no longer the limit;
   they are the limit YOU GET IF YOU ASK FOR ONE, and the derivation of 10 000 in the
   [max_order_width] comment below is still the derivation of that default. *)

(* Above this many values a REQUESTED direct-encoding limit refuses to materialise one:
   the proof would be larger than the search. Not enforced unless
   [direct_values_limit] is set. *)
let max_direct_values = 100_000

(* A direct-encoding table: the id of each value's line, at [v - base], [-1] while unset
   (an id is positive). It replaced a polymorphic [Hashtbl] keyed by the value (D-0384):
   [ensure_direct] fills every value of [lo, hi] at once, so the table is dense, and the
   generic table's [compare] and [hash] were C calls at every lookup -- all_different's
   derivations ask four of them per pair ([Alldiff.pair_amo]'s halves). It answers what the
   table answered for every value; [direct_ids], the one reader of all its entries, sorts
   them, so the order they are visited in reaches no line. *)
module Dtbl = struct
  type t = { base : int; ids : int array }

  let create lo hi = { base = lo; ids = Array.make (Int.max 0 (hi - lo + 1)) (-1) }
  let replace t v id = t.ids.(v - t.base) <- id

  let find_opt t v =
    let i = v - t.base in
    if i >= 0 && i < Array.length t.ids then
      let id = Array.unsafe_get t.ids i in
      if id >= 0 then Some id else None
    else None

  let find t v = match find_opt t v with Some id -> id | None -> raise Not_found
  let iter f t = Array.iteri (fun i id -> if id >= 0 then f (t.base + i) id) t.ids
end

type dvar = {
  (* v -> id of   ~x_eq_v \/ x_ge_v          (present iff v > lo) *)
  d_lo : Dtbl.t;
  (* v -> id of   ~x_eq_v \/ ~x_ge_(v+1)     (present iff v < hi) *)
  d_hi : Dtbl.t;
  (* v -> id of   x_eq_v \/ ~x_ge_v \/ x_ge_(v+1)   (always present) *)
  d_fwd : Dtbl.t;
}

module IMap = Map.Make (Int)

type ivar = {
  name : string;
  lo : int;
  hi : int;
  (* The id of the FIRST consistency constraint  x_ge_(lo+2) -> x_ge_(lo+1); the rung
     at value v (lo < v < hi) is  ladder_base + (v - lo - 1),  see [consistency_id].
     Meaningful only when hi - lo >= 2, i.e. when there is a rung at all. One base
     suffices because the ids are minted consecutively by the one [for] loop in
     [mint_order], and nothing else mints in between: the rungs' ids are an arithmetic
     progression. For a bits variable the field holds its [lb_row] and is not read.

     M7-T27 (b) replaced a per-value [Hashtbl] from v to the rung's id, which was the
     larger half of the ~300 bytes of live heap per rung that D-0123 found to be the
     memory wall on wide instances (the binding, the boxed value and the bucket array,
     resized log(width) times). *)
  ladder_base : cid;
  (* h -> id of the HOLE clause  x_ge_h -> x_ge_(h+1),  for each declared hole h.
     Kept as a table because holes are sparse, and kept apart from the ladder because
     the two are indexed by the same integers and mean opposite implications: at the
     same value h, the ladder holds the downward rung and this holds the upward one.
     See [declare_int] (M7-T11). An immutable map, written once per hole at the
     declaration, so a variable without holes (almost all of them) holds the shared empty
     map: it was a [Hashtbl] of 16 buckets per variable, 176 bytes for nothing on most,
     0.75 GB of code-generator's live heap (M21-memory-T3, D-0273). *)
  mutable hole_rows : cid IMap.t;
  mutable direct : dvar option;
  (* M8-bits-encoding-T2 (D-0130 section 4, D-0132). [Order] is every variable at
     `--bits-above none` and every ineligible one; [Bits] carries the bit count and the
     ids of the two bound rows `@lb` (`Σ 2^i x_bit_i >= 0`) and `@ub`
     (`-Σ 2^i x_bit_i >= -(hi - lo)`), consecutive by construction. *)
  repr : repr;
  (* v -> the ids (B1, B2) of the atom `x_ge_v` minted by [ensure_atom]: for a bits
     variable the `red` pair, for an order variable the `rup` bridge HALVES, each minted
     at its first citation by [order_bridge] (D-0270), [no_half] for one not yet written.
     An immutable map, so an atom-less variable costs nothing: D-0270 first kept the
     halves in a field of their own, and that one word per declared variable was 42 MB of
     live heap on 2018 proteindesign12 1CM1 (5.3 M variables). *)
  mutable atoms : (cid * cid) IMap.t;
  (* An ORDER variable's `rup Σ x_ge_w >= 0` / `rup Σ ~x_ge_w >= 0`, minted once by
     [bound_lines] when a mixed-row derivation first weakens it (D-0132 section 2.2). A
     bits variable's bound lines are its `.opb` rows. *)
  mutable bound_lines : (cid * cid) option;
}

and repr = Order | Bits of { n : int; lb_row : cid; ub_row : cid }

(* The tables keyed on a FlatZinc identifier ([ints], [taken] and the others below) are
   [Name_tbl]: a [Hashtbl] specialised to [string], comparing keys with [String.equal]
   and hashing them with [String.hash], which returns [Hashtbl.hash]'s value without the
   generic hash's dispatch. Same hash value and the same resizing as the generic table,
   so the same bucket layout and iteration order; nothing iterates these tables anyway.
   It pays because [find] runs on every literal [ge]/[le]/[eq] commits: the generic
   table's polymorphic [compare] was a C call per probe (D-0080 measured that "hashing
   per literal" on wide compiles; M6-T11, D-0085, specialised the table to strings), and
   [find] was still 10.5 % of elitserien handball12 with the proof before M20-pernode-T4
   moved it to [Name_tbl] (D-0236). *)
module Names = Name_tbl

(* ---------------------------------------------------------------------------
   The .opb is STREAMED, and its header is COUNTED, not scanned (M7-T27 (b))
   ---------------------------------------------------------------------------

   Under [Stream_rows_to], a row is rendered to the .opb's body the moment [commit]
   mints its id, and is not kept. The header's two figures, which used to be found by
   scanning every row at the end, are counters maintained at the same moment, in every
   sink:

   - [Occurs] counts the distinct OPB variable names that occur in committed rows.
     [Lit.render] is injective on (sanitize owner, kind, value): the suffix is
     `[m]digits`, so none of "_ge_", "_eq_" and "_bit_" can fall inside it, and the
     split of a rendered name into prefix, kind and value is unique. A name is
     therefore a point (owner', kind, v), and the ladder of x is the ONE INTERVAL
     (x', Ge, [lo+1, hi]): the rung at v mentions x_ge_(v+1) and x_ge_v for
     lo < v < hi, and the hole rows mention nothing outside that. So the ladder is
     counted in O(1) per declaration, with no entry per rung, and only the model's own
     rows probe, once per run of one owner -- where [Opb.write] probed every literal
     at the end, over every rung too.
   - the renamed owners are recorded in first-occurrence order as rows are committed,
     once per ladder declaration and once per run of one owner in every other row (see
     [add_constraint]) -- the same order [Opb.rename_comments] produces from a list.

   Why. D-0123's family C was 159 Challenge instances that died inside a ladder loop at
   ~300 bytes of live heap per rung, because every committed row was kept as an
   [Opb.constr] until the .opb was rendered from the list, which [Opb.write] then scanned
   twice more. On the widest instance that was 26 M rows and a 3.0 GB .opb held as OCaml
   data.

   Where the rows GO is the [sink]. The CLI chooses before [Compile] runs, through
   [row_sink] (an ambient setting, like [order_width_limit] and for the same reason:
   [Compile.compile] calls [create ()] and is the only door). Tests keep the default,
   [Retain_rows], under which [constraints] still returns the rows and [write_opb]
   is what it was; and one test ([test_m7t27_streamed_opb_is_byte_identical]) writes
   the same encoding both ways and compares the bytes. *)

module Occurs = struct
  (* Sorted, disjoint, closed integer intervals; [merge a b r] merges [a, b] in, and
     [overlap a b r] says how many of its integers [r] already covers, so an [add_*]
     below grows [count] by the difference. Lists stay a few entries long: one ladder
     interval per (owner, kind), plus the odd point outside it. *)
  type ranges = (int * int) list

  let overlap a b (l : ranges) =
    List.fold_left (fun n (c, d) -> n + max 0 (min b d - max a c + 1)) 0 l

  let rec merge a b : ranges -> ranges = function
    | [] -> [ (a, b) ]
    | (c, d) :: rest when d < a - 1 -> (c, d) :: merge a b rest
    | (c, d) :: rest when c > b + 1 -> (a, b) :: (c, d) :: rest
    | (c, d) :: rest -> merge (min a c) (max b d) rest

  let rec covered v : ranges -> bool = function
    | [] -> false
    | (c, d) :: rest -> (c <= v && v <= d) || (c <= v && covered v rest)

  type owner = { mutable ge : ranges; mutable eq : ranges; mutable bit : ranges }
  type t = { tbl : owner Names.t; (* keyed by the SANITISED owner *) mutable count : int }

  let create () = { tbl = Names.create 64; count = 0 }

  let owner t x =
    let key = Lit.sanitize x in
    match Names.find_opt t.tbl key with
    | Some o -> o
    | None ->
        let o = { ge = []; eq = []; bit = [] } in
        Names.add t.tbl key o;
        o

  let add_range t x a b =
    if a <= b then (
      let o = owner t x in
      let n = b - a + 1 - overlap a b o.ge in
      o.ge <- merge a b o.ge;
      t.count <- t.count + n)

  (* The bits x_bit_a .. x_bit_b of one declaration, in O(1) like a ladder's interval
     (M8-bits-encoding-T2). *)
  let add_bit_range t x a b =
    if a <= b then (
      let o = owner t x in
      let n = b - a + 1 - overlap a b o.bit in
      o.bit <- merge a b o.bit;
      t.count <- t.count + n)

  (* The direct literals x_eq_a .. x_eq_b, as one interval, for the per-run accounting
     of [add_constraint] (M11-complexity-T7). *)
  let add_eq_range t x a b =
    if a <= b then (
      let o = owner t x in
      let n = b - a + 1 - overlap a b o.eq in
      o.eq <- merge a b o.eq;
      t.count <- t.count + n)

  (* [add_var] over the run x_k_a .. x_k_b of one kind ([Lit.kind_rank]), all at once.
     The ranges are a set kept in its one canonical form (sorted, disjoint, never
     adjacent: [merge] absorbs both), so adding a run's points one by one or as one
     interval leaves the same list, and [count] grows by the points newly covered either
     way. *)
  let add_run t x kind a b =
    match kind with
    | 0 -> add_range t x a b
    | 1 -> add_eq_range t x a b
    | _ -> add_bit_range t x a b

  let add_var t (v : Lit.pbvar) =
    match v with
    | Lit.Ge (x, k) -> add_range t x k k
    | Lit.Bit (x, k) -> add_bit_range t x k k
    | Lit.Eq (x, k) ->
        let o = owner t x in
        if not (covered k o.eq) then (
          o.eq <- merge k k o.eq;
          t.count <- t.count + 1)

  let mem t (v : Lit.pbvar) =
    match Names.find_opt t.tbl (Lit.sanitize (Lit.owner v)) with
    | None -> false
    | Some o -> (
        match v with
        | Lit.Ge (_, k) -> covered k o.ge
        | Lit.Eq (_, k) -> covered k o.eq
        | Lit.Bit (_, k) -> covered k o.bit)
end

(* Where a committed row goes. *)
type sink =
  | Retain of Opb.constr list (* newest first; [constraints] reverses it *)
  | Stream of { path : string; oc : out_channel } (* the body, rendered as minted *)
  | Discard (* no .opb will be asked for *)
  | Written (* a streamed body that [write_opb] has already consumed *)

type sink_policy = Retain_rows | Stream_rows_to of string | Discard_rows

(* How [add_all_different] writes a scope's .opb rows: see [alldiff_per_value]. *)
type alldiff_rows = Auto | Pairs | Amo

(* THE ENCODING'S CONFIGURATION (M22-review-T11, D-0297): every setting the CLI or the
   environment gives the encoding, in ONE immutable value. bin/main.ml builds it from the
   command line and [limits_from_env], and hands it to [Compile.compile], which reads its
   eligibility half before the encoding exists and gives it to [create]; from there it is
   [t.config]. Until D-0297 these were ten process-wide refs. Each field's meaning is
   stated where it is read; [default_config] is the shipped default of each.

   [row_sink]          where a committed row goes ([create]).
   [opb_comments]      D-0290 (D-0289 option D): under `--proof-comments` the .opb carries
                       `*` comment lines for a reader, and nothing else changes. One line
                       before each variable's rows, saying what its literals mean: a bits
                       variable's offset from [lo] ([bits_note]), which is written nowhere
                       else in the file, and an order variable's domain ([order_note]); and
                       one line before each row [add_int_lin_le] commits, giving it over the
                       integers ([lin_le_note]). A comment is not a constraint: the header's
                       `#variable=` and `#constraint=` and every row's id and label are the
                       same with and without them, and with the switch off (the default)
                       the .opb is byte-identical to what it was.
   [e2e_request]       the END-TO-END request (M14-e2e-verification-T3, D-0187): under
                       `--e2e` baguette also writes a proof prefix that derives each of its
                       .opb rows from cake_pb_cp's verified encoding of the model
                       (lib/proof/e2e.ml); this is the path of the file the prefix is
                       written to while the .opb is built, and [start_proof] copies it into
                       the proof. [None], the default, is every byte as before.
   [order_width_limit], [direct_values_limit], [width_warn_threshold]: the width limits
                       of M7-T1 ([order_width_exceeds], [check_direct_size], [mint_order]).
   [bits_above]        the bits threshold ([wants_bits]).
   [encoding_budget]   the clause budget of M7-T8 ([check_encoding_budget]).
   [alldiff_rows], [alldiff_threshold]: the all_different rows rule (D-0272 amendment).

   Two settings stay process-wide refs, on purpose: [heap_limit_mb], because the heap and
   the Gc alarm that enforces it belong to the process, and [warn_sink], a hook. *)
type config = {
  row_sink : sink_policy;
  opb_comments : bool;
  e2e_request : string option;
  order_width_limit : int option;
  direct_values_limit : int option;
  width_warn_threshold : int option;
  bits_above : int option;
  encoding_budget : int option;
  alldiff_rows : alldiff_rows;
  alldiff_threshold : int;
}

(* The old hard cap on an order ladder's width, now only the default warning threshold
   (see [width_warn_threshold] below, M7-T1). *)
let max_order_width = 10_000

(* The pairwise table above which `auto` takes the per-value rows (D-0272 amendment, where
   it is measured): 16 M rows. With proof the pairwise form holds about 0.46 GB of heap per
   million rows (ghoulomb 4-9-20: 3.3 GB at 7.2 M, 5-7-22: 5.9 GB at 12.9 M, at 200 nodes),
   so 16 M rows is where it stops fitting the 8 GiB a series run gives it; no all_different
   of the Challenge alldiff instances, the lanes or the test models lies between 12.9 M and
   42.8 M (the smallest refused scope), so any value in that interval picks the same forms.
   bin/main.ml can lower it for the boundary test (BAGUETTE_ALLDIFF_T, test-only). *)
let default_alldiff_threshold = 16_000_000

let default_config =
  {
    row_sink = Retain_rows;
    opb_comments = false;
    e2e_request = None;
    order_width_limit = None;
    direct_values_limit = None;
    (* starts at the old cap on purpose, see [width_warn_threshold] below *)
    width_warn_threshold = Some max_order_width;
    (* [Some 0] is the DEFAULT since D-0199/D-0201, see [bits_above] below *)
    bits_above = Some 0;
    encoding_budget = None;
    (* [Amo] is the DEFAULT since D-0385 (the per-value rows for every scope), see
       [add_all_different]'s header; [Auto] was the default before *)
    alldiff_rows = Amo;
    alldiff_threshold = default_alldiff_threshold;
  }

(* What a caller that passes no configuration gets: [default_config], unless a test suite
   replaced it with [For_tests.set_default] (the eight suites that run on the order
   encoding do, at start-up). bin/main.ml always passes one, so a normal run never reads
   this. The one process-wide value left of the ten. *)
let implicit_config = ref default_config
let resolve_config = function Some c -> c | None -> !implicit_config

(* One all_different scope posted with a row per VALUE (D-0271, [add_all_different_amo]):
   its variables in the order given, and per value held by two or more of them, the value
   and the id of its .opb row. *)
type amo_family = { af_index : int; af_names : string list; af_rows : (int * cid) list }

(* D-0396: an all_different an `inverse` IMPLIES (lib/flatzinc/compile.ml's stage 2) given
   the per-value at-most-one lines without a per-value .opb row: each is derived from the
   channel rows, see [add_channel_amo]. [cs_names] and [cs_index] are the scope's
   variables in order and the index each holds in its array; [cs_other v] is the cell of
   the OTHER array at index [v]; [cs_rows k v] the ids of the two channel rows
   `A_k <> v \/ B_v >= i` and `A_k <> v \/ B_v <= i` (i = [cs_index.(k)]), [None] for a
   row the .opb does not hold because a half of it is the constant true. *)
type channel_other = Other_var of string | Other_const of int

type channel_spec = {
  cs_names : string array;
  cs_index : int array;
  cs_values : int list;
  cs_other : int -> channel_other;
  cs_rows : int -> int -> cid option * cid option;
}

type t = {
  config : config; (* the configuration it was created with, D-0297 *)
  ints : ivar Names.t;
  taken : unit Names.t;
      (* [Lit.sanitize k] for every key [k] of [ints], kept beside it where [ints] grows
         ([mint_order], [mint_bits]), so [fresh_aux_name] reads it instead of rebuilding
         it from all of [ints] on every call (O(vars) per auxiliary, O(vars * rows) per
         compile, M6-T11). Never shrinks, because [ints] never does. *)
  mutable decl_rev : string list;
  mutable found_last : ivar option;
      (* The variable [find] answered last: a one-entry memo in front of [ints], see
         [find]. *)
  mutable find_memo : ivar option array;
      (* The direct-mapped memo behind it ([find], D-0376): [memo_size] cells, allocated
         at the first miss of [found_last], [[||]] until then. *)
  mutable sink : sink;
  occurs : Occurs.t; (* the distinct variable names of every committed row *)
  mutable renamed_rev : string list; (* `name x -> x'` comments, newest first *)
  renamed_seen : unit Names.t;
  notes : bool; (* [config.opb_comments] (D-0290) *)
  mutable notes_rev : (int * string) list;
      (* Under [Retain]: the `*` comment lines, newest first, each with the id of the row
         it precedes. Under [Stream] a note goes straight to the body (D-0290). *)
  mutable n : int; (* ids 1..n have been assigned *)
  mutable objective : Opb.objective option;
  mutable n_aux : int;
  (* The next suffix [fresh_aux_name] tries for an auxiliary Boolean this encoding mints
     of its own accord: each [int_lin_ne] pair of big-M rows needs one (M1-T9), as do a
     reified equality and each selector of a choice group. Only ever increases, so a
     name handed out once is never handed out again even after a failed candidate. *)
  (* M7-T1. What the encoding COST, accumulated as it is minted. These exist because
     the width refusal was also a diagnostic: with the refusal gone by default, this is
     what is left to tell a reader that their model asked for an encoding nobody can
     check. [ladder_clauses] is the order-ladder total over every [declare_int]
     (D-0028's width-proportional cost, summed across variables -- the per-variable cap
     never bounded it, and said so); [widest] is the single worst declaration, which is
     the one a reader can act on; [direct_values] counts the values materialised into
     direct encodings. Printed by bin/main.ml under --stats. *)
  mutable ladder_clauses : int;
  mutable widest : (string * int * int) option; (* name, lo, hi *)
  mutable direct_values : int;
  hole_atoms : (string * int * int, unit) Hashtbl.t;
      (* The value and interval literals [ensure_hole_atom] defined on demand
         (BAGUETTE_HOLE_FACTS, D-0325), keyed (x, a, b): [a = b] is [x_eq_a]. Empty while
         the switch is at [bounds]. *)
  mutable at_start : (Writer.t -> unit) list;
      (* [at_start_proof]'s callbacks, newest first; [start_proof] runs them oldest first
         at its end. *)
  direct_wanted : unit Names.t;
      (* The variables a propagator has declared it will need the DIRECT encoding for
         ([request_direct]), recorded at compile time and materialised by
         [start_proof]. Added with all_different's Hall justification (M4-T1), which
         cites the channelling lines by id.

         Why a request list and not [ensure_direct] at the point of use: the direct
         encoding is written with [red], which needs a [Writer.t], and a propagator
         has none -- [Propagator.propagate] takes a [Store.t] and nothing else, and
         that is not an oversight (lib/core/propagator.ml). An [Explanation.t] is a
         VALUE naming constraint ids, not a function that writes them (D-0027 point 1,
         [Explanation.Model_row]), so
         the ids it names must already exist when the propagator builds it. So the
         materialisation happens once, at the top of the proof, for the variables
         [Compile] says will need it, and the propagator reads the ids back out.

         Declared order, not request order, so that the .pbp is byte-identical
         whatever order [Compile] walks the constraints in ([direct_requested] below
         reads the set in declaration order). The determinism lane is what would catch
         a regression here. *)
  alo : (string, cid) Hashtbl.t;
  (* x -> the id of the at-least-one line [derive_at_least_one] wrote for it,
     populated by [start_proof] alongside the direct encoding itself. *)
  (* What the bits arm cost, for `--stats` (D-0130 section 10):
     declarations on bits and their bound rows; eligible-by-width variables held back
     by scope, per family ([note_held_back], written by [Compile]); and on the proof
     side the atoms minted, the sparse-chain links, the order bridge pairs and the order
     bound lines, each a level-0 line nothing retires before the conclusion's sweep. *)
  mutable bits_vars : int;
  mutable bits_rows : int;
  mutable held_back_rev : (string * int) list; (* family -> count, newest family first *)
  mutable n_atoms : int;
  mutable n_links : int;
  links : (string * int * int, cid) Hashtbl.t;
      (* D-0397: each link's id, by (x, vh, vl), for [atom_neighbour] *)
  mutable n_bridges : int;
  mutable n_bound_lines : int;
  mutable n_bits_prunings : int; (* bits-arm `pol` lines written (D-0130's atoms/prune) *)
  mutable n_bits_ladder : int;
      (* of those, the ones written on D-0270's ladder rule: an order term left in the
         `pol`, no bridge or bound line minted *)
  mutable n_bits_rup : int;
  (* and of those, the ones pinned by `rup` (a wide order fact) *)
  (* Set by [close_atoms] once a root contradiction is on the page: the checker accepts
     a `red` over a contradictory database whatever its witness, so such a line proves
     nothing (D-0053), and [ensure_atom] raises instead (D-0130 section 5.4). *)
  mutable atoms_closed : bool;
  (* The CHOICE groups -- selector Booleans posted by [add_choice] that the rows leave
     free at a tie -- newest first, and how many. [assignment_lits] lists every group's
     selectors after the bindings. They came with maxmin over bits, whose pruning goes
     through one selector row per operand (M8-bits-encoding-T3, D-0134 section 2.4). *)
  mutable choices_rev : choice list;
  mutable n_choices : int;
  (* The ROOT LEMMAS a model-row family asked [start_proof] to derive, newest first:
     constraints the model rows entail but do not state, each derived as one `rup` at
     the top of the proof (M7-T28, D-0146 section 3.2). See [add_root_lemma]. *)
  mutable lemmas_rev : Opb.constr list;
  (* How many lemmas, how many of them a derivation CITES by id (D-0151 section 2), and
     the id each got when [start_proof] wrote it, by registration index. See
     [add_cited_lemma]. *)
  mutable n_lemmas : int;
  mutable n_cited : int;
  mutable lemma_ids : Writer.cid array;
  (* D-0271, under BAGUETTE_ALLDIFF_ROWS=amo only: the all_different scopes posted with
     one row per VALUE ([add_all_different_amo]), newest first, and the id of the
     direct-literal at-most-one line [start_proof] derives from each value's row, keyed
     by (family, value). Both stay empty under the default `pairs`. *)
  mutable amo_fams_rev : amo_family list;
  mutable n_amo_fams : int;
  amo_ids : (int * int, Writer.cid) Hashtbl.t;
  (* D-0396, under BAGUETTE_INVERSE_AMO=on only: the families of [add_channel_amo], newest
     first, their lines derived by [start_proof] from the channel rows and filed in
     [amo_ids] under the family's index like the others. Emptied once derived, so the
     channel rows' id table compile.ml's closures hold is released then. *)
  mutable chan_fams_rev : (amo_family * channel_spec) list;
  mutable n_chan_fams : int;
  (* Under `--e2e`, the prefix writer every declaration and every committed row is
     reported to ([E2e], see [e2e_request]). [None] otherwise, and then no line of this
     module behaves differently. *)
  e2e : E2e.t option;
}

(* One choice group: its selectors, and which one a solution picks, read from the
   solution's bindings by FlatZinc name. Built by lib/flatzinc/compile.ml from the
   propagator that owns the group (maxmin's [chosen]); this module sees names and
   values only. *)
and choice = { ch_sels : string list; ch_pick : (string -> int) -> int }

(* The encoding the CLI is currently building, for the REACTIVE heap guard alone (the
   resource guard below, M7-T8).

   A [Gc] alarm, or the timer behind [poll_heap], fires from wherever the allocation
   happened to be; it has no [t] in hand and cannot be given one. Its diagnostic still
   has to name a variable, because "out of memory" is not a diagnostic. So [create]
   parks the encoding here and [refuse_heap] and [out_of_memory_message] read the
   counters back out. Nothing else may read it -- every other caller already holds the
   [t] it means. It is one of the library's process-wide mutable
   values, which M22-review-T11 proposes to remove.

   Last [create] wins, which is right: the CLI makes one, and a test that makes several
   is describing the one it is currently filling. *)
let live : t option ref = ref None

let create config =
  {
    config;
    ints = Names.create 64;
    taken = Names.create 64;
    decl_rev = [];
    found_last = None;
    find_memo = [||];
    sink =
      (match config.row_sink with
      | Retain_rows -> Retain []
      | Discard_rows -> Discard
      | Stream_rows_to path -> Stream { path; oc = open_out path });
    occurs = Occurs.create ();
    renamed_rev = [];
    renamed_seen = Names.create 8;
    notes = config.opb_comments;
    notes_rev = [];
    n = 0;
    objective = None;
    n_aux = 0;
    at_start = [];
    direct_wanted = Names.create 16;
    hole_atoms = Hashtbl.create 16;
    alo = Hashtbl.create 16;
    ladder_clauses = 0;
    widest = None;
    direct_values = 0;
    bits_vars = 0;
    bits_rows = 0;
    held_back_rev = [];
    n_atoms = 0;
    n_links = 0;
    links = Hashtbl.create 64;
    n_bridges = 0;
    n_bound_lines = 0;
    n_bits_prunings = 0;
    n_bits_ladder = 0;
    n_bits_rup = 0;
    atoms_closed = false;
    choices_rev = [];
    n_choices = 0;
    lemmas_rev = [];
    n_lemmas = 0;
    n_cited = 0;
    lemma_ids = [||];
    amo_fams_rev = [];
    n_amo_fams = 0;
    amo_ids = Hashtbl.create 16;
    chan_fams_rev = [];
    n_chan_fams = 0;
    e2e = Option.map E2e.create config.e2e_request;
  }

let config t = t.config

let create ?config () =
  let t = create (resolve_config config) in
  live := Some t;
  t

(* M20-pernode-T4 (D-0236): a ONE-ENTRY MEMO in front of the table, hit when [x] is
   PHYSICALLY ([==]) the name of the variable answered last. Sound because [ints] never
   rebinds a name ([declare_int_gen] and [declare_int_bits] raise [Redeclared] rather than
   replace) and only a found variable is remembered, so a hit returns what the table
   would; an equal string that is not that very one just misses. It pays because a
   caller names one variable several times in a row -- [Trace.bits_arm] over a reason's
   facts, a literal's [Justify.validate_lit] then its rendering -- with the string the
   store and the encoding share: on elitserien handball12 with the proof, 39 % of 25 000
   lookups per node were physical repeats of the one before, and none was equal without
   being physical. The memo keeps the [Some] the table returned, so a miss allocates
   nothing more than it did; a version that kept a placeholder variable instead of an
   option measured 0.3 % worse. *)
(* And behind it since D-0376 a DIRECT-MAPPED memo of [memo_size] cells, the cell chosen
   by the name's length and last eight bytes ([memo_slot], Store's of D-0245), a hit when
   the cell's variable's name is PHYSICALLY [x]. Sound for the same reason: a cell holds a
   variable the table answered for an equal name, and the table never rebinds one; the
   slot only decides where an answer is kept. It answers the bits arm's derivations, which
   look up every term of a row by name ([Justify.order_summand], [bound_lines]): 5.5 % of
   tiny-cvrp medium 13's cycles with the proof went to the table's hashing and walk
   (D-0375 section 5). A cell is written only on a miss, so a hit costs no write barrier,
   and it holds the [Some] the table returned, so a hit that refreshes [found_last]
   allocates nothing. *)
let memo_bits = 12
let memo_size = 1 lsl memo_bits

external string_get64u : string -> int -> int64 = "%caml_string_get64u"

let memo_slot name =
  let n = String.length name in
  let h =
    if n >= 8 then Int64.to_int (string_get64u name (n - 8))
    else
      let h = ref 0 in
      for i = 0 to n - 1 do
        h := (!h lsl 8) lor Char.code (String.unsafe_get name i)
      done;
      !h
  in
  (h lxor n * 0x2545F4914F6CDD1D) lsr (Sys.int_size - memo_bits)

let find t x =
  match t.found_last with
  | Some v when v.name == x -> v
  | _ -> (
      if Array.length t.find_memo = 0 then t.find_memo <- Array.make memo_size None;
      let slot = memo_slot x in
      match Array.unsafe_get t.find_memo slot with
      | Some v as c when v.name == x ->
          t.found_last <- c;
          v
      | _ -> (
          match Names.find_opt t.ints x with
          | Some v as found ->
              t.found_last <- found;
              Array.unsafe_set t.find_memo slot found;
              v
          | None -> raise (Undeclared x)))

let is_declared t x = Names.mem t.ints x

(* D-0270: an ORDER variable's declared width, 0 for a bits variable; one lookup, no
   tuple (lib/core/justify.ml asks it once per bits-arm derivation). *)
let order_width t x =
  let v = find t x in
  match v.repr with Bits _ -> 0 | Order -> v.hi - v.lo

let domain t x =
  let v = find t x in
  (v.lo, v.hi)

let vars t = List.rev t.decl_rev
let n_constraints t = t.n

(* The committed rows, in id order. Only under [Retain_rows]: a streamed row is on disk
   and nowhere else, which is the point. *)
let constraints t =
  match t.sink with
  | Retain rev -> List.rev rev
  | Stream _ | Discard | Written ->
      invalid_arg
        "Encoding.constraints: the rows were streamed, not retained (M7-T27 (b))"

(* Record that [x] renders under another name, the first time a row mentions it. *)
let note_renamed t x =
  if Lit.is_renamed x && not (Names.mem t.renamed_seen x) then (
    Names.add t.renamed_seen x ();
    t.renamed_rev <- Printf.sprintf "name %s -> %s" x (Lit.sanitize x) :: t.renamed_rev)

(* Mint the id and put the row where the sink says. The header's counts are NOT
   touched here: see [add_constraint] for the general row and [declare_int_gen] for the
   ladder, which accounts for all its rungs at once. *)
let commit t c =
  if Opb.relation c = Opb.Eq then raise Equality_in_opb;
  (* --time-limit before the search (D-0263): before [t] is touched. *)
  Deadline.tick 64;
  t.n <- t.n + 1;
  (match t.sink with
  | Retain rev -> t.sink <- Retain (c :: rev)
  | Stream { oc; _ } -> Opb.output_row oc t.n c
  | Discard -> ()
  | Written ->
      invalid_arg "Encoding.add_constraint: the .opb has already been written (I-X5)");
  (match t.e2e with Some e -> E2e.row e ~id:t.n c | None -> ());
  t.n

(* D-0290: the text of the `*` comment lines (without the `* `), pure so that
   test/unit/test_proof.ml can pin them. [bits_note]: x is lo plus its weighted bits,
   the offset written first and omitted at 0 --
     x = 1000 + 1 x_bit_0 + 2 x_bit_1 + 4 x_bit_2, in 1000..1007
   with the bits named as the rows name them ([Lit.to_string], so after any renaming). *)
let bits_note x ~lo ~hi ~n =
  let b = Buffer.create 64 in
  Buffer.add_string b x;
  Buffer.add_string b " = ";
  if lo <> 0 then Printf.bprintf b "%d + " lo;
  for i = 0 to n - 1 do
    if i > 0 then Buffer.add_string b " + ";
    Printf.bprintf b "%d %s" (1 lsl i) (Lit.to_string (Lit.bit x i))
  done;
  Printf.bprintf b ", in %d..%d" lo hi;
  Buffer.contents b

(* An order variable: x = lo + the number of its true rungs x_ge_v, lo < v <= hi. *)
let order_note x ~lo ~hi = Printf.sprintf "%s in %d..%d, order encoding" x lo hi

(* A linear row over the integers, as the model states it: [sum a_i x_i <= rhs] with
   unit coefficients written bare and zero ones dropped, e.g. `x + y <= 2005`,
   `2 x - y <= 3`. An empty sum is `0`. *)
let lin_le_note terms rhs =
  let b = Buffer.create 64 in
  let first = ref true in
  List.iter
    (fun (a, x) ->
      if a <> 0 then (
        let m = abs a in
        if !first then (if a < 0 then Buffer.add_char b '-')
        else Buffer.add_string b (if a < 0 then " - " else " + ");
        if m <> 1 then Printf.bprintf b "%d " m;
        Buffer.add_string b x;
        first := false))
    terms;
  if !first then Buffer.add_char b '0';
  Printf.bprintf b " <= %d" rhs;
  Buffer.contents b

(* Put a comment line before the next row committed. Only under [t.notes]; the caller
   builds the text lazily ([f ()]), so the switch off costs one test. *)
let note t f =
  if t.notes then
    match t.sink with
    | Retain _ -> t.notes_rev <- (t.n + 1, f ()) :: t.notes_rev
    | Stream { oc; _ } ->
        output_string oc "* ";
        output_string oc (f ());
        output_char oc '\n'
    | Discard | Written -> ()

(* Append a constraint to the .opb and hand back the id [f] will give it.

   The header's accounting is done per RUN, not per term. A run is a stretch of
   consecutive terms whose owner is the same string (physically), of one kind, at
   consecutive values -- a whole variable's block of a linear row is one -- and it is
   added to [Occurs] as one interval ([Occurs.add_run]: the same set and the same count
   as its points one by one). [note_renamed] is called at the first term of every run,
   which is where every owner first occurs, so the renaming comments keep their
   first-occurrence order; it is idempotent after that. Per term this used to sanitise
   and hash the owner and scan it again for [note_renamed]: on openshop's 72 M terms of
   big-M rows, three passes over a 17-byte name and a table probe each. Done by
   M11-complexity-T7, the pass on the setup before the first node (D-0143). *)
let add_constraint t c =
  let rec go x kind lo hi = function
    | [] -> Occurs.add_run t.occurs x kind lo hi
    | (_, (l : Lit.t)) :: rest ->
        let y = Lit.owner l.Lit.v
        and k = Lit.kind_rank l.Lit.v
        and v = Lit.value l.Lit.v in
        if y == x && k = kind && v = hi + 1 then go x kind lo v rest
        else (
          Occurs.add_run t.occurs x kind lo hi;
          start y k v rest)
  and start x kind v rest =
    note_renamed t x;
    go x kind v v rest
  in
  (match Opb.terms c with
  | [] -> ()
  | (_, (l : Lit.t)) :: rest ->
      start (Lit.owner l.Lit.v) (Lit.kind_rank l.Lit.v) (Lit.value l.Lit.v) rest);
  commit t c

(* sum a_i l_i = b, as the two inequalities the checker would have split it into
   anyway -- but with ids we control. PROOF-FORMAT section 4 already says
   int_lin_eq is justified as two int_lin_le derivations; this is the same split. *)
let add_equality t terms rhs =
  let geq = add_constraint t (Opb.ge terms rhs) in
  let leq = add_constraint t (Opb.le terms rhs) in
  (geq, leq)

let set_objective t o = t.objective <- Some o
let objective t = t.objective

(* ---------------------------------------------------------------------------
   Order encoding
   --------------------------------------------------------------------------- *)

(* ---------------------------------------------------------------------------
   The width cap (M1-T54; decided in D-0041, a declared width limit because a proof
   nobody can store is not an answer, which is also where SPEC 3.1's paragraph comes from)
   ---------------------------------------------------------------------------

   The largest declared width [hi - lo] for which this module will build an order
   ladder WHEN A CAP IS ASKED FOR. With [order_width_limit] set to it, [declare_int]
   raises [Width_too_large] above it and allocates nothing. Since M7-T1 no cap is in
   force by default (D-0065), and this number is the default of a requested cap and the
   threshold of the width warning; the argument below is why it is that number.

   Why the cap is HERE. An order-encoded variable gets its ladder eagerly
   (PROOF-FORMAT section 3), so a declared width of w is w - 1 ladder clauses in the
   .opb before any constraint is posted, and -- the half that actually hurts -- the row
   expansion [expand_int_lin_le] is Theta(w) literals per variable, which makes every
   justification that cancels this variable's contribution Theta(w) literals long
   (D-0028: "the width is inherited from the encoding, not invented by
   order_reason.ml"). This module is the one that mints that cost. A cap anywhere
   downstream is a cap on a commitment already made.

   Why it is a refusal and not a budget. Three memory-ceiling incidents on 2026-09-16
   were all this shape, and the reason the existing defences did not help is that all
   three act after the allocation is under way: `ulimit -v` and [Mem_guard] (the heap
   alarm every test suite installs, M1-T53) kill a run, and
   scripts/check_test_widths.py sees only the *syntactic* form of a wide
   domain in a test file. Refusing at the declaration is different in kind -- nothing is
   allocated, and the caller can say which variable and where.

   The number, and why this one. D-0028 measures the shape at a series of widths (two
   variables, one row, refuted at the root having pruned nothing):

     w        .opb     .pbp    solve   verify
     999      126 kB   23.9 kB  50 ms   18 ms   <- test/models/width_root_unsat.fzn
     9 999    1.36 MB  258 kB    —      130 ms
     99 999   14.6 MB  2.78 MB   4 s    1.3 s
     999 999  156 MB   29.8 MB  72 s    12 s

   10 000 is bracketed by measurements on both sides: it is the last width at which a
   whole model's artefacts still fit in a code review (a megabyte of .opb, a quarter of
   a megabyte of proof, a verify in the tens of milliseconds), and one order of
   magnitude below the first row where solving takes seconds and the .opb reaches eight
   figures. It also leaves a factor of ten above [width_root_unsat]'s w = 999, which is
   a deliberate, measured, load-bearing test and must keep passing.

   This is NOT [Checked.limit], and D-0029 point 3 is explicit that it must not become
   it: an overflow cap refuses models whose arithmetic cannot be *computed* and is a
   soundness requirement, while this refuses models whose proof cannot be *stored*, and
   the model it refuses is legal FlatZinc that baguette would otherwise answer
   correctly. Different justification, different bound, and hence SPEC 2.1's own
   sentence and its own decision record.

   The cap is PER VARIABLE, which is what [declare_int] can see. It therefore does not
   bound a model's total ladder: a thousand variables at w = 9 999 is still ten million
   clauses. That gap is deliberate and left open rather than papered over here -- an
   aggregate budget is a different check in a different place, with the awkward property
   that it must name a variable to blame for a total nobody variable caused. *)
(* [max_order_width] is defined with [default_config] above. *)

(* ---------------------------------------------------------------------------
   The live limits, [config.order_width_limit] and [config.direct_values_limit]. [None]
   is the default and means "do not refuse". (M7-T1)

   [config.width_warn_threshold] is the threshold at which an accepted-but-expensive
   declaration REPORTS itself. It starts at the old cap on purpose: 10 000 is where the
   artefacts stopped fitting in a code review, which is exactly the fact worth telling
   someone, and is now the only job that number does by default. [None] silences the
   warning.
   --------------------------------------------------------------------------- *)

(* Where a warning goes. A ref so a test can capture it; the default writes to stderr,
   never to stdout -- stdout is the FlatZinc solution stream and nothing may share it. *)
let warn_sink : (string -> unit) ref =
  ref (fun s ->
      prerr_string s;
      flush stderr)

let set_warn_sink f = warn_sink := f
let limit_string = function None -> "unlimited" | Some n -> string_of_int n
let order_width_limit_string config = limit_string config.order_width_limit
let direct_values_limit_string config = limit_string config.direct_values_limit

(* "none" / "unlimited" / "off" / "" clear a limit; a non-negative integer sets one.
   Anything else raises, because a mistyped budget that silently means "no budget" is
   the failure mode this whole row is about. In particular "-1" is NOT a spelling of
   "none" here: the neighbouring convention would make "-3" the only negative that is
   an error, which is precisely the trap. *)
exception Bad_limit of string * string

let limit_of_string ~what s =
  match String.trim (String.lowercase_ascii s) with
  | "" | "none" | "unlimited" | "off" -> None
  | t -> (
      (* DECIMAL DIGITS ONLY, checked before [int_of_string_opt]. OCaml's parser accepts
         "0x10" as 16, "0b11" as 3 and "1_0000" as 10 000, and a budget flag that reads
         a hex literal the user did not intend to write is the same silent surprise as
         one that reads a typo as "no budget". Found by test_proof.ml, which asserted
         "0x10" was an error and was right that it should be. *)
      let decimal =
        String.length t > 0
        && String.for_all (function '0' .. '9' -> true | _ -> false) t
      in
      if not decimal then raise (Bad_limit (what, s))
      else
        match int_of_string_opt t with
        | Some n when n >= 0 -> Some n
        | _ -> raise (Bad_limit (what, s)))

(* M8-bits-encoding-T2 (D-0130 section 10): `--bits-above W`, `BAGUETTE_BITS_ABOVE`.
   [Some k] puts every ELIGIBLE variable of width > k on bits; width 0 and 1 stay order
   by rule ([wants_bits]), so `0` and `1` are the same set. [Some 0] is the DEFAULT since
   D-0199/D-0201 (every eligible variable on bits). [None] (`--bits-above none`) is the
   order encoding everywhere, the solver before D-0201 byte for byte. Eligibility by
   scope is [Compile]'s and is checked there; [config.bits_above] answers the width half
   only. *)
let bits_above_string config =
  match config.bits_above with None -> "none" | Some n -> string_of_int n

let limits_from_env config =
  let get name v =
    match Sys.getenv_opt name with None -> v | Some s -> limit_of_string ~what:name s
  in
  {
    config with
    order_width_limit = get "BAGUETTE_MAX_ORDER_WIDTH" config.order_width_limit;
    direct_values_limit = get "BAGUETTE_MAX_DIRECT_VALUES" config.direct_values_limit;
    width_warn_threshold = get "BAGUETTE_WIDTH_WARN" config.width_warn_threshold;
    bits_above = get "BAGUETTE_BITS_ABOVE" config.bits_above;
  }

(* [lo <= hi] is a precondition. [hi - lo] is not always representable -- min_int..0 is
   a legal pair of 63-bit ints whose width is not one -- so the comparison never
   subtracts unless it has established that it may. Anything this reports really does
   exceed [n]: in the mixed-sign branch, [hi - lo >= hi] and [hi - lo >= -lo]. *)
let width_exceeds ~lo ~hi n =
  if n < 0 then true
  else if lo >= 0 || hi < 0 then (* Same sign: hi - lo cannot overflow. *)
    hi - lo > n
  else
    (* lo < 0 <= hi. Once both magnitudes are inside [n], hi - lo is at most 2n, so the
       last test is safe to evaluate. *)
    hi > n || lo < -n || hi - lo > n

(* The width as an int, when it is one. min_int..max_int has width 2^64 - 1 and simply
   is not a number here; [lo < 0 <= hi] makes [max_int + lo] safe to form. *)
let width_opt ~lo ~hi =
  if lo >= 0 || hi < 0 then Some (hi - lo)
  else if hi <= max_int + lo then Some (hi - lo)
  else None

(* The width half of eligibility: declared width >= 2 and above the threshold. *)
let wants_bits config ~lo ~hi =
  match (config.bits_above, width_opt ~lo ~hi) with
  | Some k, Some w -> w >= 2 && w > k
  | _ -> false

(* True when this declaration will be refused. Two independent reasons, and only one of
   them is a budget:

   1. the width is not REPRESENTABLE, so there is no ladder to build and no count to
      report. This is an arithmetic refusal in the family of [Unrepresentable], it is
      unconditional, and it is what stops a limitless [declare_int] sitting in a 2^64
      loop. M7-T1 did not remove it and must not.
   2. a limit has been ASKED FOR and this exceeds it. Off by default. *)
let order_width_exceeds config ~lo ~hi =
  match width_opt ~lo ~hi with
  | None -> true
  | Some _ -> (
      match config.order_width_limit with
      | None -> false
      | Some n -> width_exceeds ~lo ~hi n)

(* The direct encoding's limit, same shape. [size <= 0] means [hi - lo + 1] wrapped,
   which is the representability refusal again and is not optional. *)
let check_direct_size config x size =
  if size <= 0 then raise (Direct_too_large (x, size))
  else
    match config.direct_values_limit with
    | Some n when size > n -> raise (Direct_too_large (x, size))
    | _ -> ()

(* ---------------------------------------------------------------------------
   What the encoding cost (M7-T1)
   ---------------------------------------------------------------------------

   The counters the width refusal used to make unnecessary. bin/main.ml prints them
   under --stats; the per-declaration warning above fires without waiting for them. *)

type cost = {
  c_ladder_clauses : int; (* order-ladder clauses, summed over every declaration *)
  c_widest : (string * int * int) option; (* the single widest declared domain *)
  c_direct_values : int; (* values materialised into direct encodings *)
  c_constraints : int; (* .opb lines, i.e. ids minted *)
  c_bits_vars : int; (* M8-bits-encoding-T2: variables on the bits encoding *)
  c_bits_rows : int; (* their bound rows, 2 per variable *)
  c_held_back : (string * int) list; (* eligible by width, held by scope: family, count *)
  c_choices : int; (* M8-bits-encoding-T3: choice groups posted ([add_choice]) *)
}

let cost t =
  {
    c_ladder_clauses = t.ladder_clauses;
    c_widest = t.widest;
    c_direct_values = t.direct_values;
    c_constraints = t.n;
    c_bits_vars = t.bits_vars;
    c_bits_rows = t.bits_rows;
    c_held_back = List.rev t.held_back_rev;
    c_choices = t.n_choices;
  }

(* [Compile] says a variable was eligible by width and held back by [family]'s scope
   (D-0130 section 3.4); one call per (variable, family). *)
let note_held_back t family =
  let rec bump = function
    | [] -> [ (family, 1) ]
    | (f, n) :: rest when String.equal f family -> (f, n + 1) :: rest
    | e :: rest -> e :: bump rest
  in
  t.held_back_rev <- bump t.held_back_rev

(* The proof-side counters (D-0130 section 10), read after the proof is written. *)
type atom_stats = {
  a_atoms : int;
  a_links : int;
  a_bridges : int;
  a_bound_lines : int;
  a_bits_prunings : int;
  a_bits_ladder : int;
  a_bits_rup : int;
}

let atom_stats t =
  {
    a_atoms = t.n_atoms;
    a_links = t.n_links;
    a_bridges = t.n_bridges;
    a_bound_lines = t.n_bound_lines;
    a_bits_prunings = t.n_bits_prunings;
    a_bits_ladder = t.n_bits_ladder;
    a_bits_rup = t.n_bits_rup;
  }

let note_bits_pruning t = t.n_bits_prunings <- t.n_bits_prunings + 1

let note_bits_ladder t ~rup =
  t.n_bits_ladder <- t.n_bits_ladder + 1;
  if rup then t.n_bits_rup <- t.n_bits_rup + 1

let widest_width = function None -> 0 | Some (_, lo, hi) -> hi - lo

(* ---------------------------------------------------------------------------
   The graceful resource guard: an encoding budget and a heap budget, both off by
   default (M7-T8, D-0071)
   ---------------------------------------------------------------------------

   A run whose encoding or heap outgrows a budget the user asked for ENDS GRACEFULLY:
   it says what did not fit and what to narrow, and exits with status [exit_resource]
   (5), which a harness can bucket, instead of the OCaml runtime's abort.

   Why. D-0068's first full corpus run had 9 of 436 instances die with exit 134, and all
   nine were the same death: `Fatal error: allocation failure during minor GC`, the
   OCaml runtime aborting against a 32 GB per-job cap, on wide-domain models. In every
   one of the nine, M7-T1's width WARNING had already fired, and fired correctly. The
   warning did its job; the failure mode did not.

   The fix is NOT to put the declared-width refusal back, which D-0065 removed (the
   hardware limits became options, defaulting off). Declared width is still the wrong
   proxy -- it bounds one variable, and D-0065 showed a width-30 000 model solving and
   verifying. What was missing is a graceful END.

   PREDICTIVE AND REACTIVE, and the reason for both
   ------------------------------------------------

   A [Gc] alarm on its own would not have caught the nine. It is the mechanism
   test/unit/mem_guard.ml has used since M1-T53 and the shape here is deliberately
   its shape, but an alarm runs at the END OF A MAJOR GC CYCLE, and the abort those
   nine hit is a MINOR-heap allocation failure: the interval in which a run goes from
   "fine" to "the runtime gave up" can contain no major cycle at all. A guard that
   only watches cannot promise to act before the allocation it is watching for.

   A predictive bound can. The thing that actually grew in all nine is known exactly,
   because this module mints it: [ladder_clauses + direct_values], the size of the
   encoding in clauses and materialised values. It is computable BEFORE the ladder
   loop runs, it is deterministic, it costs one comparison per declaration, and it is
   the AGGREGATE that [max_order_width]'s own comment admits the per-variable cap
   never bounded ("a thousand variables at w = 9 999 is still ten million clauses.
   That gap is deliberate and left open rather than papered over here -- an aggregate
   budget is a different check in a different place"). This is that different place.

   So: the budget is the guard, and the heap watch is the backstop for what the budget
   cannot see -- the search's own allocation, the trail, learned constraints, the
   proof writer's buffers. They are not alternatives. Neither is a refusal: both are
   off by default (below), and the heap watch cannot refuse a model at all, only end
   the run it is already in.

   WHERE IT FIRES. The order and bits declarations ([mint_order], [mint_bits]) and
   [ensure_direct], BEFORE the loop that allocates, so a refused declaration leaves no
   trace and costs no allocation -- the same property M1-T54 gave the width refusal and
   the same sentence guards it. Plus a [Gc] alarm, installed by bin/main.ml, which fires
   wherever it fires, and since D-0200 a CPU-timer poll ([poll_heap]) for the stretch
   between two major cycles.

   WHAT IT SAYS. A count is not a diagnostic. Both messages name the declaration that
   crossed the line, what it would have added, what was already minted, the budget in
   force, and -- separately -- the widest domain declared so far, which is the one a
   reader can act on. "Out of memory" tells a reader nothing; "`q` over 1..1000000 is
   the widest declared domain; narrow it first" tells them what to type. *)

(* The budget, [config.encoding_budget], in encoding clauses-and-values. [None] is the
   DEFAULT and means no budget, per D-0065: the default build refuses nothing, the accepted language is
   fixed and maximal, and a limit that exists because a machine is small is an option.
   There is no measurement that would justify a default here -- the number would be a
   property of whichever node the measuring was done on, which is the whole reason
   D-0065 removed the last one. What IS measured is the cost of having the guard: the
   85-model suite of the time had no encoding over 3000 clauses, and the check is one
   comparison per declaration, so an unset budget changes no artefact and no timing. *)

(* The heap watch, in MB of OCaml heap. [None] is the default, same argument. *)
let heap_limit_mb : int option ref = ref None

(* The exit status a resource overrun ends in. It is DISTINCT from every other status
   this project uses -- 0 solved (SAT or UNSAT), 2 usage / bad model, 3 a model this
   solver does not support, 4 an internal invariant failure, 6 a failed write of an
   output file (bin/main.ml's [exit_write]) -- because a harness that
   cannot tell "your machine ran out" from "this proof is wrong" will bucket them
   together, and D-0068's SOLVE-ERR-134 bucket is precisely what that looks like.
   Named here rather than in bin/main.ml because the [Gc] alarm below exits directly
   and must use the same number. *)
let exit_resource = 5

type overrun = {
  o_what : string; (* the variable whose declaration crossed the budget *)
  o_kind : string; (* "order-ladder clauses" / "direct-encoding values" *)
  o_lo : int;
  o_hi : int;
  o_adds : int; (* what this declaration would add *)
  o_already : int; (* the encoding size before it *)
  o_limit : int;
  o_widest : (string * int * int) option; (* the widest declaration so far *)
}

(* The predictive guard fired: nothing was allocated for [o_what]. *)
exception Encoding_too_large of overrun

(* The reactive guard fired synchronously, at a declaration. Same fields, with
   [o_already] in heap WORDS, [o_limit] in MB, [o_adds] the encoding size so far. *)
exception Heap_too_large of overrun

let encoding_size t = t.ladder_clauses + t.direct_values
let word_bytes = Sys.word_size / 8

(* Compared in WORDS, not in megabytes, and mem_guard.ml does the same. Rounding the
   heap down to a whole MB first would make --max-heap-mb=0 -- the smallest budget
   there is, and so the only one a test can cross without declaring a wide domain
   (CLAUDE.md forbids that outright) -- compare 0 with 0 and never fire. A budget that
   cannot be tripped on purpose is a budget nobody has tested.

   WHAT THIS READS, AND WHEN IT IS STALE. Measured on this switch (OCaml 5.1.1,
   NATIVE, 2026-09-23): [Gc.quick_stat ().heap_words] is **0 until the first major
   cycle completes**, and only then starts tracking the shared heap. [Gc.stat] is
   exact but walks the heap, which is not something to do per declaration.

   That is not a hole, and it is why the guard has two halves that look redundant:

   - the [Gc] ALARM runs at the end of a major cycle, which is exactly the moment the
     number is fresh. It is the reliable half.
   - the SYNCHRONOUS check at each declaration is opportunistic: it reads whatever the
     last major cycle left, so on a run small enough that none has finished it reads 0
     -- correctly, because a run with no completed major cycle is holding at most a
     minor heap. It earns its place by being the only check that is guaranteed to run
     BEFORE a particular declaration's ladder, which is what M7-T8 asks for.

   A test therefore forces a major cycle before asserting on the synchronous half.
   Exposed for that, and for no other reason. *)
let heap_words () = (Gc.quick_stat ()).Gc.heap_words
let heap_words_now = heap_words
let words_of_mb mb = mb * 1024 * 1024 / word_bytes
let mb_of_words w = w * word_bytes / 1024 / 1024

(* THE HEAP ESTIMATE BETWEEN TWO MAJOR CYCLES (D-0200).

   The rule: the heap now is estimated as the heap at the last cycle end plus the major
   words allocated since, an upper bound that is tight while the heap grows. [heap_words]
   above is only a snapshot taken at the end of the last major cycle, and a cycle lasts
   longer the larger the heap is. Before D-0200 the budget read that snapshot alone.
   Measured on 2013 proteindesign12 1HZ5 at --max-heap-mb 8192 under the harness's 16 GiB
   `ulimit -v`: the alarms read 2.9 GB at 16 s and 6.6 GB at 27 s, the heap grew by about
   2 GB every 7 s, and the next cycle had not ended when the address space ran out at 14.5
   GB RSS, 63 s in -- "Fatal error: allocation failure during minor GC", the abort M7-T8
   exists to replace. The alarm and the synchronous check both read that snapshot, so
   neither could see past 6.6 GB.

   The words the heap can have gained since the snapshot are bounded by the words
   allocated INTO it since then: promoted by a minor collection, or allocated there
   directly (a large array). [Gc.counters]'s third component counts exactly those, and it
   is live -- [Caml_state]'s counter plus the current slice, no walk -- unlike the heap
   figure. So

     estimate = heap at the last cycle end + major words allocated since

   is an UPPER bound on the heap now (memory swept and reused in between only makes it
   loose), and it is tight while the heap grows, which is the case that kills a run: on
   1HZ5 between the two alarms above, the heap gained 3.65 GB and the major words 3.8 GB.

   The base pair is recorded by the alarm, i.e. at the end of each cycle, and by
   [heap_overrun] after the cycle it forces. Before the first cycle (and in a process that
   never installed the alarm, a test binary) the base is (0, 0) and the estimate is every
   major word ever allocated: looser, still an upper bound. *)
let base_heap = ref 0
let base_major = ref 0.

let live_major_words () =
  let _, _, major = Gc.counters () in
  major

let rebaseline () =
  base_heap := heap_words ();
  base_major := live_major_words ()

let heap_estimate () = !base_heap + int_of_float (live_major_words () -. !base_major)

(* The major words at the end of the last cycle [heap_overrun] forced; see there. *)
let forced_at = ref neg_infinity

(* [Some w] when the heap is past [limit] MB, [w] its size in words; [None] otherwise.

   An estimate past the budget is not yet a refusal, because the estimate is loose on a
   heap that churns: a run with 3 GB live and 6 GB of garbage promoted during one cycle
   would read 9 GB. So the estimate only decides when to LOOK: it forces the current
   major cycle to its end ([Gc.major], seconds on a heap of several GB, and paid only by a
   run near its budget), and the fresh snapshot decides. A run is therefore refused on a
   cycle-end figure, never on the estimate, and the refusal is the alarm's.

   One more cycle is not forced until [limit / 16] major words have been allocated since
   the last forced one. Without that floor, a run whose live heap sits just under its
   budget would force a full cycle every few MB of promotion and spend its time in the
   collector instead of ending. The cost of the floor: such a run can be caught up to a
   sixteenth past its budget, never more (D-0200 §3, a decision taken in autonomous
   mode).

   WHY ONE COLLECTION AND NOT A FULL ONE. OCaml 5 sweeps a cycle's garbage during the NEXT
   cycle, so the figure at the end of the forced cycle still counts what died during it
   -- exactly as the figure the alarm reads at a natural cycle end does. Confirming with
   [Gc.full_major] instead was tried and is worse: it is more lenient than the alarm, so a
   run whose live heap sits just under its budget is never refused and never ends
   either. 2013 proteindesign12 1HZ5 --no-proof spent 680 s at 8.8 GB RSS forcing a
   cycle every [limit / 16] words, at half its speed, where the single-cycle reading
   refuses it at 31 s (D-0200 §3). One cycle keeps the rule the alarm already had: a run
   is refused when the heap at a cycle end is past its budget; the estimate only makes
   that cycle end come sooner. [forcing] keeps the alarm, which the forced cycle wakes,
   from refusing in the middle of [heap_overrun] with no o_what to give. *)
let forcing = ref false

(* WHAT THE BUDGET READS: the LIVE data (`live`, the default since D-0334's rule) or the heap
   at a cycle end (`cycle`, D-0200's reading), under BAGUETTE_HEAP_READ (M21-memory-T6,
   D-0334). Measured on the 37 memory stops of D-0326: 25 stop under `live`, the others
   reach the time limit at 8 to 10 GiB resident, and on the runs that never pass the budget
   the two are the same run, collection for collection.

   The cycle-end heap counts, besides the live data, what died during that cycle and is
   swept only during the next one. D-0334's census of the 37 runs D-0326 saw stopped by
   the budget measured that share at the stop: 0.2 to 1.3 GB of an 8.6 to 9.2 GB reading on
   most of them, and 3.4 to 4.3 GB on four proteindesign runs, whose live data was 4.6 to
   5.4 GB when the budget refused them.

   Under `live` a cycle-end reading past the budget, the one that refuses the run under
   `cycle`, is confirmed by a FULL collection, which sweeps that garbage, and the heap after
   it (an upper bound on the live data, fragmentation included) decides. The forced cycle
   that comes first is `cycle`'s, so a run whose cycle-end heap never passes its budget is
   the same run under both settings, collection for collection: the first implementation
   forced the full collection in place of that cycle, and paid it on runs `cycle` never
   stops (D-0334 section 5). No new bound is needed between two confirmations: the
   estimate [heap_estimate] is rebased on the confirmed heap, so it stays under the budget
   until the major words allocated since pass the room the confirmation found. D-0200's
   floor holds as for the forced cycle: one more confirmation only after [limit / 16] major
   words, so a run whose live data sits just under its budget is caught at most a
   sixteenth past it, and pays a cycle and a full collection per sixteenth of its budget
   allocated. That cost is what D-0200 section 3 measured against a full collection in
   place of the cycle (1HZ5 at half speed), and what D-0334's rule weighs.

   The alarm does not refuse under `live`: the cycle-end figure it reads is the one this
   setting does not trust. The poll ([poll_heap], every tenth of a second of CPU) and the
   declaration check refuse, through [heap_overrun]; D-0308's resident reading still
   guards the address space. *)
let heap_read_live =
  ref
    (match Sys.getenv_opt "BAGUETTE_HEAP_READ" with
    | Some "cycle" -> false
    | None | Some ("" | "live") -> true
    | Some v ->
        Printf.eprintf "BAGUETTE_HEAP_READ: %S is not one of cycle, live.\n%!" v;
        exit 2)

let forced collect =
  forcing := true;
  Fun.protect ~finally:(fun () -> forcing := false) collect;
  rebaseline ();
  forced_at := !base_major

let heap_overrun limit =
  let lim = words_of_mb limit in
  if heap_estimate () <= lim then None
  else if live_major_words () -. !forced_at < float_of_int (lim / 16) then None
  else (
    forced Gc.major;
    if !base_heap <= lim then None
    else if not !heap_read_live then Some !base_heap
    else (
      forced Gc.full_major;
      if !base_heap > lim then Some !base_heap else None))

let narrow_this = function
  | None -> "  No integer variable has been declared yet.\n"
  | Some (x, lo, hi) ->
      Printf.sprintf
        "  Narrow this first: `%s`, declared over %d..%d -- a width of %d, the widest in\n\
        \  this model. The encoding is written out in full, one Boolean per value, so that\n\
        \  width is paid whether or not the search ever visits it (D-0028).\n"
        x lo hi (hi - lo)

let overrun_message o =
  Printf.sprintf
    "baguette: the encoding budget is exhausted, and nothing further was allocated \
     (M7-T8).\n\
    \  Declaring `%s` over %d..%d needs %d more %s, on top of the %d already minted -- a\n\
    \  total of %d, past the budget of %d asked for with --max-encoding-clauses.\n\
     %s  Raise the budget with --max-encoding-clauses=N, or remove it with `none` (which \
     is\n\
    \  the default -- this limit only exists because you asked for it).\n"
    o.o_what o.o_lo o.o_hi o.o_adds o.o_kind o.o_already (o.o_already + o.o_adds)
    o.o_limit (narrow_this o.o_widest)

let heap_message o =
  Printf.sprintf
    "baguette: the heap budget is exhausted, and the run is stopping here (M7-T8).\n\
    \  The OCaml heap has reached %d MB (%d words), past the %d MB asked for with\n\
    \  --max-heap-mb. The encoding built so far is %d clauses and values%s.\n\
     %s  Raise the budget with --max-heap-mb=N, or remove it with `none` (the default). \
     Note\n\
    \  that without a budget this run does not get faster -- it ends in the OCaml \
     runtime's\n\
    \  own `Fatal error: allocation failure`, which cannot be caught and names nothing.\n"
    (mb_of_words o.o_already) o.o_already o.o_limit o.o_adds
    (if o.o_what = "" then "" else Printf.sprintf ", most recently for `%s`" o.o_what)
    (narrow_this o.o_widest)

(* The predictive check. [adds] is what the caller is ABOUT to mint; the subtraction is
   written so that neither side of the comparison can overflow on a width that only
   just fits in an int. *)
(* [blo]/[bhi] rather than [lo]/[hi]: these are the bounds of an ALREADY-DECLARED
   variable being passed to a budget check, not a domain being declared here. The names
   keep scripts/check_test_widths.py's `~lo:`/`~hi:` search off a line that declares
   nothing -- the same convention M7-T1 used, and preferable to a `width-ok` marker,
   which ocamlformat moves off the line it has to sit on. *)
let check_encoding_budget t ~what ~kind ~blo ~bhi ~adds =
  let lo = blo and hi = bhi in
  match t.config.encoding_budget with
  | None -> ()
  | Some limit ->
      let already = encoding_size t in
      if adds > limit - already then
        (* The declaration being refused is itself a candidate for "the one to narrow",
           and on the first declaration it is the only candidate there is: [t.widest] is
           still empty because nothing has been committed. A diagnostic that refuses `a`
           and then says no variable has been declared is true and useless. *)
        let widest =
          match t.widest with
          | Some (_, wlo, whi) when whi - wlo >= hi - lo -> t.widest
          | _ -> Some (what, lo, hi)
        in
        raise
          (Encoding_too_large
             {
               o_what = what;
               o_kind = kind;
               o_lo = lo;
               o_hi = hi;
               o_adds = adds;
               o_already = already;
               o_limit = limit;
               o_widest = widest;
             })

(* The reactive check, at a declaration: synchronous, so unlike the alarm it is
   guaranteed to run before this declaration's ladder is allocated. *)
let check_heap_at t ~what ~blo ~bhi =
  let lo = blo and hi = bhi in
  match !heap_limit_mb with
  | None -> ()
  | Some limit -> (
      match heap_overrun limit with
      | None -> ()
      | Some w ->
          (* The declaration being attempted counts as a candidate for "the one to
             narrow": it has not reached [t.widest] yet, and on the very first
             declaration it is the only thing there is to name. A diagnostic that says
             "no integer variable has been declared yet" while refusing a declaration
             would be technically true and useless. *)
          let widest =
            match t.widest with
            | Some (_, wlo, whi) when whi - wlo >= hi - lo -> t.widest
            | _ -> Some (what, lo, hi)
          in
          raise
            (Heap_too_large
               {
                 o_what = what;
                 o_kind = "MB of OCaml heap";
                 o_lo = lo;
                 o_hi = hi;
                 o_adds = encoding_size t;
                 o_already = w;
                 o_limit = limit;
                 o_widest = widest;
               }))

(* The asynchronous refusal, shared by the alarm and by [poll_heap] (D-0200): the same
   message and the same exit, so a harness cannot tell which of the two caught the run and
   has no reason to. *)
(* What the refusal does after its message. The binary replaces it once the proof's
   header is on the page, so that the heap budget ends the proof with the strongest
   conclusion it has before exiting, as a signal does (M6-T24, D-0225: an interrupted
   run ends its proof); before that point there is nothing to end. It may return (the
   writer is mid-line, and the exit waits for the line): [refusing] then keeps the next
   poll from repeating the message. *)
let resource_exit : (unit -> unit) ref = ref (fun () -> exit exit_resource)
let refusing = ref false

let refuse_heap ~limit w =
  if not !refusing then (
    refusing := true;
    let size, widest =
      match !live with None -> (0, None) | Some t -> (encoding_size t, t.widest)
    in
    !warn_sink
      (heap_message
         {
           o_what = "";
           o_kind = "MB of OCaml heap";
           o_lo = 0;
           o_hi = 0;
           o_adds = size;
           o_already = w;
           o_limit = limit;
           o_widest = widest;
         });
    !resource_exit ())

(* The reactive backstop, as a [Gc] alarm -- mem_guard.ml's shape (M1-T53), in the
   solver rather than in a test binary.

   It EXITS rather than raising, and that is not a shortcut: an alarm runs at the end
   of a major cycle, at whatever point in whatever function the mutator had reached,
   and an exception thrown from there would unwind through code that never agreed to
   handle it -- including the proof writer, mid-line. An unfinished .pbp that ends in a
   truncated rule is worse than no .pbp, so the run stops where it stands, having said
   so. The synchronous check above is the one that raises, because it knows where it
   is.

   Idempotent under repeated firing (the alarm is deleted first), and installing it
   twice is harmless. [None] installs nothing at all, so the default build does not
   even pay for the alarm. *)
let alarm : Gc.alarm option ref = ref None

(* [Some (size, resident)], the address space the process has mapped and the part of it that
   is resident, both in words, from /proc/self/statm (pages of 4 KiB); [None] without /proc. *)
let statm_words () =
  match open_in "/proc/self/statm" with
  | exception Sys_error _ -> None
  | ic -> (
      let l = try input_line ic with End_of_file -> "" in
      close_in_noerr ic;
      match String.split_on_char ' ' l with
      | size :: rss :: _ -> (
          match (int_of_string_opt size, int_of_string_opt rss) with
          | Some size, Some rss ->
              let w = 4096 / word_bytes in
              Some (size * w, rss * w)
          | _ -> None)
      | _ -> None)

let resident_words () = Option.map snd (statm_words ())

(* The resident memory before the model was read (the binary, the runtime, the minor heap):
   [install_heap_guard] records it, and [poll_heap] charges the budget with what came
   after. Without it a small budget would be charged with the process itself: the 8 MB
   budget of test_endtoend.ml's D-0200 lane was refused at 13 MB resident. *)
let resident_offset = ref 0

(* The address-space limit the process runs under (`ulimit -v`), in words, when it has one:
   bin/main.ml reads it once and hands it to [install_heap_guard]. [resident_refuses] is its
   only reader. *)
let address_space_words : int option ref = ref None

let install_heap_guard ?address_space () =
  match !heap_limit_mb with
  | None -> ()
  | Some limit ->
      resident_offset := Option.value (resident_words ()) ~default:0;
      address_space_words := Option.map (fun bytes -> bytes / word_bytes) address_space;
      let check () =
        (* D-0200: the end of a cycle is the moment the snapshot is fresh, so it is also
           the moment the estimate's base is taken. *)
        rebaseline ();
        let w = !base_heap in
        if w > words_of_mb limit && (not !forcing) && not !heap_read_live then (
          (match !alarm with
          | Some a ->
              Gc.delete_alarm a;
              alarm := None
          | None -> ());
          refuse_heap ~limit w)
      in
      if Option.is_none !alarm then alarm := Some (Gc.create_alarm check)

(* The poll for the stretch between two cycle ends that the alarm cannot see (see
   [heap_estimate], D-0200). bin/main.ml calls it from a SIGVTALRM handler, every
   [heap_poll_seconds] of CPU time, installed only when a budget is set.

   A timer and not a count of nodes or propagator runs, because no count bounds the
   allocation between two polls: on 2017 groupsplitter u6g3pref0 the root propagation
   completed 127 runs in 42 s and grew the heap from 4.4 to 9.9 GB, one run short of the
   search's every-128-runs [stop] poll. A tenth of a second of CPU bounds it by what the
   mutator can allocate in that time, a few hundred MB, and costs ten calls a second.

   It ends the run the way the alarm does (message, exit 5), wherever the handler lands,
   and for the alarm's reason: there is no point the signal can wait for that every phase
   reaches. [forcing] makes a tick that lands inside its own forced collection a no-op. *)
let heap_poll_seconds = 0.1

(* THE MEMORY THE PROCESS HOLDS (D-0278, narrowed by D-0308). [heap_overrun] reads the heap
   OCaml counts in use. That is not what the address space holds: OCaml 5.1 keeps the pools a
   sweep frees mapped, and they are not in [heap_words]. On 2017 crosswords 19.05
   (--max-heap-mb 8192 under `ulimit -v` 10 GiB) this poll logged [heap_words] at 7 049 to
   8 060 MB after a forced cycle at 142 s, every reading under the budget and D-0200's
   estimate with it, while the resident memory went 8 191 -> 8 945 MB and the address space
   9 484 -> 10 238 MB, where the run died (`allocation failure during minor GC`, 156 s; main
   the same, D-0277 section 8). No allocation jumped past a poll: what passed the budget was
   memory the heap had freed and kept.

   So the poll also reads /proc/self/statm ([statm_words]) and refuses the run on the
   RESIDENT memory. The rule ([resident_refuses]) has two conditions, and both must hold:

   - the resident memory gained since the guard was installed is past the budget (what the
     process held then, the binary and the runtime, is taken off: [resident_offset]);
   - the address space is within a sixteenth of its limit ([address_space_margin_den]), so
     the death this reading exists to prevent is near. A process with no address-space
     limit has no such death, and the reading never refuses it.

   WHY THE SECOND CONDITION (D-0308). D-0278 refused on the first alone. The memory between
   the heap in use and the resident set is free pools the allocator reuses, so a run past
   its budget in resident memory is not a run about to die, and under the Challenge
   harness (budget 8 GiB, address space 16 GiB) the first condition alone stopped runs that
   had 6 GiB of address space left: in the series D-0306 it ended 50 runs without proof and
   71 with proof that held an incumbent, at 4.9 to 8.2 GB in use, of which D-0266's binary
   had completed 3 and 7 and improved the incumbent of 20 and 17 (peak RSS 8.4 to 13.2 GB,
   none of them dead). With the second condition those runs go on, and a run that does
   climb to its address space is still refused before the runtime aborts, which is what
   crosswords 19.05 needed.

   The margin is a sixteenth of the limit (1 GiB under 16 GiB, 640 MB under 10 GiB): the
   poll runs every tenth of a second of CPU, in which the mutator maps a few hundred MB at
   most, and one allocation larger than that is [Out_of_memory], which bin/main.ml catches.
   The address space also counts what the runtime only reserves (the minor heaps of 128
   domains, an eighth of the limit by bin/main.ml's sizing), which is right: a reservation
   takes address space from the heap exactly as memory in use does.

   Not [top_heap_words]: that is a high-water mark, and a large array allocated and freed
   (given back with munmap) would then refuse every later poll. Not in [heap_overrun], which
   the declaration check calls per declaration (a file read each) and test_proof.ml's
   D-0200 test pins. A change under --max-heap-mb only, no default (D-0065). A system
   without /proc reads nothing here. *)
let address_space_margin_den = 16

(* The decision alone, on numbers, so that test_proof.ml can pin it: all in words, [limit]
   the budget, [resident] already net of [resident_offset], [size] the mapped address space
   and [cap] its limit. *)
let resident_refuses ~limit ~resident ~size ~cap =
  match cap with
  | None -> false
  | Some cap -> resident > limit && size > cap - (cap / address_space_margin_den)

let poll_heap () =
  match !heap_limit_mb with
  | None -> ()
  | Some _ when !forcing -> ()
  | Some limit -> (
      match heap_overrun limit with
      | Some w -> refuse_heap ~limit w
      | None -> (
          match statm_words () with
          | Some (size, r)
            when resident_refuses ~limit:(words_of_mb limit)
                   ~resident:(r - !resident_offset) ~size ~cap:!address_space_words ->
              let r = r - !resident_offset in
              if not !refusing then
                !warn_sink
                  (Printf.sprintf
                     "baguette: the process holds %d MB more resident than at its start, \
                      past the heap budget, and its address space (%d MB) is within a \
                      sixteenth of its limit; the heap in use is %d MB, the rest is \
                      memory the collector freed and keeps mapped (D-0278, D-0308).\n"
                     (mb_of_words r) (mb_of_words size)
                     (mb_of_words (heap_words ())));
              refuse_heap ~limit r
          | _ -> ()))

(* What an [Out_of_memory] that reached bin/main.ml's top level says (D-0200): a single
   allocation the runtime could not map, typically one large array, which no reading of
   the heap can see coming. Same exit as the budget, because it is the same bucket -- the
   machine ran out, the model is not wrong and neither is the solver. *)
let out_of_memory_message () =
  let encoding =
    match !live with
    | None -> ""
    | Some t -> Printf.sprintf ", the encoding %d clauses and values" (encoding_size t)
  in
  let budget =
    match !heap_limit_mb with
    | None ->
        "  No budget was set. --max-heap-mb=N sets one, and stops a run at it before this.\n"
    | Some l ->
        Printf.sprintf
          "  The address space ran out before the %d MB asked for with --max-heap-mb was\n\
          \  reached: lower it, or raise `ulimit -v`.\n"
          l
  in
  Printf.sprintf
    "baguette: out of memory: an allocation failed (Out_of_memory), and the run is \
     stopping\n\
    \  here (M7-T8, D-0200). The OCaml heap was %d MB at the last major cycle%s.\n\
     %s"
    (mb_of_words (heap_words ()))
    encoding budget

(* ---------------------------------------------------------------------------
   THE ESTIMATE BEFORE THE ALLOCATION (M22-review-bugs, D-0263)
   ---------------------------------------------------------------------------

   The two guards above see the heap as it IS. Neither sees what a declaration is about to
   cost, and on a wide model the cost arrives in one structure, too fast for the reactive
   guard and too large for any budget: the fuzz lane's `wide` stream (D-0258) found 109 of
   2 000 default runs killed by the runtime's `Fatal error: allocation failure` under
   `ulimit -v 4000000`, an all_different over two variables of widths 2^21 and 2^24
   among them. So the two structures that are PROPORTIONAL TO A DECLARED WIDTH, and that
   the front end can size before it allocates them, are reserved first:

   - a DIRECT encoding ([request_direct]: all_different, element's index, inverse): the
     value's three channelling lines, its three table entries, and the live proof ids;
   - the CASE SPLIT of int_times and int_div (lib/flatzinc/arith_aux.ml, in the parse,
     before its ladder of Booleans is created): per value of the case variable, one
     Boolean (model, store and encoding), its two definition rows and their instance,
     and up to four guarded rows with theirs;
   - the PER-VALUE shape of array_int_maximum/minimum (lib/core/prop/maxmin.ml, before
     its array): one clause and its explanation per threshold, over an order-encoded
     scope (a bits scope takes the selector shape and has none).

   THE RULE. [reserve] adds a LOWER bound of the item's live heap to a running total, and
   refuses (raises [Will_not_fit], exit 5) when the total exceeds the memory this run can
   have ([available]). The coefficients are measured live words (after a full major
   collection) per unit, D-0263 section 2, and TAKEN BELOW the smallest measured shape:

                                   the binary     in-process    reserved
     direct value, proof written      61 to 75      35            30
     direct value, --no-proof         13 to 24      36            10
     case of int_times / int_div     411 to 775    435 to 466    300
     threshold of maximum/minimum     34 to 56      (measured)    20

   (the binary: bin/main.exe at widths 2^8 to 2^16, read after [proofopen]; in-process:
   test_endtoend.ml's lower-bound test, which builds what [proofopen] builds at widths 200
   and 999 and measures less with the proof and more without, for reasons not chased),

   so the total is below what the run will hold live. A run refused here is one whose live
   heap would have passed [available]: the budget's alarm would have refused it later, or,
   without a budget, the address space would have run out. NO RUN THAT COULD FINISH IS
   REFUSED, and that is why this is on by default, where M7-T8's budgets are not (D-0065:
   a figure a machine chose is not a property of the solver). [available] is not a figure
   this solver chooses; it is the smallest of what the run was GIVEN: --max-heap-mb when
   set, the address space (`ulimit -v`, RLIMIT_AS), and the machine's memory plus swap. A
   process cannot hold a heap larger than any of the three.

   WHAT IT DOES NOT SEE, and does not claim to: every other structure (the rows, the
   propagators, the trail, the search), which is why it is a lower bound; a row over an
   order-encoded variable, whose text is width-proportional but streamed to disk; and the
   coefficients drifting below a future representation's cost, which test_compile.ml's
   [test_d0263_estimate_is_a_lower_bound] checks by measuring the live words of both
   items again. The total is process-wide and never reset: the binary reads one model,
   and a test binary's small models add a few thousand words each. *)

let words_per_direct_value ~proof = if proof then 30 else 10
let words_per_arith_case = 300
let words_per_maxmin_value = 20
let reserved_words = ref 0

type fit = {
  f_what : string; (* the variable, as the model names it *)
  f_why : string; (* "a direct encoding (all_different, element or inverse)" ... *)
  f_where : string; (* a source position, or "" *)
  f_lo : int;
  f_hi : int;
  f_units : int;
  f_per_unit : int; (* words *)
  f_total : int; (* words reserved, this item included *)
  f_avail : int; (* bytes *)
  f_from : string; (* where [f_avail] comes from *)
}

exception Will_not_fit of fit

(* The soft RLIMIT_AS, from /proc/self/limits ("Max address space  <soft> <hard> bytes"),
   and MemTotal + SwapTotal from /proc/meminfo, in bytes. Read once: neither changes under
   a running process. A system without /proc (the laptop's macOS) has neither, and then
   only --max-heap-mb bounds the estimate. *)
let read_lines path =
  match open_in path with
  | exception Sys_error _ -> []
  | ic ->
      let rec go acc =
        match input_line ic with
        | l -> go (l :: acc)
        | exception End_of_file ->
            close_in ic;
            List.rev acc
      in
      go []

let words_of line = List.filter (fun w -> w <> "") (String.split_on_char ' ' line)

let address_space () =
  List.find_map
    (fun l ->
      if String.starts_with ~prefix:"Max address space" l then
        match words_of l with
        | _ :: _ :: _ :: soft :: _ -> int_of_string_opt soft
        | _ -> None
      else None)
    (read_lines "/proc/self/limits")

let machine_memory () =
  let kb key =
    List.find_map
      (fun l ->
        if String.starts_with ~prefix:(key ^ ":") l then
          match words_of l with _ :: n :: _ -> int_of_string_opt n | _ -> None
        else None)
      (read_lines "/proc/meminfo")
  in
  match (kb "MemTotal", kb "SwapTotal") with
  | Some m, s -> Some ((m + Option.value s ~default:0) * 1024)
  | None, _ -> None

let given = lazy (address_space (), machine_memory ())

(* The smallest of what the run was given, in bytes, and where it comes from. Named only
   when a refusal prints it: [reserve] runs once per arithmetic constraint and per direct
   encoding, and a [Printf] per call was measurable on handball12 (D-0263 section 5). *)
type source = Budget of int | Address_space of int | Machine of int

let bytes_of = function Budget mb -> mb * 1024 * 1024 | Address_space b | Machine b -> b

let source_name = function
  | Budget mb -> Printf.sprintf "the --max-heap-mb budget of %d MB" mb
  | Address_space b ->
      Printf.sprintf "this process's address space (ulimit -v), %d MB" (b / 1048576)
  | Machine b -> Printf.sprintf "this machine's memory and swap, %d MB" (b / 1048576)

let available () =
  let as_, mem = Lazy.force given in
  let smaller a b =
    match (a, b) with
    | None, x | x, None -> x
    | Some x, Some y -> if bytes_of y < bytes_of x then Some y else Some x
  in
  smaller
    (smaller
       (Option.map (fun mb -> Budget mb) !heap_limit_mb)
       (Option.map (fun b -> Address_space b) as_))
    (Option.map (fun b -> Machine b) mem)

let reserve ~what ~why ?(where = fun () -> "") ~blo ~bhi ~units ~per_unit () =
  (* Saturating: a width near 2^62 times 300 words is "more than any machine", not a
     negative number. *)
  let words = if units > max_int / per_unit then max_int else units * per_unit in
  reserved_words :=
    if words > max_int - !reserved_words then max_int else !reserved_words + words;
  match available () with
  | Some src when !reserved_words > bytes_of src / word_bytes ->
      raise
        (Will_not_fit
           {
             f_what = what;
             f_why = why;
             f_where = where ();
             f_lo = blo;
             f_hi = bhi;
             f_units = units;
             f_per_unit = per_unit;
             f_total = !reserved_words;
             f_avail = bytes_of src;
             f_from = source_name src;
           })
  | _ -> ()

(* ONE ROW over a wide ORDER-encoded variable (M22-review-bugs, D-0278), the shape D-0263's
   section 6 left out. The order encoding spells such a row with one literal per value,
   and the row is built IN FULL, as a list, before it is streamed to the .opb: per
   literal a cons cell, a (coefficient, literal) pair, the literal's record and its
   [Ge] block, 12 words (and the three steps of [expand_int_lin_le] for a row that names a
   variable twice build two more lists on the way). An all_different that
   keeps a 2^24-wide variable on the order encoding writes such rows for a disequality, a
   maximum or the objective, and the fuzz lane's `wide` stream found two default runs and
   one under BAGUETTE_ARITH_SPLIT=bits killed by the runtime at `ulimit -v 4000000` (exit
   134) instead of refused.

   THE RULE is [reserve]'s, for a TRANSIENT item: before the row's literals exist, a LOWER
   bound of its words, [words_per_row_literal] per literal (the 12 counted above, which
   is what the finished list holds; test_endtoend.ml measures a built row's reachable
   words against it, in both paths and for [linear_terms_int_lin_le]), plus what an
   earlier row still alive holds ([row_held]), is added to what is reserved, and the run is
   refused (exit 5, [Will_not_fit]) when the sum exceeds [available]. The row is not
   added to the running total: it is garbage once written. The objective line, which is
   held until the .opb's header is written, IS reserved ([reserve_objective]). Rows under
   [row_check_floor] literals are not checked (a few MB, and the check would cost a call
   per wide block on every model); the bound stays a lower bound.

   WHAT IT DOES NOT CATCH (D-0278 section 6). The finished list is not the whole peak: the
   row's rendered text, the garbage of a row just written and the collector's headroom
   come on top, and on the three fuzz models the run dies at `ulimit -v 4000000` with a
   counted lower bound of 1.3 to 2.1 GB, below the 3.9 GB it has. A bound that refused
   them would not be a lower bound. Streaming a row's literals without the list (lazy
   order literals, M18-coverage-T9) removes the peak itself. *)
let words_per_row_literal = 12
let row_check_floor = ref (1 lsl 16)

(* Words of rows already built and still alive while the next one is built: the first
   row of [expand_int_lin_ne]'s pair while the second is. *)
let row_held = ref 0

let check_row ~what ~blo ~bhi ~units ~per_unit =
  if units >= !row_check_floor then
    let words = if units > max_int / per_unit then max_int else units * per_unit in
    let words = if words > max_int - !row_held then max_int else words + !row_held in
    match available () with
    | Some src
      when words > (bytes_of src / word_bytes) - !reserved_words
           || words > max_int - !reserved_words ->
        raise
          (Will_not_fit
             {
               f_what = what;
               f_why =
                 "one row over it on the order encoding (one literal per value, built \
                  before it is written, D-0278)";
               f_where = "";
               f_lo = blo;
               f_hi = bhi;
               f_units = units;
               f_per_unit = per_unit;
               f_total =
                 (if words > max_int - !reserved_words then max_int
                  else !reserved_words + words);
               f_avail = bytes_of src;
               f_from = source_name src;
             })
    | _ -> ()

(* D-0278: the objective line is one literal per value of an order-encoded objective
   and, unlike a row, it is HELD until the .opb's header is written ([write_opb]), so its
   lower bound is RESERVED (added to the running total) before it is built, at a row's
   [words_per_row_literal]. A bits objective is [n] literals and reserves nothing worth
   the name. Called by [Compile] when the line will be built (not under `--no-proof`). *)
let reserve_objective t x =
  let v = find t x in
  match v.repr with
  | Order ->
      reserve ~what:x ~why:"the objective line over it (one literal per value, D-0278)"
        ~blo:v.lo ~bhi:v.hi
        ~units:(max 0 (v.hi - v.lo))
        ~per_unit:words_per_row_literal ()
  | Bits _ -> ()

let fit_message f =
  let mb w =
    if w > max_int / word_bytes then max_int / 1048576 else w * word_bytes / 1048576
  in
  Printf.sprintf
    "baguette: this model's encoding cannot fit in the memory this run has, and it is \
     refused before it is allocated (D-0263).\n\
    \  `%s`%s, declared over %d..%d, needs %s: %d values at %d words each at least, %d MB.\n\
    \  With what was reserved before it, the encoding needs at least %d MB, past %s.\n\
    \  The estimate is a LOWER bound of the live heap (D-0263 measured each figure; the \
     run would hold more),\n\
    \  so this run could not have finished within that: the heap budget or the OCaml \
     runtime's\n\
    \  `Fatal error: allocation failure` would have ended it later. Narrow the declared \
     domain,\n\
    \  or give the run more memory.\n"
    f.f_what
    (if f.f_where = "" then "" else " (" ^ f.f_where ^ ")")
    f.f_lo f.f_hi f.f_why f.f_units f.f_per_unit
    (mb
       (if f.f_units > max_int / f.f_per_unit then max_int else f.f_units * f.f_per_unit))
    (mb f.f_total) f.f_from

(* The two budgets of the resource guard (M7-T8) join the four settings above, through
   the SAME entry point rather than a second
   one bin/main.ml would have to remember to call. A budget nobody reads is a budget
   nobody has. *)
let limits_from_env config =
  let config = limits_from_env config in
  let get name v =
    match Sys.getenv_opt name with None -> v | Some s -> limit_of_string ~what:name s
  in
  heap_limit_mb := get "BAGUETTE_MAX_HEAP_MB" !heap_limit_mb;
  {
    config with
    encoding_budget = get "BAGUETTE_MAX_ENCODING_CLAUSES" config.encoding_budget;
  }

let current_heap_limit_mb () = !heap_limit_mb
let encoding_budget_string config = limit_string config.encoding_budget
let heap_limit_string () = limit_string !heap_limit_mb

(* The warning that replaced the width refusal (M7-T1).

   Written for a reader who has never heard of D-0028, because that reader is exactly
   the one this fires for: someone who handed baguette a real model and has no idea
   why it is now writing a gigabyte. It therefore says what the encoding IS, what the
   number MEANS, and what to do -- not just a count. Under 200 words, on stderr, once
   per offending declaration. *)
let warn_wide_declaration x ~lo ~hi ~clauses =
  let msg =
    Printf.sprintf
      "baguette: warning: variable `%s` is declared over %d..%d, a width of %d.\n\
      \  Baguette proves what it computes, and it does that by giving every integer\n\
      \  variable a Boolean \"order encoding\": one Boolean per value, meaning `x >= v`,\n\
      \  written out in full before any constraint is posted. So a declared width of w\n\
      \  costs w-1 clauses -- %d of them for this one variable -- and every proof step\n\
      \  that has to cancel this variable out is that many terms long. The proof file\n\
      \  grows with the DECLARED domain, not with how hard the problem is.\n\
      \  Baguette will encode it. It may still produce a proof too large to store or\n\
      \  for veripb to check. If that matters: narrow the declared domain, or rescale\n\
      \  the model. To refuse such a model outright instead of warning, set\n\
      \  --max-order-width=%d (or BAGUETTE_MAX_ORDER_WIDTH=%d). To silence this,\n\
      \  --width-warn=none (or BAGUETTE_WIDTH_WARN=none).\n"
      x lo hi (hi - lo) clauses max_order_width max_order_width
  in
  !warn_sink msg

(* THE HOLE CLAUSE (M7-T11, D-0072), and the direction of it is the whole soundness
   argument, so it is stated here rather than left to be re-derived.

   The ladder's convention, PROOF-FORMAT section 3 and the loop at the bottom of
   [mint_order]: [x_ge_v] means `x >= v`, it exists for lo < v <= hi, and the rung written
   for each lo < v < hi is

     1 ~x_ge_(v+1) 1 x_ge_v >= 1        i.e.  x >= v+1  ->  x >= v      (DOWNWARD)

   `x = h` is therefore the conjunction  x >= h  AND  NOT x >= h+1. To make it
   unsatisfiable in the .opb, and nothing else with it, forbid exactly that pair:

     1 ~x_ge_h 1 x_ge_(h+1) >= 1        i.e.  x >= h  ->  x >= h+1      (UPWARD)

   The two are the same shape and OPPOSITE polarity, which is the trap M7-T11's roadmap
   row warns about: writing the ladder's direction here would say `x >= h+1 -> x >= h`,
   which is already implied and forbids nothing, leaving the .opb a relaxation of the
   declared domain and every refutation against it worthless.

   Each hole clause removes exactly one assignment of x and touches no other variable,
   so the .opb's solution set over x is precisely the declared value set: the hull is
   untouched at both ends because a hole is required to be strictly interior (a value
   removed at a bound is not a hole, it is a narrower hull, and [Compile] takes the
   hull to be min..max of the value set).

   Cost: one clause per hole, and since a hole must be strictly inside (lo, hi) there
   are at most hi - lo - 1 of them -- the same count as the ladder itself. So a set
   domain costs at most twice its hull's ladder and never a different order of
   magnitude, which is why holes are BUDGETED (counted into [ladder_clauses], and so
   into the resource guard's predictive budget, M7-T8) rather than separately refused. *)

(* Is [x] already declared exactly so? [false] when the name is new;
   [true] when it was declared with the same bounds, the same holes ([holes] sorted and
   deduplicated, as the declaration keeps them) and the same representation, which makes
   the redeclaration a no-op; and [Redeclared] naming what differs otherwise. Before
   M22-review-T5 (a review that fixed three latent defects here) only the bounds were
   compared, so [declare_int_with_holes] after
   [declare_int] silently dropped the holes, and an order declaration of a bits variable
   kept the bits; the no-op was signalled by [raise Exit] under a wrapper that would also
   have swallowed an [Exit] from any callee. *)
let already_declared t x ~lo ~hi ~holes ~bits =
  match Names.find_opt t.ints x with
  | None -> false
  | Some v ->
      let differ what before after =
        raise (Redeclared (x, Printf.sprintf "%s %s, then %s" what before after))
      in
      let ints l = "{" ^ String.concat "," (List.map string_of_int l) ^ "}" in
      let repr_name b = if b then "bits" else "order" in
      if v.lo <> lo || v.hi <> hi then
        differ "bounds"
          (Printf.sprintf "%d..%d" v.lo v.hi)
          (Printf.sprintf "%d..%d" lo hi);
      let v_bits = match v.repr with Bits _ -> true | Order -> false in
      if v_bits <> bits then differ "representation" (repr_name v_bits) (repr_name bits);
      let v_holes =
        List.sort Stdlib.compare (IMap.fold (fun h _ acc -> h :: acc) v.hole_rows [])
      in
      if v_holes <> holes then differ "holes" (ints v_holes) (ints holes);
      true

(* The order declaration of a NEW name, [holes] sorted and deduplicated, after
   [declare_int_gen]'s checks. *)
let mint_order t x ~holes ~lo ~hi =
  (* [order_width_exceeds] has established that hi - lo is representable. *)
  let width = hi - lo in
  let ladder = if width >= 1 then width - 1 else 0 in
  (* [holes] are validated before anything is minted so a bad hole leaves [t]
     untouched, exactly as a refused width does. *)
  List.iter (fun h -> if h <= lo || h >= hi then raise (Hole_out_of_range (x, h))) holes;
  let n_holes = List.length holes in
  (* Hole rows ARE order-ladder rows: same literals, same shape, minted by this same
     function, and they must be counted against M7-T8's budget for the reason D-0071
     gives -- an allocation path the budget cannot see is the thing that budget exists
     to prevent. [clauses] is what this declaration adds to the .opb. *)
  let clauses = ladder + n_holes in
  (* M7-T8. Both guards, BEFORE the ladder loop and before [t] is touched, so an
     overrun leaves the encoding exactly as it was -- the property M1-T54 gave the
     width refusal, kept here for the same reason: the caller can name the variable
     and nothing has to be unwound. Off unless asked for. *)
  check_encoding_budget t ~what:x ~kind:"order-ladder clauses" ~blo:lo ~bhi:hi
    ~adds:clauses;
  check_heap_at t ~what:x ~blo:lo ~bhi:hi;
  t.ladder_clauses <- t.ladder_clauses + clauses;
  (match t.widest with
  | Some (_, wlo, whi) when whi - wlo >= width -> ()
  | _ -> t.widest <- Some (x, lo, hi));
  (match t.config.width_warn_threshold with
  | Some n when width_exceeds ~lo ~hi n -> warn_wide_declaration x ~lo ~hi ~clauses:ladder
  | _ -> ());
  let v =
    {
      name = x;
      lo;
      hi;
      ladder_base = t.n + 1;
      hole_rows = IMap.empty;
      direct = None;
      repr = Order;
      atoms = IMap.empty;
      bound_lines = None;
    }
  in
  Names.replace t.ints x v;
  Names.replace t.taken (Lit.sanitize x) ();
  t.decl_rev <- x :: t.decl_rev;
  (* Under `--e2e`: the atoms, halves and ladder of x are written to the end-to-end
     prefix before its rungs are committed, so each rung's pin follows its @L. *)
  (match t.e2e with
  | Some e -> E2e.declare e x ~holes ~lo ~hi ~lit:(fun w -> Lit.to_string (Lit.ge x w))
  | None -> ());
  (* The header's accounting for the whole ladder and its holes, once (M7-T27 (b), see
     [Occurs] above): the names x_ge_(lo+1) .. x_ge_hi, and the owner's renaming, and
     only if a row is actually committed, which is when the ladder has a rung (a hole
     is strictly interior, so it implies one). *)
  if ladder >= 1 then (
    Occurs.add_range t.occurs x (lo + 1) hi;
    note_renamed t x);
  (* docs/PROOF-FORMAT.md section 3: for each lo < v < hi,
        1 ~x_ge_(v+1) 1 x_ge_v >= 1        i.e.  x >= v+1 -> x >= v.
     [commit], not [add_constraint]: the rung's id is [ladder_base + (value - lo - 1)]
     by construction of this loop, and its names were accounted above. *)
  (match t.sink with
  | Discard ->
      (* Under [Discard_rows] (`--no-proof`) no rung is ever read back, so the loop
         below, which would build [ladder] clauses only to drop them at
         [commit], is replaced by its count. The ids are arithmetic -- a rung's is
         [ladder_base + (value - lo - 1)] by construction -- so nothing that cites one
         can tell the difference, and the hole rows below still go through [commit] and
         land exactly where the loop would have left them. The rule kept is D-0126's
         rule 1: every model row's id is minted by the same counter in both modes, so a
         run without the proof carries the ids a proved run would (M9-no-proof-T2).
         This and [count_discarded_row]'s linear rows are the places the encoding half
         is skipped rather than discarded; everything else counts by committing. *)
      t.n <- t.n + ladder;
      assert (t.n = v.ladder_base + ladder - 1)
  | Retain _ | Stream _ | Written ->
      (* D-0290: only for a variable that has rows here, so a Boolean (no rung) and a
         width-1 variable get none. *)
      if clauses >= 1 then note t (fun () -> order_note x ~lo ~hi);
      for value = lo + 1 to hi - 1 do
        let c = Opb.clause [ Lit.negate (Lit.ge x (value + 1)); Lit.ge x value ] in
        let id = commit t c in
        assert (id = v.ladder_base + (value - lo - 1))
      done);
  (* The hole rows, after the whole ladder, in ascending order. See the comment above
     this function for why the polarity is the ladder's mirror and not its copy. *)
  List.iter
    (fun h ->
      let c = Opb.clause [ Lit.negate (Lit.ge x h); Lit.ge x (h + 1) ] in
      v.hole_rows <- IMap.add h (commit t c) v.hole_rows)
    holes

let declare_int_gen t x ~holes ~lo ~hi =
  if lo > hi then raise (Empty_domain x);
  (* Before the Hashtbl and before the ladder: a refused declaration leaves no trace
     in [t] and costs no allocation (M1-T54), still true of the two refusals that
     survive M7-T1 -- a width that is not representable, and a limit someone asked for. *)
  if order_width_exceeds t.config ~lo ~hi then raise (Width_too_large (x, lo, hi));
  (* Sorted and deduplicated so the .opb is byte-identical whatever order the caller
     produced the holes in (the determinism gate), and so a redeclaration compares them
     as a set. *)
  let holes = List.sort_uniq Stdlib.compare holes in
  if not (already_declared t x ~lo ~hi ~holes ~bits:false) then
    mint_order t x ~holes ~lo ~hi

(* The hull-only declaration, which is every caller but a FlatZinc set domain. Kept as
   its own name rather than an optional [?holes] argument because an optional labelled
   parameter with no positional parameter after it cannot be erased, so the whole tree
   of existing call sites would have needed a trailing [()]. *)
let declare_int t x ~lo ~hi = declare_int_gen t x ~holes:[] ~lo ~hi

(* [var {1,3,5}: x]: the hull lo..hi plus the values strictly inside it that the
   declaration excludes. M7-T11. *)
let declare_int_with_holes t x ~holes ~lo ~hi = declare_int_gen t x ~holes ~lo ~hi

(* A FlatZinc [var bool] is the order encoding on [0, 1]: one variable, b_ge_1. *)
let declare_bool t x = declare_int t x ~lo:0 ~hi:1

(* ---------------------------------------------------------------------------
   The BITS encoding of one variable (M8-bits-encoding-T2; D-0130 section 4, D-0132)
   ---------------------------------------------------------------------------

   For [x] declared over [lo, hi] with width [hi - lo >= 2] and [n = bit_length width]
   (the least n with 2^n > width):

     x_bit_i   for 0 <= i < n          bit i of (x - lo)
     @lb_x     +1 x_bit_0 +2 x_bit_1 ... +2^(n-1) x_bit_(n-1) >= 0              x >= lo
     @ub_x     -1 x_bit_0 -2 x_bit_1 ... -2^(n-1) x_bit_(n-1) >= -(hi - lo)     x <= hi

   The bits are the OFFSET from [lo], unsigned: the order expansion counts from the
   declared lower bound too (`x = lo + Σ [x >= v]`, the declared-bound currency of D-0010,
   in which a bound fact is a chain of order literals from the declared bound), and
   [linear_terms_int_lin_le] folds [a * lo] into the constant for both shapes, so
   a negative [lo] is in a row's constant and there is no sign bit. Both bound rows are
   always posted, even where one is trivially true (`@lb` always is; `@ub` is when
   [width = 2^n - 1]), so that a derivation weakens a bits term in either direction by
   ONE citation whatever the width. No ladder, no hole rows, no `x_ge_v` in the .opb at
   all: an atom `[x >= v]` is a proof-level object, minted by [ensure_atom].

   The caller decides eligibility. WIDTH is [wants_bits]; SCOPE is [Compile]'s (D-0130
   section 3.4): a variable mentioned by any row that names its order literals per value
   cannot be on bits, because the .opb is closed before the first proof line (I-X5) and a
   `red` whose atom already occurs in a model row has a goal the fresh-atom witness does
   not discharge. This function checks only what it can see: width >= 2 and no holes. *)
let bit_length width =
  let rec go n = if 1 lsl n > width then n else go (n + 1) in
  go 1

(* The weighted bit literals of [x]: (2^i, x_bit_i) for 0 <= i < n. *)
let bit_terms x n = List.init n (fun i -> (1 lsl i, Lit.bit x i))

(* The bits declaration of a NEW name, after [declare_int_bits]'s checks. *)
let mint_bits t x ~lo ~hi =
  let width = hi - lo in
  let n = bit_length width in
  check_encoding_budget t ~what:x ~kind:"bits bound rows" ~blo:lo ~bhi:hi ~adds:2;
  check_heap_at t ~what:x ~blo:lo ~bhi:hi;
  (match t.widest with
  | Some (_, wlo, whi) when whi - wlo >= width -> ()
  | _ -> t.widest <- Some (x, lo, hi));
  Occurs.add_bit_range t.occurs x 0 (n - 1);
  note_renamed t x;
  let terms = bit_terms x n in
  (* Under `--e2e`: the bits' definitions from cake's and the halves of B = lo + S go to
     the prefix before the two bound rows are committed, so each row's pin follows its
     @BL / @BU (the bits arm of the end-to-end chain, M14-e2e-verification-T7, D-0196). *)
  (match t.e2e with
  | Some e -> E2e.declare_bits e x ~lo ~hi ~n ~bit:(fun i -> Lit.to_string (Lit.bit x i))
  | None -> ());
  note t (fun () -> bits_note x ~lo ~hi ~n);
  let lb_row = commit t (Opb.ge terms 0) in
  let ub_row = commit t (Opb.le terms width) in
  assert (ub_row = lb_row + 1);
  t.bits_vars <- t.bits_vars + 1;
  t.bits_rows <- t.bits_rows + 2;
  let v =
    {
      name = x;
      lo;
      hi;
      ladder_base = lb_row;
      hole_rows = IMap.empty;
      direct = None;
      repr = Bits { n; lb_row; ub_row };
      atoms = IMap.empty;
      bound_lines = None;
    }
  in
  Names.replace t.ints x v;
  Names.replace t.taken (Lit.sanitize x) ();
  t.decl_rev <- x :: t.decl_rev

let declare_int_bits t x ~lo ~hi =
  if lo > hi then raise (Empty_domain x);
  (match width_opt ~lo ~hi with
  | None -> raise (Width_too_large (x, lo, hi))
  | Some w when w < 2 ->
      invalid_arg
        (Printf.sprintf
           "Encoding.declare_int_bits: `%s` has width %d; width 0 and 1 stay on the \
            order encoding by rule (D-0130 section 3.4) and the caller should not have \
            asked"
           x w)
  | Some _ -> ());
  if not (already_declared t x ~lo ~hi ~holes:[] ~bits:true) then mint_bits t x ~lo ~hi

let is_bits t x = match (find t x).repr with Bits _ -> true | Order -> false
let n_bits_vars t = t.bits_vars

(* The bit count of a bits variable; [None] for an order one. *)
let bits_n t x = match (find t x).repr with Bits { n; _ } -> Some n | Order -> None

(* The id of the hole clause  x >= h -> x >= h+1,  if [h] was declared a hole. *)
let hole_id t x h = IMap.find_opt h (find t x).hole_rows

(* x >= value *)
let ge t x value =
  let v = find t x in
  if value <= v.lo then Holds else if value > v.hi then Fails else Cond (Lit.ge x value)

(* x <= value *)
let le t x value =
  let v = find t x in
  if value >= v.hi then Holds else if value < v.lo then Fails else Cond (Lit.le x value)

let gt t x value = ge t x (value + 1)
let lt t x value = le t x (value - 1)

(* The id of the consistency constraint  x >= v+1 -> x >= v. *)
let consistency_id t x value =
  let v = find t x in
  match v.repr with
  | Bits _ -> None (* no ladder: the chain is minted on demand, [ensure_atom] *)
  | Order ->
      if v.lo < value && value < v.hi then Some (v.ladder_base + (value - v.lo - 1))
      else None

(* [consistency_id] for ONE variable, with the variable looked up ONCE: the function
   returned answers [consistency_id t x v] for every [v] without a name lookup. Added
   with all_different's pigeonhole work (M7-T33, D-0156).

   [consistency_id] finds [x] by name on every call -- a string hash and a bucket walk
   ([find]) to answer an arithmetic question, since the rungs are an arithmetic
   progression (see [ivar]'s [ladder_base]). A caller that cites a whole chain of rungs
   of one variable paid that lookup per rung: lib/core/prop/alldiff.ml's [excl] cites
   O(width) rungs per excluded value, and the lookups were 12.4 % of
   2011_cyclic-rcpsp_easy_6's proof mode (D-0145 section 5, the profile of the
   proof-writing pass). The function returned here answers exactly what
   [consistency_id t x] answers, value for value, from the record [find] returned when
   it was built; that record never changes once [x] is declared (a redeclaration with
   other bounds raises [Redeclared], and the fields read here are immutable), so the
   answer cannot drift from [consistency_id]'s. Raises [Undeclared] when built, as
   [consistency_id] does when called. *)
let consistency_ids t x =
  let v = find t x in
  match v.repr with
  | Bits _ -> fun _ -> None
  | Order ->
      let lo = v.lo and hi = v.hi and base = v.ladder_base in
      fun value ->
        if lo < value && value < hi then Some (base + (value - lo - 1)) else None

(* ---------------------------------------------------------------------------
   Direct encoding, introduced lazily with [red]
   --------------------------------------------------------------------------- *)

let has_direct t x = Option.is_some (find t x).direct

(* x = value, once the direct encoding exists. *)
let eq t x value =
  let v = find t x in
  if value < v.lo || value > v.hi then Fails
  else if v.lo = v.hi then Holds
  else if Option.is_none v.direct then raise (No_direct_encoding x)
  else Cond (Lit.eq x value)

let ne t x value =
  match eq t x value with
  | Holds -> Fails
  | Fails -> Holds
  | Cond l -> Cond (Lit.negate l)

(* x_eq_v  <->  x_ge_v /\ ~x_ge_(v+1),  with the constant halves dropped.

   Order matters. The two [~x_eq_v -> ...] halves go in first, under the witness
   x_eq_v -> 0, which satisfies them and every earlier constraint mentioning the
   fresh variable. The [... -> x_eq_v] half goes in last, under x_eq_v -> 1: its
   own negation supplies the units that discharge the goals the earlier two raise.
   Reversing this order makes VeriPB reject the definition. *)
let ensure_direct t w x =
  let v = find t x in
  (match v.repr with
  | Bits _ ->
      (* A guard, not a path: every family that asks for the direct encoding holds its
         scope back from bits (D-0130 section 3.4), so a bits variable never reaches here
         from [Compile]. Channelling `x_eq_v` to two on-demand atoms is D-0130 section 14's
         question 6 and is not designed. *)
      invalid_arg
        (Printf.sprintf
           "Encoding.ensure_direct: `%s` is on the bits encoding, which has no direct \
            encoding (D-0130 section 3.4; its scope should have held it back)"
           x)
  | Order -> ());
  match v.direct with
  | Some d -> d
  | None ->
      let size = v.hi - v.lo + 1 in
      check_direct_size t.config x size;
      (* M7-T8, the same pair, before the [red] loop that materialises the values. *)
      check_encoding_budget t ~what:x ~kind:"direct-encoding values" ~blo:v.lo ~bhi:v.hi
        ~adds:size;
      check_heap_at t ~what:x ~blo:v.lo ~bhi:v.hi;
      t.direct_values <- t.direct_values + size;
      let d =
        {
          d_lo = Dtbl.create v.lo v.hi;
          d_hi = Dtbl.create v.lo v.hi;
          d_fwd = Dtbl.create v.lo v.hi;
        }
      in
      Writer.comment w "direct encoding of %s over [%d, %d]" x v.lo v.hi;
      let z value = Lit.Eq (x, value) in
      for value = v.lo to v.hi do
        (* D-0263: a value is three proof lines, which tick on their own unless the
           writer is null (--no-proof), where this one is the loop's only clock. *)
        Deadline.tick 64;
        let zl = Lit.eq x value in
        let origin = Printf.sprintf "channel %s=%d" x value in
        (* ~x_eq_v \/ x_ge_v, only when x >= v is not the constant true *)
        (if value > v.lo then
           let c = Opb.clause [ Lit.negate zl; Lit.ge x value ] in
           let id = Writer.red w ~origin ~witness:[ (z value, Writer.Zero) ] c in
           Dtbl.replace d.d_lo value id);
        (* ~x_eq_v \/ ~x_ge_(v+1), only when x >= v+1 is not the constant false *)
        (if value < v.hi then
           let c = Opb.clause [ Lit.negate zl; Lit.le x value ] in
           let id = Writer.red w ~origin ~witness:[ (z value, Writer.Zero) ] c in
           Dtbl.replace d.d_hi value id);
        (* x_eq_v \/ ~x_ge_v \/ x_ge_(v+1) *)
        let body =
          [ zl ]
          @ (if value > v.lo then [ Lit.negate (Lit.ge x value) ] else [])
          @ if value < v.hi then [ Lit.ge x (value + 1) ] else []
        in
        let id =
          Writer.red w ~origin ~witness:[ (z value, Writer.One) ] (Opb.clause body)
        in
        Dtbl.replace d.d_fwd value id
      done;
      v.direct <- Some d;
      d

(* ---------------------------------------------------------------------------
   A removed value's literal, defined on demand (BAGUETTE_HOLE_FACTS, D-0325)
   ---------------------------------------------------------------------------

   Under the switch a reason may state `x <> v` ([Reason.Differs]), and a trace line or
   a learned clause then names [x_eq_v]. This defines that ONE literal the first time it
   is named, with the three lines [ensure_direct] writes per value, in the same order and
   under the same witnesses:

       ~x_eq_v \/ x_ge_v          ~x_eq_v \/ ~x_ge_(v+1)          x_eq_v \/ ~x_ge_v \/ x_ge_(v+1)

   at level 0 ([Writer.with_level]), so that no backtrack deletes a definition a later
   line will cite. A variable whose full direct encoding [start_proof] wrote already has
   the literal and gets nothing. Order variables only: a bits variable has no ladder in
   the .opb, and [Reason.cite_hole] keeps its holes folded. Never deleted, as the full
   direct encoding is not.

   [hole_atom_lit] is the literal [x_eq_a] for [a = b]. The interval variant ([a < b],
   [x_in_a_b]) has the same three lines with the rungs [a] and [b + 1].

   [~run:true] (an interval literal that stands for a RUN of value literals in a learned
   clause, lib/core/learn.ml's [to_intervals]) also writes, once per (x, a, b), the
   lemmas that tie it to its values both ways, each a `rup` against the definitions and
   the ladder:

       ~x_eq_v \/ x_in_a_b   (v = a..b)          ~x_in_a_b \/ x_eq_a \/ ... \/ x_eq_b

   The first make the restated clause RUP wherever the value clause was (a line citing
   `x <> v` fires from ~x_in_a_b), the second lets [Clause.Value_clause] state a false
   run literal as its holes. Their cost is b - a + 2 lines, b - a + 1 being the number of
   value literals the run replaced. A window literal ([~x_in_a_b] in the clause, from two
   bounds) needs only the definition. *)
let hole_atom_lit x a b = if a = b then Lit.eq x a else Lit.within x a b

let rec ensure_hole_atom ?(run = false) t w x a b =
  let v = find t x in
  (match v.repr with
  | Bits _ ->
      invalid_arg
        (Printf.sprintf
           "Encoding.ensure_hole_atom: `%s` is on the bits encoding (D-0325: its holes \
            are folded, Reason.cite_hole)"
           x)
  | Order -> ());
  if a = b && Option.is_some v.direct then ()
  else if Hashtbl.mem t.hole_atoms (x, a, b) then ()
  else (
    Hashtbl.replace t.hole_atoms (x, a, b) ();
    let zl = hole_atom_lit x a b in
    let z = zl.Lit.v in
    let origin = Printf.sprintf "hole literal %s (D-0325)" (Lit.to_string zl) in
    Writer.with_level w 0 (fun () ->
        if a > v.lo then
          ignore
            (Writer.red w ~origin
               ~witness:[ (z, Writer.Zero) ]
               (Opb.clause [ Lit.negate zl; Lit.ge x a ]));
        if b < v.hi then
          ignore
            (Writer.red w ~origin
               ~witness:[ (z, Writer.Zero) ]
               (Opb.clause [ Lit.negate zl; Lit.le x b ]));
        let body =
          [ zl ]
          @ (if a > v.lo then [ Lit.negate (Lit.ge x a) ] else [])
          @ if b < v.hi then [ Lit.ge x (b + 1) ] else []
        in
        ignore (Writer.red w ~origin ~witness:[ (z, Writer.One) ] (Opb.clause body))));
  if run && a < b && not (Hashtbl.mem t.hole_atoms (x ^ "\000run", a, b)) then (
    Hashtbl.replace t.hole_atoms (x ^ "\000run", a, b) ();
    let zl = hole_atom_lit x a b in
    for u = a to b do
      ensure_hole_atom t w x u u
    done;
    let origin = Printf.sprintf "run lemma of %s (D-0325)" (Lit.to_string zl) in
    Writer.with_level w 0 (fun () ->
        for u = a to b do
          ignore (Writer.rup w ~origin (Opb.clause [ Lit.ne x u; zl ]))
        done;
        ignore
          (Writer.rup w ~origin
             (Opb.clause
                (Lit.negate zl :: List.init (b - a + 1) (fun k -> Lit.eq x (a + k)))))))

let direct t x =
  match (find t x).direct with Some d -> d | None -> raise (No_direct_encoding x)

(* Exactly-one over x_eq_* MUST be derived, not assumed (PROOF-FORMAT section 3).

   at-least-one: add the  ... -> x_eq_v  clauses for v = lo..hi. Every x_ge_k for
   lo < k <= hi occurs once positively and once negatively, so the whole order family
   cancels and what is left is  sum_v x_eq_v >= 1. *)
let derive_at_least_one t w x =
  let v = find t x in
  let d = direct t x in
  let ids = List.init (v.hi - v.lo + 1) (fun i -> Dtbl.find d.d_fwd (v.lo + i)) in
  Writer.comment w "at-least-one for %s, derived from the channelling" x;
  let id =
    Writer.pol w
      ~origin:(Printf.sprintf "at-least-one %s" x)
      (Writer.Pol.sum (List.map Writer.Pol.id ids))
  in
  id

(* at-most-one for a pair a < b: take
       ~x_eq_a \/ ~x_ge_(a+1)        (a < hi, since a < b <= hi)
       ~x_eq_b \/ x_ge_b             (b > lo, since b > a >= lo)
   and the consistency chain x_ge_b -> x_ge_(b-1) -> ... -> x_ge_(a+1). Summing
   cancels the whole chain and leaves  ~x_eq_a + ~x_eq_b >= 1. *)
let derive_at_most_one t w x a b =
  let v = find t x in
  let a, b = if a <= b then (a, b) else (b, a) in
  if a = b then invalid_arg "Encoding.derive_at_most_one: equal values";
  if a < v.lo || b > v.hi then invalid_arg "Encoding.derive_at_most_one: out of domain";
  let d = direct t x in
  let chain =
    List.init (max 0 (b - a - 1)) (fun i -> v.ladder_base + (a + 1 + i - v.lo - 1))
  in
  let ids = Dtbl.find d.d_hi a :: Dtbl.find d.d_lo b :: chain in
  Writer.comment w "at-most-one for %s: %d and %d are exclusive" x a b;
  Writer.pol w
    ~origin:(Printf.sprintf "at-most-one %s %d %d" x a b)
    (Writer.Pol.sum (List.map Writer.Pol.id ids))

(* Every channelling id for x, so a caller can retire the definition (invariant I-X2:
   every constraint id is deleted exactly once). *)
let direct_ids t x =
  match (find t x).direct with
  | None -> []
  | Some d ->
      let acc = ref [] in
      let take h = Dtbl.iter (fun _ id -> acc := id :: !acc) h in
      take d.d_lo;
      take d.d_hi;
      take d.d_fwd;
      List.sort compare !acc

let retire_direct t w x =
  let ids = direct_ids t x in
  if ids <> [] then (
    Writer.delete_many w ids;
    (find t x).direct <- None)

let retire_all_direct t w = List.iter (fun x -> retire_direct t w x) (vars t)

(* ---------------------------------------------------------------------------
   The on-demand atom, and the bridges an ORDER variable needs beside one
   (M8-bits-encoding-T2; D-0130 section 5, D-0132 sections 1 and 2)
   ---------------------------------------------------------------------------

   THE PAIR. For a bits variable [x] and [lo < v <= hi], with [k = v - lo] and
   [K = 2^n - k]:

     @B1 red +1 x_bit_0 ... +2^(n-1) x_bit_(n-1)  +k ~x_ge_v  >= k : x_ge_v -> 0 ;   x_ge_v -> x >= v
     @B2 red +1 ~x_bit_0 ... +2^(n-1) ~x_bit_(n-1) +K x_ge_v  >= K : x_ge_v -> 1 ;   x >= v -> x_ge_v

   written AT LEVEL 0 ([Writer.with_level w 0]), as every learned constraint is, because
   an atom minted under a decision is still an atom after the backtrack (the addendum to
   D-0045, the record on restarts and what a backtrack may delete), and
   memoised per (x, v). B1 goes first, under the witness that falsifies the fresh atom,
   which satisfies it outright while nothing else mentions the atom; B2 second, under the
   witness that satisfies it, whose one goal is B1's image and is discharged by B2's own
   negation. The reverse order is ALSO accepted by VeriPB 3.0.2 (D-0132 section 1, probe
   p6: for a fresh atom the two halves are symmetric), so the order here is a convention,
   not a checker fact. The flipped witness is refused, on a satisfiable model with the
   atom undecided, at "Proofgoal #1 could not be autoproven" (probe p4) -- and ONLY then:
   D-0127's B2 finding (the checker measured alone before the bits arm was built) is that
   a `red` over a contradictory database, or one whose atom the model decides, is
   accepted whatever its witness (D-0053). [close_atoms] is the
   structural guard: after a root contradiction nothing may mint.

   THE SPARSE CHAIN. When [x_ge_v] is minted and [x_ge_u] is the nearest minted atom
   below ([lo < u < v]) and [x_ge_t] the nearest above, two links tie it in, each from
   the two definitions alone (D-0130 section 5.3):

     pol @B1_v @B2_u + s (v - u + 1) d      ~x_ge_v \/ x_ge_u
     pol @B1_t @B2_v + s (t - v + 1) d      ~x_ge_t \/ x_ge_v

   [B1_v + B2_u] is [k_v ~x_ge_v + K_u x_ge_u >= v - u + 1]; saturation caps both
   coefficients at [v - u + 1] (it can: [k_v >= v - u + 1] iff [u > lo], [K_u >= v - u
   + 1] iff [v <= lo + 2^n - 1], both true of atoms); the division leaves the clause.
   Each link is pinned by its clause through [Writer.pol_concluding] (`ia`), so a wrong
   neighbour is refused where it is written. An older link the new atom lands inside
   stays. The set of links is the ladder restricted to minted atoms, which is what a
   nogood's RUP, a learned clause's RUP and [Learn.slot]'s subsumption read off the eager
   ladder; whether nearest neighbours are enough for every such walk is D-0130
   section 14's question 2, left to M8-bits-encoding-T3's measurement.

   THE ORDER BRIDGE (D-0132 section 2.2). A derivation over a row with a bits term is a
   `pol` in which every fact's atom is left in the row through its B1/B2 (lib/core/
   justify.ml, [emit_bits_pruning]). An ORDER variable in such a row needs the same
   shape, and its ladder supplies it: for [lo < v <= hi], [k = v - lo],
   [K = (hi - lo) - k + 1],

     @B1' rup +1 x_ge_(lo+1) ... +1 x_ge_hi  +k ~x_ge_v >= k ;    x_ge_v -> X' >= k
     @B2' rup +1 ~x_ge_(lo+1) ... +1 ~x_ge_hi +K x_ge_v >= K ;    X' >= k -> x_ge_v

   both RUP from the ladder alone (probe p1), written once at level 0 and memoised in the
   same table. A `var bool`'s B1' is the tautology `+1 b_ge_1 +1 ~b_ge_1 >= 1`, which the
   checker accepts and normalises. [bound_lines] is the matching pair for a term at its
   DECLARED bound: a bits variable's are its `.opb` rows, an order variable's are
   `rup Σ x_ge_w >= 0` / `rup Σ ~x_ge_w >= 0`, degree-0 lines the checker accepts (p1),
   minted once. So every term of a mixed row is ONE citation whatever its width, and the
   Θ(w) bytes an order variable costs are paid once per cited (x, v), not per pruning.

   SINCE D-0270 THE PAIR IS NOT MINTED BY lib/, AND NEITHER IS THE BOUND LINE. A bits
   derivation with a wide order term leaves a declared term's rungs in its `pol` (lib/core/
   justify.ml, "THE LADDER RULE") and asks [order_bridge] for the ONE half an order fact
   or claim needs, minted at its first citation and memoised in [halves]. Half of D-0132's
   pairs were never cited (D-0270 section 1). [ensure_atom] and [bound_lines] still answer
   for an order variable, for the unit tests that measured the shape; the `boundlines`
   stat reads 0 for wide variables and `bridges` counts the halves minted.

   LIFETIME. Everything minted here is a level-0 id that no [w] retires and that
   lib/core/search.ml's end-of-run sweep deletes with every other live id before the
   conclusion (I-X2). There is no [retire_all_atoms]; the sweep is it. *)

(* [x >= v] can be minted: strictly above the declared lower bound, at most the upper. *)
let check_atom_value t x v =
  let iv = find t x in
  if v <= iv.lo || v > iv.hi then
    invalid_arg
      (Printf.sprintf
         "Encoding.ensure_atom: `%s >= %d` is a constant over %d..%d (ge answers \
          Holds/Fails first) and is never minted"
         x v iv.lo iv.hi);
  iv

let close_atoms t = t.atoms_closed <- true
let atoms_closed t = t.atoms_closed
let neg_bit_terms x n = List.init n (fun i -> (1 lsl i, Lit.negate (Lit.bit x i)))

let mint_bits_atom t w (iv : ivar) ~n v =
  let x = iv.name in
  let k = v - iv.lo in
  let big_k = (1 lsl n) - k in
  let atom = Lit.ge x v in
  (* Rendered only if read (D-0384): the audit naming a leaked id, or the mutation hook. *)
  let origin () = Printf.sprintf "atom %s>=%d" x v in
  let b1 =
    Writer.red_lazy w ~origin
      ~witness:[ (atom.Lit.v, Writer.Zero) ]
      (Opb.ge (bit_terms x n @ [ (k, Lit.negate atom) ]) k)
  in
  let b2 =
    Writer.red_lazy w ~origin
      ~witness:[ (atom.Lit.v, Writer.One) ]
      (Opb.ge (neg_bit_terms x n @ [ (big_k, atom) ]) big_k)
  in
  t.n_atoms <- t.n_atoms + 1;
  (* The two nearest minted neighbours, before this one joins the map. *)
  let below = IMap.find_last_opt (fun u -> u < v) iv.atoms in
  let above = IMap.find_first_opt (fun u -> u > v) iv.atoms in
  let link ~upper:(vh, (b1h, _)) ~lower:(vl, (_, b2l)) =
    (* ~x_ge_vh \/ x_ge_vl, from B1 of the higher and B2 of the lower. *)
    let id =
      Writer.pol_concluding_lazy w
        ~origin:(fun () -> Printf.sprintf "link %s>=%d -> %s>=%d" x vh x vl)
        ~claim:(Opb.clause [ Lit.negate (Lit.ge x vh); Lit.ge x vl ])
        Writer.Pol.(div (saturate (add (id b1h) (id b2l))) (vh - vl + 1))
    in
    Hashtbl.replace t.links (x, vh, vl) id;
    t.n_links <- t.n_links + 1
  in
  (match below with
  | Some (u, pair) -> link ~upper:(v, (b1, b2)) ~lower:(u, pair)
  | None -> ());
  (match above with
  | Some (u, pair) -> link ~upper:(u, pair) ~lower:(v, (b1, b2))
  | None -> ());
  (b1, b2)

(* D-0397: the minted atom of bits variable [x] adjacent to the minted atom [v], below it
   ([below]) or above, with the id of the link between the two: [~x_ge_v \/ x_ge_u] for
   the one below, [~x_ge_w \/ x_ge_v] for the one above. Every two adjacent minted atoms
   have a link, written when the later of the two was minted (above); a link is a level-0
   line nothing retires before the end-of-run sweep. [None] for an order variable, an atom
   not minted, or no neighbour on that side. *)
let atom_neighbour t x v ~below =
  match find t x with
  | exception Undeclared _ -> None
  | iv -> (
      if not (IMap.mem v iv.atoms) then None
      else
        let nb =
          if below then IMap.find_last_opt (fun u -> u < v) iv.atoms
          else IMap.find_first_opt (fun u -> u > v) iv.atoms
        in
        match nb with
        | None -> None
        | Some (u, _) ->
            let key = if below then (x, v, u) else (x, u, v) in
            Option.map (fun id -> (u, id)) (Hashtbl.find_opt t.links key))

let order_rungs (iv : ivar) =
  List.init (iv.hi - iv.lo) (fun i -> Lit.ge iv.name (iv.lo + 1 + i))

let mint_order_bridge t w (iv : ivar) v =
  let x = iv.name in
  let k = v - iv.lo in
  let big_k = iv.hi - iv.lo - k + 1 in
  let atom = Lit.ge x v in
  let rungs = order_rungs iv in
  let origin = Printf.sprintf "bridge %s>=%d" x v in
  let b1 =
    Writer.rup w ~origin
      (Opb.ge (List.map (fun l -> (1, l)) rungs @ [ (k, Lit.negate atom) ]) k)
  in
  (* A width-1 variable (a `var bool`, the reifier of every big-M row) has one rung,
     which IS the atom, so both halves are the tautology `+1 b_ge_1 +1 ~b_ge_1 >= 1`
     and one line serves both directions. *)
  let b2 =
    if iv.hi - iv.lo = 1 then b1
    else
      Writer.rup w ~origin
        (Opb.ge (List.map (fun l -> (1, Lit.negate l)) rungs @ [ (big_k, atom) ]) big_k)
  in
  t.n_bridges <- (t.n_bridges + if b2 = b1 then 1 else 2);
  (b1, b2)

(* D-0270: ONE half of an order variable's bridge at [v] ([b1]: B1', else B2'), minted at
   its FIRST ask, at level 0, and memoised. Only the half a derivation cites is written:
   main wrote both at the first citation of either, and on liner-sf half of them were
   never cited (D-0270 section 1). Minting at the second ask instead, and pinning the
   first citation by a `rup` over the ladder, wrote a quarter of the bytes but made veripb
   three times slower on liner-sf (D-0270 section 4: measured and rejected). A pair
   [ensure_atom] minted (unit tests only) answers from the pair. Precondition: [x] is an
   order variable of width >= 1; no root contradiction on the page when it mints. *)
let no_half = -1

let order_bridge t w x v ~b1 =
  let iv = check_atom_value t x v in
  let h1, h2 =
    match IMap.find_opt v iv.atoms with Some pair -> pair | None -> (no_half, no_half)
  in
  let have = if b1 then h1 else h2 in
  if have <> no_half then have
  else (
    if t.atoms_closed then
      invalid_arg
        (Printf.sprintf
           "Encoding.order_bridge: `%s >= %d` asked for after the root contradiction" x v);
    let id =
      Writer.with_level w 0 (fun () ->
          Writer.rup_ladder_half w
            ~origin:(Printf.sprintf "bridge %s>=%d" x v)
            ~name:x ~bounds:(iv.lo, iv.hi) ~v ~b1)
    in
    t.n_bridges <- t.n_bridges + 1;
    iv.atoms <- IMap.add v (if b1 then (id, h2) else (h1, id)) iv.atoms;
    id)

(* The ids (B1, B2) of the atom [x >= v] -- minted now if this is the first time it is
   named, memoised otherwise. Precondition: no root contradiction is on the page. *)
let ensure_atom t w x v =
  let iv = check_atom_value t x v in
  match IMap.find_opt v iv.atoms with
  | Some (h1, h2) when h1 = no_half || h2 = no_half ->
      (* an order variable's pair [order_bridge] has written one half of *)
      let h1 = order_bridge t w x v ~b1:true in
      (h1, order_bridge t w x v ~b1:false)
  | Some pair -> pair
  | None ->
      if t.atoms_closed then
        invalid_arg
          (Printf.sprintf
             "Encoding.ensure_atom: `%s >= %d` asked for after the root contradiction -- \
              a `red` is vacuous over a contradictory database (D-0053, D-0130 section \
              5.4)"
             x v);
      let pair =
        Writer.with_level w 0 (fun () ->
            match iv.repr with
            | Bits { n; _ } -> mint_bits_atom t w iv ~n v
            | Order -> mint_order_bridge t w iv v)
      in
      iv.atoms <- IMap.add v pair iv.atoms;
      pair

(* Has [x >= v] been minted? (Tests and the audit; emission never needs to ask.) *)
let has_atom t x v = IMap.mem v (find t x).atoms

(* The ids (LB, UB) of the two lines that weaken a term of [x] at its declared lower /
   upper bound out of a mixed row: `X' >= 0` and `-X' >= -(hi - lo)` over the
   variable's own literals. Precondition: width >= 1 (a fixed variable has no term). *)
let bound_lines t w x =
  let iv = find t x in
  match iv.repr with
  | Bits { lb_row; ub_row; _ } -> (lb_row, ub_row)
  | Order -> (
      match iv.bound_lines with
      | Some pair -> pair
      | None ->
          if iv.hi <= iv.lo then
            invalid_arg
              (Printf.sprintf
                 "Encoding.bound_lines: `%s` is fixed at %d and has no literal to weaken"
                 x iv.lo);
          let rungs = order_rungs iv in
          let origin = Printf.sprintf "bound lines %s" x in
          let pair =
            Writer.with_level w 0 (fun () ->
                let lb =
                  Writer.rup w ~origin (Opb.ge (List.map (fun l -> (1, l)) rungs) 0)
                in
                let ub =
                  Writer.rup w ~origin
                    (Opb.ge (List.map (fun l -> (1, Lit.negate l)) rungs) 0)
                in
                (lb, ub))
          in
          t.n_bound_lines <- t.n_bound_lines + 1;
          iv.bound_lines <- Some pair;
          pair)

(* ---------------------------------------------------------------------------
   The direct encoding a global constraint asks for up front (M4-T1)
   --------------------------------------------------------------------------- *)

(* "This variable's propagator will cite direct-encoding ids." Called by
   lib/flatzinc/compile.ml for every `all_different_int` scope (posted, or implied by an
   `inverse`) and for an `array_int_element` index, before the .opb is written; honoured
   by [start_proof], which is the first moment a [Writer.t] exists.

   Idempotent, and it does NOT write anything: a request recorded twice materialises
   once. It raises [Direct_too_large] here rather than at [start_proof] so the refusal
   names the constraint's own variable at compile time, where the diagnostic can carry
   a source position. [check_direct_size] refuses a size that wrapped, and one past
   [--max-direct-values] when that limit was asked for (off by default since M7-T1);
   a propagator that needs a direct encoding on a domain that wide is a design problem,
   not a budget problem. *)
let request_direct ?where t x =
  let v = find t x in
  let size = v.hi - v.lo + 1 in
  check_direct_size t.config x size;
  (* D-0263: reserved at the first request, before [start_proof] materialises it. *)
  if not (Names.mem t.direct_wanted x) then
    reserve ~what:x ~why:"a direct encoding (all_different, element or inverse)" ?where
      ~blo:v.lo ~bhi:v.hi ~units:size
      ~per_unit:
        (words_per_direct_value
           ~proof:
             (match t.sink with
             | Discard -> false
             | Retain _ | Stream _ | Written -> true))
      ();
  Names.replace t.direct_wanted x ()

(* The requested variables, in declaration order (read off [vars]), so that the .pbp
   does not depend on the order [Compile] made the requests in. The requests are a set
   keyed on the name; they were a list, scanned with the polymorphic [List.mem] once per
   request and once per declared variable here, O(requests x variables) at compile time
   (M11-complexity-T7, D-0143). *)
let direct_requested t = List.filter (fun x -> Names.mem t.direct_wanted x) (vars t)

(* The ids a Hall derivation names with [Explanation.Model_row]. Each is [None] exactly
   when the line does not exist, and every [None] here is a CONSTANT, not a gap:

     - [direct_lo_id] at [v = lo]   -- "x_eq_lo -> x >= lo" is the constant true;
     - [direct_hi_id] at [v = hi]   -- "x_eq_hi -> x <= hi" is the constant true;
     - [consistency_id] outside (lo, hi) -- the ladder rung does not exist.

   A caller that adds nothing for a [None] is therefore adding nothing where the
   arithmetic needs nothing. [direct_fwd_id] is always present for an in-domain value,
   which is why it has no such case. *)
let direct_lo_id t x value =
  match (find t x).direct with None -> None | Some d -> Dtbl.find_opt d.d_lo value

let direct_hi_id t x value =
  match (find t x).direct with None -> None | Some d -> Dtbl.find_opt d.d_hi value

let direct_fwd_id t x value =
  match (find t x).direct with None -> None | Some d -> Dtbl.find_opt d.d_fwd value

(* The at-least-one line for [x], derived from the channelling by [start_proof].
   [None] when no direct encoding was requested for [x]. *)
let at_least_one_id t x = Hashtbl.find_opt t.alo x

(* ---------------------------------------------------------------------------
   Assignments
   --------------------------------------------------------------------------- *)

(* Every literal of x, with the polarity that fixing x to [value] gives it. VeriPB's
   [sol] wants an assignment that propagates to a total one; handing it the full
   family of every variable is the way not to have to reason about that.

   The literals are pushed, in order, onto [acc] (so it holds them reversed), so that
   [assignment_lits] conses each literal once. It used to build [order @ direct] per
   variable, [List.concat_map] copied each and a final [@] copied the whole, four cells a
   literal of a list that holds every ladder literal of every variable, and a solution
   line is that list (2014_openshop_gp10-4 spent about a third of its search with the
   proof on its solution lines). The literals and their order are the same. Changed by the
   proof-side file review, M16-file-review-T4 (D-0192). *)
let push_assignment t acc x value =
  let v = find t x in
  if value < v.lo || value > v.hi then invalid_arg "Encoding.assignment_lits_of";
  let acc =
    match v.repr with
    | Bits { n; _ } ->
        (* The bits of (value - lo); the atoms follow by unit propagation on their
           pairs, as the `_neN` selectors follow from the rows (D-0130 section 9). *)
        let k = value - v.lo in
        let acc = ref acc in
        for i = 0 to n - 1 do
          acc :=
            (if (k lsr i) land 1 = 1 then Lit.bit x i else Lit.negate (Lit.bit x i))
            :: !acc
        done;
        !acc
    | Order ->
        let acc = ref acc in
        for k = v.lo + 1 to v.hi do
          acc := (if value >= k then Lit.ge x k else Lit.negate (Lit.ge x k)) :: !acc
        done;
        !acc
  in
  match v.direct with
  | None -> acc
  | Some _ ->
      let acc = ref acc in
      for k = v.lo to v.hi do
        acc := (if value = k then Lit.eq x k else Lit.ne x k) :: !acc
      done;
      !acc

(* [push_assignment] onto nothing, turned over. *)
let assignment_lits_of t x value = List.rev (push_assignment t [] x value)

(* M8-bits-encoding-T3 (D-0134 section 2.4): after the bindings, every choice group's
   selectors -- the picked one true, the others false -- in the order the groups were
   posted. A tie leaves several selectors free under the rows and the clause over them
   is then not propagated, so the checker refuses a `sol`/`soli` that does not list
   them (D-0134 section 1, a6/a8 against a7). With no group the list is what it always
   was. *)
let choice_lits t bindings =
  match t.choices_rev with
  | [] -> []
  | groups ->
      let values = Names.create 64 in
      List.iter (fun (x, v) -> Names.replace values x v) bindings;
      let value_of x =
        match Names.find_opt values x with
        | Some v -> v
        | None ->
            invalid_arg
              (Printf.sprintf
                 "Encoding.assignment_lits: a choice group reads `%s`, which the \
                  assignment does not bind"
                 x)
      in
      List.concat_map
        (fun g ->
          let j = g.ch_pick value_of in
          List.mapi
            (fun i sel ->
              if i = j then Lit.bool_true sel else Lit.negate (Lit.bool_true sel))
            g.ch_sels)
        (List.rev groups)

(* The bindings are read first to last, so an invalid one is refused where it was, and
   the choice literals are computed first, as the right operand of the [@] was. *)
let assignment_lits t bindings =
  let choices = choice_lits t bindings in
  List.rev_append
    (List.fold_left (fun acc (x, value) -> push_assignment t acc x value) [] bindings)
    choices

(* ---------------------------------------------------------------------------
   Output
   --------------------------------------------------------------------------- *)

(* Every row is written as `@cN <row> ;` so the proof can cite it by name, which VeriPB
   3.0, the proof format of record, allows (D-0023).

   Labelling is unconditional and there is no knob for it. It used to be optional
   because the .opb had to match the writer's format and format 2.0 had no labels; with
   2.0 removed from the project (D-0046) there is one grammar, so the only thing a switch
   could still do is produce an .opb that every citation in the .pbp fails to parse
   against. The variant that set the switch from the writer's format, [write_opb_for],
   was therefore folded into this function by M2-T16 rather than kept as a safer
   spelling of it: the unsafe spelling no longer exists. *)
let write_opb ?(comments = []) t oc =
  (* `#variable=` counts the objective's names too, those not already in a row. *)
  let nvars =
    match t.objective with
    | None -> t.occurs.Occurs.count
    | Some o ->
        let extra = Occurs.create () in
        List.iter
          (fun (_, (l : Lit.t)) ->
            if not (Occurs.mem t.occurs l.Lit.v) then Occurs.add_var extra l.Lit.v)
          o.Opb.obj_terms;
        t.occurs.Occurs.count + extra.Occurs.count
  in
  Opb.write_header ?objective:t.objective oc ~nvars ~n_constraints:t.n
    ~renames:(List.rev t.renamed_rev) ~comments;
  match t.sink with
  | Retain rev ->
      (* D-0290: each note before the row whose id it carries; ascending ids, and a note
         left over (none is, a note precedes a commit) after the last row. *)
      let notes = ref (List.rev t.notes_rev) in
      let flush upto =
        let rec go () =
          match !notes with
          | (id, s) :: rest when id <= upto ->
              Printf.fprintf oc "* %s\n" s;
              notes := rest;
              go ()
          | _ -> ()
        in
        go ()
      in
      List.iteri
        (fun i c ->
          flush (i + 1);
          Opb.output_row oc (i + 1) c)
        (List.rev rev);
      flush max_int
  | Stream { path; oc = body } ->
      (* The body is complete on disk; splice it in after the header, 1 MiB at a time,
         and let go of it. The copy is the price of a header whose counts are only
         known at the end; it is I/O, not heap. *)
      close_out body;
      let ic = open_in_bin path in
      let buf = Bytes.create (1 lsl 20) in
      let rec go () =
        let k = input ic buf 0 (Bytes.length buf) in
        if k > 0 then (
          Deadline.tick k;
          output oc buf 0 k;
          go ())
      in
      go ();
      close_in ic;
      Sys.remove path;
      t.sink <- Written
  | Discard -> invalid_arg "Encoding.write_opb: the rows were discarded (Discard_rows)"
  | Written -> invalid_arg "Encoding.write_opb: the .opb has already been written"

(* Start the proof. Must be called after the .opb is complete (invariant I-X5).

   Then materialise every direct encoding [request_direct] asked for, with its
   at-least-one line (M4-T1), and then the root lemmas. Three things about doing it HERE
   rather than on demand:

   - it is the first moment a [Writer.t] exists, and [red] needs one;
   - it is before the first decision, so the lines sit at level 0 and no [w] retires
     them out from under a derivation that names them (the concern of I-S4: a trace line
     that cites a line is supported only while that line is live);
   - the ids are then stable for the whole search, which is what lets a propagator's
     [Explanation] name them as data instead of resolving them at emit time (I-X6: an
     explanation reads a snapshot, never live state).

   PROOF-FORMAT section 3 is normative on the ORDER inside [ensure_direct] and on the
   at-least-one line being *derived* rather than asserted; neither is re-argued here.
   The `red` lines are written over a database that is not yet contradictory, which is
   the condition D-0053 says a `red` must be verified under. Nothing retires these ids
   in this module: lib/core/search.ml sweeps [Writer.live_ids] on both the SAT and the
   UNSAT arm, so I-X2 is discharged there with every other level-0 line. *)
(* ---------------------------------------------------------------------------
   ROOT LEMMAS (M7-T28, D-0146 section 3.2)
   ---------------------------------------------------------------------------

   A constraint the model rows ENTAIL but do not state, which a propagator family's
   trace lines need on the page before search, derived here as one `rup` each, right
   after the direct encoding and before the first search line. The first and so far only
   producer is `regular`'s backward chain B(i, q', R) (lib/core/prop/regular.ml): its
   forward rows cannot carry a death by a missing predecessor, because that argument is
   two-dimensional and unit propagation fixes neither a state nor a letter.

   WHY DERIVED AND NOT POSTED. Posting a lemma as a model row would cost nothing at
   check time and would make the .opb say something the model does not: a mistake in
   building one would be a STRONGER model, and a stronger model with a verified proof is
   the wrong answer this project exists to rule out. Derived, each lemma is checked: a
   wrong one is a refused `rup` (D-0146 section 4, probe p2).

   The caller is responsible for the lemma being RUP against the model rows ALONE (and the
   lemmas registered before it); [start_proof] writes them in registration order. The ids
   are never handed out and nothing cites them -- a trace line uses them through unit
   propagation -- so nothing deletes them mid-search; they are level 0 and the end-of-run
   sweep in lib/core/search.ml, which deletes every id still live before the conclusion,
   retires them with the rest (I-X2). A model with no lemma writes nothing here, so its
   proof is byte-identical. *)
let add_root_lemma t (c : Opb.constr) =
  (* Under [Discard] (`--no-proof`) the constraint is not kept: [emit_root_lemmas] only
     mints [n_lemmas] ids then, and never reads one (M21-memory-T3, D-0273: 3.7 to 4.9 GB
     of regular's backward chains held through the compile on the two pentominoes). *)
  (match t.sink with
  | Discard -> ()
  | Retain _ | Stream _ | Written -> t.lemmas_rev <- c :: t.lemmas_rev);
  t.n_lemmas <- t.n_lemmas + 1

let n_root_lemmas t = t.n_lemmas

(* A root lemma a derivation CITES by id (D-0151 section 2) -- the pairwise row
   `f_i <> j \/ f_k <> j` that lib/core/prop/alldiff.ml's Hall derivation names, when the
   all_different is IMPLIED by an `inverse` rather than posted by the model. Everything
   above holds unchanged (derived, checked, written by [start_proof] in registration
   order, retired by the end-of-run sweep); the difference is that the caller keeps the
   handle this returns and asks [root_lemma_id] for the id once the proof has started.
   The id does not exist before [start_proof], which is why a handle is returned and not
   an id: a propagator is built at compile time and renders its derivations later. *)
type lemma = int

let add_cited_lemma t (c : Opb.constr) : lemma =
  let h = t.n_lemmas in
  add_root_lemma t c;
  t.n_cited <- t.n_cited + 1;
  h

(* [None] until [start_proof] has written the lemma, and for ever when no proof is being
   written. *)
let root_lemma_id t (h : lemma) =
  if h >= 0 && h < Array.length t.lemma_ids then Some t.lemma_ids.(h) else None

(* Under the null writer of `--no-proof` the lemmas are not written, but their ids must
   still exist, and be the ids the proved run gets: alldiff cites the pairwise ones by id
   inside a [Combine], and D-0126's id rule wants every id an Explanation can carry
   minted in both modes, by the same counter, in the same order. A null [rup] is
   [Writer.fresh] and reads nothing else, so [n_lemmas] fresh ids in registration order
   ARE the ids the loop below mints, without reversing the list or visiting a lemma. The
   constraints are then dropped, so the search does not carry them: nothing reads them
   again. (From the --no-proof audit, M9-no-proof-T4, D-0161.) *)
let mint_root_lemma_ids t w =
  if t.n_lemmas > 0 then
    t.lemma_ids <-
      Array.init t.n_lemmas (fun _ -> Writer.fresh w ~origin:"root lemma (D-0146)");
  t.lemmas_rev <- []

let emit_root_lemmas t w =
  match t.lemmas_rev with
  | _ when t.n_lemmas = 0 -> ()
  | _ when Writer.is_null w ->
      (* Once: [mint_root_lemma_ids] empties the list, which the test was until D-0273. *)
      if Array.length t.lemma_ids = 0 then mint_root_lemma_ids t w
  | [] ->
      (* Registered under [Discard], so not kept, and a real proof asks for them: the
         sink and the writer disagree about whether a proof is written. *)
      invalid_arg
        "Encoding.emit_root_lemmas: the root lemmas were registered under the Discard \
         sink (--no-proof) but a proof is being written"
  | rev ->
      (* The comment is D-0146's when no lemma is cited, so a model with only backward
         chains writes the bytes it wrote before D-0151. *)
      if t.n_cited = 0 then
        Writer.comment w "root lemmas (D-0146): %d backward chains" t.n_lemmas
      else
        Writer.comment w "root lemmas (D-0146, D-0151): %d, of which %d cited by id"
          t.n_lemmas t.n_cited;
      t.lemma_ids <-
        Array.of_list
          (List.map
             (fun c -> Writer.rup w ~origin:"root lemma (D-0146)" c)
             (List.rev rev))

(* What compile.ml tells the end-to-end prefix writer (see [e2e_request]). Each is a
   no-op without `--e2e`. [e2e_begin] names the FlatZinc constraint whose rows are about
   to be committed (its .scp name, `c<k>`, and the cake constraint the translator writes
   for it); [e2e_end] closes it; [e2e_objective] is the objective variable and its sign.
*)
let e2e_on t = t.e2e <> None
let e2e_begin t ~name spec = Option.iter (fun e -> E2e.begin_con e ~name spec) t.e2e
let e2e_end t = Option.iter E2e.end_con t.e2e
let e2e_objective t x ~sign = Option.iter (fun e -> E2e.objective e x ~sign) t.e2e
let e2e_copy t ~copy ~orig = Option.iter (fun e -> E2e.copy e ~copy ~orig) t.e2e

(* A regular state flag, an arith guard: the far families of the end-to-end chain
   (M14-e2e-verification-T6, D-0195). *)
let e2e_flag t ~var ~cake = Option.iter (fun e -> E2e.flag e ~var ~cake) t.e2e

let e2e_guard t ~var ~x ~at ~pos =
  Option.iter (fun e -> E2e.guard e ~var ~x ~at ~pos) t.e2e

let e2e_stats t = Option.map E2e.stats t.e2e

(* D-0271: the direct-literal at-most-one of one value of an [add_all_different_amo]
   family, from its .opb row R_v and, per holder x, the line E(x, v) that bounds ne(x, v)
   by ~x_eq_v:

     lo < v < hi   E = (d_lo + d_hi + rung_v) / 2   i.e.  ~x_eq_v + x_ge_v + ~x_ge_(v+1) >= 2
     v = lo < hi   E = d_hi                              ~x_eq_v + ~x_ge_(v+1) >= 1
     lo < v = hi   E = d_lo                              ~x_eq_v + x_ge_v >= 1
     lo = v = hi   the literal axiom ~x_eq_v >= 0

   (rung_v is the ladder row x_ge_(v+1) -> x_ge_v, [consistency_id]). Adding E(x, v) to
   R_v cancels each of x's order literals against its negation, and the constants it
   leaves are exactly the degree E adds, so R_v + sum_x E(x, v) is

     sum_{x in P_v} ~x_eq_v  >=  K_v - 1

   with no division of the whole: the only rounding is inside E, where 3/2 rounds up to
   the 2 that makes ~x_eq_v the whole of ne(x, v). (Without the rung, d_lo + d_hi alone
   lose half a unit per variable and the sum divides to ceil((K_v - 1) / 2), the
   pairwise case's degree only at K_v = 2.) One `pol` per value, level 0, swept with the
   rest at the end of the run (I-X2). *)
(* E(x, v) above, [None] for a [v] outside x's declared range. Shared by [derive_value_amo]
   and [derive_channel_amo] (D-0396), where it turns the disequality clause of a channel
   row into [~x_eq_v] the same way. *)
let eq_part t ~who x v =
  let iv = find t x in
  let id what o =
    match o with
    | Some i -> Writer.Pol.id i
    | None -> invalid_arg (Printf.sprintf "Encoding.%s: no %s for %s at %d" who what x v)
  in
  if iv.lo < v && v < iv.hi then
    Some
      (Writer.Pol.div
         (Writer.Pol.sum
            [
              id "d_lo" (direct_lo_id t x v);
              id "d_hi" (direct_hi_id t x v);
              id "ladder rung" (consistency_id t x v);
            ])
         2)
  else if v = iv.lo && v < iv.hi then Some (id "d_hi" (direct_hi_id t x v))
  else if iv.lo < v && v = iv.hi then Some (id "d_lo" (direct_lo_id t x v))
  else if v = iv.lo && v = iv.hi then Some (Writer.Pol.axiom (Lit.negate (Lit.eq x v)))
  else None

let derive_value_amo t w (fam : amo_family) =
  List.iter
    (fun (v, row) ->
      let part x = eq_part t ~who:"derive_value_amo" x v in
      let id =
        Writer.pol w
          ~origin:(Printf.sprintf "all_different at-most-one at %d (D-0271)" v)
          (Writer.Pol.sum (Writer.Pol.id row :: List.filter_map part fam.af_names))
      in
      Hashtbl.replace t.amo_ids (fam.af_index, v) id)
    fam.af_rows

(* D-0396: the same direct at-most-one, [sum_{x in P_v} ~x_eq_v >= K_v - 1], for an
   all_different an `inverse` implies, where no per-value row exists to start from. Write A
   for the scope's array, B for the other one, i for the index a holder [a] = A_i holds,
   and b = B_v (declared [blo, bhi]). The .opb holds, per holder, the two channel rows

     CH_lo(i, v)   ne(a, v) + b_ge_i       >= 1        a = v -> b >= i
     CH_hi(i, v)   ne(a, v) + ~b_ge_(i+1)  >= 1        a = v -> b <= i

   with a half that is the constant true dropping the row, and a half that is the
   constant false dropping out of it (compile.ml's [post_inverse]). Adding E(a, v) to a
   row turns its ne(a, v) into ~a_eq_v exactly (E's degree is what the cancellations
   leave), so per holder:

     i outside [blo, bhi]       the row whose B half is false is ne(a, v) alone:
                                G_i = CH + E = ~a_eq_v >= 1
     blo < i < bhi              F_i = (CH_lo + CH_hi + 2 E + rung_b(i)) / 2
                                    = ~a_eq_v + b_ge_i + ~b_ge_(i+1) >= 2
     i = blo < bhi              F_i = CH_hi + E = ~a_eq_v + ~b_ge_(i+1) >= 1
     blo < i = bhi              F_i = CH_lo + E = ~a_eq_v + b_ge_i >= 1
     blo = i = bhi              the literal axiom ~a_eq_v >= 0

   (rung_b(i) is the ladder row b_ge_(i+1) -> b_ge_i, [consistency_id]; the division
   rounds 3/2 up to the 2 that makes F_i say "a = v forces both of b's literals", and it
   needs E's own rounding first: summed undivided, the two halves lose a unit a holder).
   Reading b_ge_blo as the constant 1 and b_ge_(bhi+1) as 0, every F_i is
   [~a_eq_v + b_ge_i + ~b_ge_(i+1) >= 2], so the F_i of the holders i_1 < ... < i_m inside
   [blo, bhi] telescope: ~b_ge_(i_k + 1) meets b_ge_(i_(k+1)), directly when the indices
   are consecutive and through the rungs i_k + 1 .. i_(k+1) - 1 of b otherwise, each
   meeting a constant 1. What is left is

     sum_{in} ~a_eq_v + b_ge_(i_1) + ~b_ge_(i_m + 1)  >=  m + 1

   and the literal axioms ~b_ge_(i_1) (when i_1 > blo) and b_ge_(i_m + 1) (when i_m < bhi)
   cancel the two ends: [sum_{in} ~a_eq_v >= m - 1]. The G_i add one each, so the sum is
   [K_v - 1] (K_v when no holder lies inside, a stronger line). A constant B_v = c is the
   same with no b: G_i for every i <> c (the row whose half [b >= i] or [b <= i] is false),
   the literal axiom for i = c. An INVOLUTION (the same array on both sides, compile.ml)
   has b = A_v, which is the holder at index v when A_v holds v; its channel rows at
   (v, v) are tautologies and are not read: that holder's F_v is E(A_v, v) itself, which
   is [~a_eq_v + a_ge_v + ~a_ge_(v+1) >= 2] with b = a, the shape above (d_hi, d_lo or
   the literal axiom at the declared ends, as there). Every other holder's rows are over
   two distinct variables. One `pol` per value, no line of its own per holder, level
   0, swept with the rest at the end of the run (I-X2). Under the null writer of
   `--no-proof` the ids are minted in the same order and nothing is built. *)
let derive_channel_amo t w ((fam : amo_family), (cs : channel_spec)) =
  let who = "derive_channel_amo" in
  let need what x v = function
    | Some i -> Writer.Pol.id i
    | None -> invalid_arg (Printf.sprintf "Encoding.%s: no %s for %s at %d" who what x v)
  in
  let n = Array.length cs.cs_names in
  List.iter
    (fun v ->
      let id =
        if Writer.is_null w then
          Writer.fresh w ~origin:"inverse all_different at-most-one (D-0396)"
        else
          let holders =
            List.filter
              (fun k ->
                let iv = find t cs.cs_names.(k) in
                iv.lo <= v && v <= iv.hi)
              (List.init n Fun.id)
          in
          let e k =
            match eq_part t ~who cs.cs_names.(k) v with
            | Some p -> p
            | None -> invalid_arg "Encoding.derive_channel_amo: not a holder"
          in
          let lo k = need "CH_lo row" cs.cs_names.(k) v (fst (cs.cs_rows k v))
          and hi k = need "CH_hi row" cs.cs_names.(k) v (snd (cs.cs_rows k v)) in
          let ax k = Writer.Pol.axiom (Lit.negate (Lit.eq cs.cs_names.(k) v)) in
          let terms =
            match cs.cs_other v with
            | Other_const c ->
                List.map
                  (fun k ->
                    let i = cs.cs_index.(k) in
                    if i = c then ax k
                    else if c > i then Writer.Pol.add (hi k) (e k)
                    else Writer.Pol.add (lo k) (e k))
                  holders
            | Other_var b ->
                let ib = find t b in
                let blo = ib.lo and bhi = ib.hi in
                let rung u = need "ladder rung" b u (consistency_id t b u) in
                let outside, inside =
                  List.partition
                    (fun k ->
                      let i = cs.cs_index.(k) in
                      i < blo || i > bhi)
                    holders
                in
                let g k =
                  if cs.cs_index.(k) < blo then Writer.Pol.add (hi k) (e k)
                  else Writer.Pol.add (lo k) (e k)
                in
                let f k =
                  let i = cs.cs_index.(k) in
                  if String.equal cs.cs_names.(k) b then
                    if i = v then e k
                    else
                      invalid_arg
                        (Printf.sprintf
                           "Encoding.derive_channel_amo: %s is the other cell of %d, not \
                            of its own index %d"
                           b v i)
                  else if blo = i && i = bhi then ax k
                  else if i = blo then Writer.Pol.add (hi k) (e k)
                  else if i = bhi then Writer.Pol.add (lo k) (e k)
                  else
                    Writer.Pol.div
                      (Writer.Pol.sum [ lo k; hi k; Writer.Pol.mul (e k) 2; rung i ])
                      2
                in
                let inside =
                  List.sort (fun k l -> compare cs.cs_index.(k) cs.cs_index.(l)) inside
                in
                let rec bridge acc = function
                  | k :: (l :: _ as rest) ->
                      let rec rungs acc u =
                        if u >= cs.cs_index.(l) then acc else rungs (rung u :: acc) (u + 1)
                      in
                      bridge (rungs acc (cs.cs_index.(k) + 1)) rest
                  | [ _ ] | [] -> acc
                in
                let ends =
                  match inside with
                  | [] -> []
                  | first :: _ ->
                      let last = List.nth inside (List.length inside - 1) in
                      let i1 = cs.cs_index.(first) and im = cs.cs_index.(last) in
                      (if i1 > blo then [ Writer.Pol.axiom (Lit.negate (Lit.ge b i1)) ]
                       else [])
                      @ if im < bhi then [ Writer.Pol.axiom (Lit.ge b (im + 1)) ] else []
                in
                List.map f inside
                @ List.rev (bridge [] inside)
                @ ends @ List.map g outside
          in
          Writer.pol w
            ~origin:(Printf.sprintf "inverse all_different at-most-one at %d (D-0396)" v)
            (Writer.Pol.sum terms)
      in
      Hashtbl.replace t.amo_ids (fam.af_index, v) id)
    cs.cs_values

let start_proof t w =
  (match t.e2e with
  | None -> Writer.header w ~n_model_constraints:t.n
  | Some e ->
      let prefix = E2e.finish e in
      Writer.header ~e2e_prefix:prefix w ~n_model_constraints:t.n;
      Writer.e2e_soli := E2e.soli_tail e);
  List.iter
    (fun x ->
      ignore (ensure_direct t w x);
      Hashtbl.replace t.alo x (derive_at_least_one t w x))
    (direct_requested t);
  (match t.amo_fams_rev with
  | [] -> ()
  | rev ->
      Writer.comment w "all_different at-most-one per value (D-0271): %d scopes"
        (List.length rev);
      List.iter (derive_value_amo t w) (List.rev rev));
  (match t.chan_fams_rev with
  | [] -> ()
  | rev ->
      Writer.comment w
        "inverse all_different at-most-one per value, from the channel rows (D-0396): %d \
         scopes"
        t.n_chan_fams;
      List.iter (derive_channel_amo t w) (List.rev rev);
      t.chan_fams_rev <- []);
  emit_root_lemmas t w;
  List.iter (fun f -> f w) (List.rev t.at_start)

(* A callback for the end of [start_proof] (encoding.mli). *)
let at_start_proof t f = t.at_start <- f :: t.at_start

(* ---------------------------------------------------------------------------
   Expanding an integer linear row into a PB row (M1-T7c for the order encoding;
   the bits arm since M8-bits-encoding-T2)

   Under the order encoding (docs/SPEC.md 4.2, PROOF-FORMAT section 3), an
   integer variable x with domain [lo, hi] satisfies

       x  =  lo  +  sum_{v = lo+1}^{hi} [x >= v]

   ([x >= v] is 1 when the literal x_ge_v holds, 0 otherwise; x >= lo is the
   constant true and contributes nothing beyond lo itself). Substituting into

       sum_i a_i x_i  <=  rhs

   gives

       sum_i sum_{v = lo_i+1}^{hi_i} a_i [x_i >= v]   <=   rhs - sum_i a_i lo_i

   which is exactly the shape [Opb.le] wants: a list of (coefficient, literal)
   terms over the *unnegated* x_ge_v literals, and a right-hand side. [Opb.le]
   is what negates terms to reach the checker's ">=" form, so this function
   must not also negate -- passing it the substituted "<=" terms unmodified is
   what keeps the sign right for both positive and negative a_i alike.

   A variable with a_i = 0 contributes nothing (skipped outright, so it never
   even touches the constant). A singleton domain (lo_i = hi_i) has no order
   literals at all -- the [List.init] below produces zero terms for it -- and
   contributes only lo_i * a_i to the constant.

   A BITS variable is the same fold with [x = lo + sum_i 2^i x_bit_i]: [a_i lo_i] goes
   to the constant and the block is [a_i * 2^i] on bit i, so one row can hold both
   shapes.

   The per-variable blocks are collected newest first and concatenated ONCE at the end.
   The fold used to append each block to everything before it ([acc @ vterms]), which
   copied the row built so far once per variable: a row over k variables of width w cost
   O(k^2 w) cons cells for an output of k w terms. Same blocks, same order, so the same
   list (M11-complexity-T7, D-0143). *)
let linear_terms_int_lin_le t terms =
  (* The row's literals so far, for [check_row] (D-0278) before a wide block exists. *)
  let units = ref 0 in
  let blocks, const =
    List.fold_left
      (fun (acc, const) (a, x) ->
        if a = 0 then (acc, const)
        else
          let v = find t x in
          let const = const + (a * v.lo) in
          let vterms =
            match v.repr with
            | Order ->
                let w = max 0 (v.hi - v.lo) in
                units := !units + w;
                check_row ~what:x ~blo:v.lo ~bhi:v.hi ~units:!units
                  ~per_unit:words_per_row_literal;
                List.init w (fun i -> (a, Lit.ge x (v.lo + 1 + i)))
            | Bits { n; _ } ->
                (* D-0130 section 6: the same fold of [a * lo] into
                   the constant, and [a * 2^i] on bit i in place of [a] on every rung. One
                   row holds both shapes. *)
                List.init n (fun i -> (a * (1 lsl i), Lit.bit x i))
          in
          (vterms :: acc, const))
      ([], 0) terms
  in
  (List.concat (List.rev blocks), const)

(* The full row  sum_i a_i x_i <= rhs,  as a normalised [Opb.t], by the three steps
   spelled out: substitute, negate to ">=", merge. The REFERENCE for
   [expand_int_lin_le] below, which takes it whenever two of the row's variables could
   share a name. *)
let expand_int_lin_le_by_steps t terms rhs =
  let opb_terms, const = linear_terms_int_lin_le t terms in
  Opb.normalise (Opb.le opb_terms (rhs - const))

(* Do the variables with a non-zero coefficient have
   pairwise distinct SANITISED names? Then no two literals of the expanded row share a
   rendered name ([Lit.render] is injective on (sanitised owner, kind, value), see
   [Occurs]), and [Opb.normalise] has nothing to merge. *)
let distinct_owners terms =
  match terms with
  | [] | [ _ ] -> true
  | _ ->
      let seen = Names.create 8 in
      List.for_all
        (fun (a, x) ->
          a = 0
          ||
          let k = Lit.sanitize x in
          (not (Names.mem seen k))
          &&
          (Names.add seen k ();
           true))
        terms

(* The full row  sum_i a_i x_i <= rhs,  as a normalised [Opb.t]. Exposed on its
   own (not just via [add_int_lin_le]) so a caller -- or a test -- can inspect
   the row before it is committed to the .opb.

   When [distinct_owners] holds, the three steps are done in
   one pass that builds the final row back to front, with no intermediate list. A
   big-M row of openshop_gp10-4 is 20 000 terms, and the three steps allocated about 30
   words per term in three lists that all outlived the minor heap; this allocates the
   final terms only (M11-complexity-T7). What it builds is what the steps build, term by
   term:

   - [linear_terms_int_lin_le] gives, per variable in order and per rung (or bit) in
     ascending order, [(a, l)] with [l] POSITIVE ([Lit.ge] / [Lit.bit]), coefficient [a]
     on a rung and [a * 2^i] on bit i, and the constant [sum a_i lo_i];
   - [Opb.le] negates every coefficient and makes the right-hand side
     [-(rhs - const)];
   - [Opb.normalise], with every name distinct, keeps the order and maps each positive
     [(c, l)] to [(c, l)] if [c > 0], to nothing if [c = 0], and to [(-c, ~l)] with the
     right-hand side lowered by [c] if [c < 0] ([Opb.normalise_distinct]).

   The right-hand side's moves are summed apart and applied at the end; integer addition
   commutes, wrapped or not. test/unit/test_proof.ml compares this function with
   [expand_int_lin_le_by_steps] on random rows over order and bits variables, sanitise
   collisions and repeated variables included. *)
let expand_int_lin_le t terms rhs =
  if not (distinct_owners terms) then expand_int_lin_le_by_steps t terms rhs
  else
    let const =
      List.fold_left
        (fun const (a, x) -> if a = 0 then const else const + (a * (find t x).lo))
        0 terms
    in
    let moved = ref 0 in
    let push c l acc =
      if c = 0 then acc
      else if c > 0 then (c, l) :: acc
      else (
        moved := !moved + c;
        (-c, Lit.negate l) :: acc)
    in
    (* The row's literals so far, for [check_row] (D-0278) before a wide block exists. *)
    let units = ref 0 in
    let rec back acc = function
      | [] -> acc
      | (a, _) :: rest when a = 0 -> back acc rest
      | (a, x) :: rest ->
          let v = find t x in
          let acc = ref acc in
          (match v.repr with
          | Order ->
              units := !units + max 0 (v.hi - v.lo);
              check_row ~what:x ~blo:v.lo ~bhi:v.hi ~units:!units
                ~per_unit:words_per_row_literal;
              for value = v.hi downto v.lo + 1 do
                acc := push (-a) (Lit.ge x value) !acc
              done
          | Bits { n; _ } ->
              for i = n - 1 downto 0 do
                acc := push (-(a * (1 lsl i))) (Lit.bit x i) !acc
              done);
          back !acc rest
    in
    let row = back [] (List.rev terms) in
    Opb.ge row (-(rhs - const) - !moved)

(* ---------------------------------------------------------------------------
   The overflow precondition: invariant I-X8, enforced on the committing doors rather
   than left true only because [Compile] is the only caller (M1-T32). Read the header
   first.
   --------------------------------------------------------------------------- *)

(* The two magnitudes a linear row's arithmetic is bounded by, over the DECLARED
   domains, computed in [Arith] so that measuring the row cannot itself wrap:

     S = sum_i |a_i| * max(|lo_i|, |hi_i|)      the term mass
     W = sum_i |a_i| * (hi_i - lo_i)            the expanded row's coefficient mass

   A term with a_i = 0 contributes nothing, exactly as in
   [linear_terms_int_lin_le] -- the two must skip the same terms or the guard would
   measure a row the expansion does not build. *)
let row_magnitudes t terms =
  List.fold_left
    (fun (s, w) (a, x) ->
      if a = 0 then (s, w)
      else
        let v = find t x in
        let m = Arith.abs a in
        let s = Arith.add s (Arith.mul m (max (Arith.abs v.lo) (Arith.abs v.hi))) in
        (* A bits term's coefficient mass is |a| * (2^n - 1) < 2 |a| * width (D-0130
           section 6): the envelope below grows by at most W and the cap does not move. *)
        let span =
          match v.repr with
          | Order -> Arith.sub v.hi v.lo
          | Bits { n; _ } -> (1 lsl n) - 1
        in
        let w = Arith.add w (Arith.mul m span) in
        (s, w))
    (0, 0) terms

(* Is every integer derived from  sum_i a_i x_i <= rhs  representable?

   The derivation, and it is an envelope rather than the row itself so that it also
   covers lib/proof/opb.ml, which this module cannot check from the inside:

   - [linear_terms_int_lin_le]'s fold computes each product a_i * lo_i and a running
     constant. Each product is at most S and the running constant is at most S, since a
     partial sum is bounded by the sum of the magnitudes.
   - [expand_int_lin_le] then computes rhs - const, at most |rhs| + S.
   - [Opb.le] negates every coefficient (magnitudes unchanged) and the right-hand side.
   - [Opb.normalise] merges repeated variables -- a merged coefficient is at most W --
     and moves one coefficient per negative or negated term to the right-hand side, a
     total movement of at most W.

   So |rhs| + S + W bounds every intermediate. Computing it in [Arith] and discarding
   the result is the check: if it can be computed, nothing downstream wraps. *)
let check_lin_le_computable t terms rhs ~what =
  let s, w = row_magnitudes t terms in
  try ignore (Arith.add (Arith.add (Arith.abs rhs) s) w : int)
  with Unrepresentable why ->
    raise
      (Unrepresentable
         (Printf.sprintf
            "%s: the row's arithmetic does not fit in a 63-bit int (%s). Committing it \
             would put a constraint in the .opb that is not the one posted, and veripb \
             would verify the wrong model -- see docs/DECISIONS.md D-0029. \
             lib/flatzinc/compile.ml's cap is what keeps this unreachable for a model \
             the CLI accepts; a caller that reaches Encoding directly has to stay inside \
             it too."
            what why))

(* Post  sum_i a_i x_i <= rhs  as a model constraint and hand back its id.
   Terms are (coefficient, integer-variable-name) pairs, matching the shape
   [add_equality] and [add_constraint] already use for term lists elsewhere in
   this module. The expansion always produces a ">=" row (see [expand_int_lin_le]
   above via [Opb.le]), so it never trips [add_constraint]'s refusal of [Eq] --
   there is no separate equality path to keep in sync with I-X5 here.

   This is one of the two committing doors M1-T32 guards. The check runs BEFORE the
   expansion, so a row that cannot be computed never reaches the sink and
   the encoding is left exactly as it was. *)
(* Under [Discard_rows] (`--no-proof`) the expanded row is
   never read, so it is not built: what [add_constraint] would have recorded is recorded
   from the variables, per variable instead of per term, and the id is minted. It is
   what [mint_order] does to the ladder under D-0126's rule 1 (the ladder loop replaced
   by its count), applied to a linear row (M11-complexity-T7).

   What [add_constraint] records is the header's names ([Occurs]) and the renamings,
   and nothing reads either under [Discard_rows] (the .opb is never written), but they
   are kept exact all the same, so that the encoding is the same object in both modes.
   They can be read off the variables when [discard_shape_ok] holds:

   - [distinct_owners]: no two literals of the row share a name, so [Opb.normalise]
     drops a term only for a zero coefficient;
   - no expanded coefficient is zero. A rung carries [a <> 0]; bit i carries
     [a * 2^i], zero only if it wrapped, and if bit i's wraps so does every higher
     bit's, so the top bit is the one to test ([Compile]'s cap keeps it from happening).

   Then the row's terms are, per variable with [a <> 0] in order, the whole block
   x_ge_(lo+1) .. x_ge_hi (none when lo = hi) or x_bit_0 .. x_bit_(n-1): one interval
   per variable ([Occurs.add_range] / [add_bit_range], which [add_constraint]'s runs
   reduce to), and the first occurrence of each owner in that order ([note_renamed]).
   Otherwise the row is built and committed as in the other modes.
   test/unit/test_proof.ml feeds the same random rows to a discarding and a retaining
   encoding and compares ids, name counts and renamings. *)
let discard_shape_ok t terms =
  distinct_owners terms
  && List.for_all
       (fun (a, x) ->
         a = 0
         ||
         match (find t x).repr with
         | Order -> true
         | Bits { n; _ } -> a * (1 lsl (n - 1)) <> 0)
       terms

let count_discarded_row t terms =
  (* --time-limit before the search under `--no-proof` (D-0278): a discarded row is never
     written, so [Opb.output_row]'s tick never sees it, and 2018_largescheduling
     instance-0800-4 spent 52 s of a 30 s limit counting such rows. The weight is a
     committed row's (64) per term: the work here is per term (a name and a range). *)
  Deadline.tick (64 * List.length terms);
  List.iter
    (fun (a, x) ->
      if a <> 0 then
        let v = find t x in
        match v.repr with
        | Order ->
            if v.hi > v.lo then (
              note_renamed t x;
              Occurs.add_range t.occurs x (v.lo + 1) v.hi)
        | Bits { n; _ } ->
            note_renamed t x;
            Occurs.add_bit_range t.occurs x 0 (n - 1))
    terms;
  t.n <- t.n + 1;
  t.n

let add_int_lin_le t terms rhs =
  check_lin_le_computable t terms rhs ~what:"Encoding.add_int_lin_le";
  match t.sink with
  | Discard when discard_shape_ok t terms -> count_discarded_row t terms
  | Discard | Retain _ | Stream _ | Written ->
      let c = expand_int_lin_le t terms rhs in
      note t (fun () -> lin_le_note terms rhs);
      add_constraint t c

(* ---------------------------------------------------------------------------
   Disequalities (M1-T9): int_ne and int_lin_ne

   ---------------------------------------------------------------------------
   Part 1 -- saying "x <> v" in the order encoding
   ---------------------------------------------------------------------------

   docs/PROOF-FORMAT.md section 3 introduces the direct encoding with the remark
   that a disequality is what needs it, and that is true of a disequality's
   *literal*: the order encoding has no single Boolean meaning "x = v", so nothing
   in it can be negated to get one. It is *not* true of a disequality's *clause*,
   and a clause is all a [rup] target ever needs:

       x <> v     <->     ~[x >= v]  \/  [x >= v+1]

   -- x is either strictly below v or strictly above it. Both literals are ordinary
   order-encoding literals that the .opb already declares, so [ne_clause_lits] needs
   no new Boolean, no [red] definition, and no channelling. The constant halves drop
   out exactly as they do everywhere else in this module: at [v = decl_lo] the
   literal [x >= v] is the constant true, so [~[x >= v]] is the constant false and
   contributes nothing, leaving the single literal [x >= lo+1]; symmetrically at
   [v = decl_hi]. A variable declared fixed at [v] loses both halves and the clause
   is *empty* -- which is the right answer, being the false clause: "x <> v" is
   unsatisfiable when the model declares x = v.

   This is deliberately not a second naming scheme (section 3's standing warning):
   it introduces no name at all, it spends the two order literals the encoding
   already has. The direct encoding above stays exactly as it was, still the thing
   all_different and element need (M4) -- a *reason* that mentions a hole
   ("x <> v holds") cannot be negated into a clause without a single literal for it,
   which is the case that genuinely forces [ensure_direct]. A disequality
   propagator's reasons are only ever "these variables are fixed to these values",
   whose negation is this clause, so a disequality never reaches that case.
   PROOF-FORMAT section 3's "Disequalities" records the same rule.

   ---------------------------------------------------------------------------
   Part 2 -- putting "sum a_i x_i <> c" in the .opb
   ---------------------------------------------------------------------------

   The .opb *must* carry the disequality. It is the artefact the checker validates
   a [conclusion SAT] assignment against, so an .opb that omitted it would be a
   relaxation of the model and would accept a solution the model forbids -- the same
   class of unsoundness that a set domain's hole rows prevent ([declare_int_with_holes];
   before M7-T11, [Compile]'s [reject_set_domain] refused a set domain for it).

   A single PB row cannot say [<>]. Two can, with one fresh Boolean [b] selecting
   which side of [c] the sum falls on, and the row's own attainable range as the
   big-M constant (so the unselected side is vacuous rather than merely large):

       L = min over declared domains of sum a_i x_i
       U = max over declared domains of sum a_i x_i

       row A:   sum a_i x_i  -  (U - c + 1) b   <=   c - 1
       row B:   sum a_i x_i  -  (c + 1 - L) b   >=   L

   b = 0 makes A say [sum <= c-1] and B say [sum >= L], which is vacuous; b = 1
   makes B say [sum >= c+1] and A say [sum <= U], vacuous. So the pair is exactly
   [sum <> c] projected onto the model's own variables, and b is determined by any
   solution rather than free (which is what keeps [conclusion SAT] working: search
   hands veripb the model variables' literals only, and whichever of A/B is tight
   unit-propagates b for it -- checked against the checker, not assumed).

   When c is outside [L, U] the disequality is vacuously true and both rows come out
   vacuous of their own accord (the big-M constant goes non-positive and each row
   degenerates to a bound the range already guarantees); there is no special case
   here and none is wanted, for the reason [Compile]'s ground-constraint comment
   gives -- a special case is a place the .opb and the propagator can disagree.

   Both rows go through [add_int_lin_le], so both are ordinary [>=] lines and the
   [=]-counts-as-two trap (PROOF-FORMAT section 2a's Traps, [Opb.n_checker_constraints])
   is not in
   play: [add_int_lin_ne] adds exactly two to [n_constraints] and to the [f] count.
   --------------------------------------------------------------------------- *)

(* The literals of the clause "x <> value", over the order encoding, given the
   variable's *declared* bounds. [[]] is the false clause and means the declared
   domain is the single value [value].

   Takes the bounds rather than reading them from a [t] so that a propagator can
   call it with the declared bounds it froze at construction time (docs/DECISIONS.md
   D-0010 requires that freezing, because the store no longer holds them once
   anything has narrowed the domain) -- the same reason [Order_reason]'s chain
   helpers in lib/core/prop/ take explicit bounds. [ne_clause] below is the
   [t]-reading wrapper for callers that are already on the proof side. *)
let ne_clause_lits ~name ~decl_lo ~decl_hi value =
  if decl_lo > decl_hi then invalid_arg "Encoding.ne_clause_lits: empty declared domain";
  if value < decl_lo || value > decl_hi then
    invalid_arg
      (Printf.sprintf "Encoding.ne_clause_lits: %d is outside %s's declared domain %d..%d"
         value name decl_lo decl_hi);
  (if value > decl_lo then [ Lit.negate (Lit.ge name value) ] else [])
  @ if value < decl_hi then [ Lit.ge name (value + 1) ] else []

(* "x <> value" for a variable this encoding has declared. *)
let ne_clause t x value =
  let v = find t x in
  ne_clause_lits ~name:x ~decl_lo:v.lo ~decl_hi:v.hi value

(* ---------------------------------------------------------------------------
   all_different_int as pairwise disequality CLAUSES over the order encoding (M4-T1)
   ---------------------------------------------------------------------------

   One .opb row per (unordered pair of variables, shared declared value):

       x <> v  \/  z <> v        i.e.   ~x_ge_v \/ x_ge_(v+1) \/ ~z_ge_v \/ z_ge_(v+1)

   spelled with [ne_clause_lits] on each side, so the constant halves drop at the
   declared bounds exactly as they do for `int_ne`.

   WHY NOT [add_int_lin_ne] PER PAIR, which is the obvious reuse and was the first
   shape tried. Two reasons, and the second is the one that decided it:

   1. Size. The big-M pair is 2 rows plus a fresh Boolean per pair, but each row is a
      full-width order-encoding expansion of `x - z`; the clause form is one row per
      shared value, each of at most four literals, and no auxiliary variable at all.

   2. **The Hall justification has to recover a per-value at-most-one line, and it has
      to recover it by [pol].** From this clause form the recovery is five ids and one
      division (lib/core/prop/alldiff.ml, [pair_amo]); from the big-M pair it is a
      derivation that must first re-establish "x_eq_v pins every rung of x's ladder",
      which is the variable's whole declared width, twice, per pair, per value. The
      cheap route there is a [rup], and when this was decided a [rup] was exactly what
      must NOT be in this derivation: lib/core/search.ml's [rests_on_a_clause] routed
      any root conflict whose derivation rested on an [Explanation.Clause] the D-0022
      way (a clause conflict is not its own contradiction, so the root closed on the
      empty clause), so `conclusion UNSAT` would cite the empty clause and every [pol]
      in the Hall tree would be decorative (the same trap D-0057 and D-0060 met for
      reification and arithmetic). A derivation nothing checks is not evidence, and
      this row exists to produce evidence. That routing has since been removed (every
      root conflict now closes on its trace, M8-bits-encoding-T5, D-0131); the size
      argument of point 1 and the five-id recovery stand on their own.

   Faithfulness is the same argument [ne_clause_lits] already makes: "x <> v" as a
   clause over order literals introduces no name and no channelling, so the .opb still
   speaks only about the model's own variables and a [conclusion SAT] assignment over
   them decides every row. A pair whose two variables are both declared fixed at [v]
   yields the EMPTY clause, which is the false row -- the right answer, and the same
   degeneracy [ne_clause_lits]'s own header records.

   Returns, for each pair and value, the id of that row, keyed by the two variable
   names in the order given and the value. The caller (lib/flatzinc/compile.ml) hands
   the list to the propagator, which names the ids with [Explanation.Model_row].

   WHICH FORM AN all_different GETS (D-0272 amendment, D-0385, the ONE place it is decided,
   [alldiff_per_value] below). The per-value rows of [add_all_different_amo] are the
   default (`amo`, since D-0385) for every scope; these pairwise rows are used under
   `pairs` for every scope, under `auto` (the default from D-0272's amendment to D-0385)
   for a scope whose pairwise table has at most [alldiff_threshold] rows, and under
   `--e2e` whatever the setting (lib/flatzinc/compile.ml). The table's size is known before
   any row is written: it is sum_v C(K_v, 2) over the values v held by K_v of the scope's
   declared domains, the number of (pair, shared value) rows this function would write.
   Why per-value by default (D-0385): with proof, at equal nodes, the at-most-one
   inductions over pairs are most of the proof run on the all_different families
   (D-0384), and the per-value rows solve about twice as fast with proofs about half the
   size; veripb's unit propagation runs longer without the pairwise clauses on some
   families (D-0272 amendment: up to 2.36 times at equal nodes, measured on 2026-11-28)
   and shorter on others, and D-0385's seeded campaign on the verified count decided.
   [alldiff_threshold]'s value and its measurement: D-0272 amendment. *)
let add_all_different t (names : string list) : ((string * string * int) * cid) list =
  let rec pairs = function
    | [] -> []
    | x :: rest -> List.map (fun z -> (x, z)) rest @ pairs rest
  in
  List.concat_map
    (fun (x, z) ->
      let vx = find t x and vz = find t z in
      let lo = Stdlib.max vx.lo vz.lo and hi = Stdlib.min vx.hi vz.hi in
      List.init
        (Stdlib.max 0 (hi - lo + 1))
        (fun i ->
          let v = lo + i in
          let lits =
            ne_clause_lits ~name:x ~decl_lo:vx.lo ~decl_hi:vx.hi v
            @ ne_clause_lits ~name:z ~decl_lo:vz.lo ~decl_hi:vz.hi v
          in
          ((x, z, v), add_constraint t (Opb.clause lits))))
    (pairs names)

(* ---------------------------------------------------------------------------
   The DEFAULT: all_different_int as one row per VALUE (M18-coverage-T9, D-0271, D-0385)
   ---------------------------------------------------------------------------

   Used for every scope under BAGUETTE_ALLDIFF_ROWS=amo (the default since D-0385) and for
   a scope whose pairwise table exceeds [alldiff_threshold] under `auto`; the rule is
   [alldiff_per_value], stated in [add_all_different]'s header (D-0272 amendment, D-0385).

   THE RULE. Per value v held by the declared domains of K_v >= 2 of the scope's
   variables P_v, ONE .opb row

       sum_{x in P_v} ne(x, v)  >=  K_v - 1        ne(x, v) = ~x_ge_v + x_ge_(v+1)

   where ne(x, v) is [ne_clause_lits] read as a SUM: the constant halves drop at the
   declared bounds as they do in the pairwise clause, and a variable declared fixed at v
   contributes nothing (so two of them make the row false, as their pairwise clause was
   the empty one). Under the order ladder (x_ge_(v+1) -> x_ge_v, in the .opb) ne(x, v)
   is 0 or 1 and is 1 exactly when x <> v, so the row says "at most one of P_v equals
   v": linear in the order literals although [x = v] is not one literal. Faithful in the
   sense [ne_clause_lits] states: no new name, and a [conclusion SAT] assignment over the
   model's own variables decides it. Count: one row per shared value instead of one per
   pair and shared value, 2 sum_x |decl(x)| literals at most (whirlpool d29: 841 rows
   for 297 M).

   WHAT IS CITED. The Hall derivation (lib/core/prop/alldiff.ml) wants the at-most-one
   over the DIRECT literals, sum_{x in S} ~x_eq_v >= |S| - 1 for S in P_v. [start_proof]
   derives it once per value, for S = P_v ([derive_value_amo]), and [value_amo_id]
   hands its id out; alldiff narrows it to S, or rests rup pairs on it (alldiff.ml). *)
(* [type alldiff_rows] is defined with [type config] above; the rule reads
   [config.alldiff_rows] and [config.alldiff_threshold]. *)

(* [default_alldiff_threshold] is defined with [default_config] above. *)

(* The values held by two or more of [ivs]'s declared ranges, ascending, by a sweep
   over the ranges' ends rather than a walk of their union (two wide disjoint ranges
   share nothing and cost nothing). *)
let shared_values (ivs : (int * int) list) =
  let ev =
    List.sort compare (List.concat_map (fun (lo, hi) -> [ (lo, 1); (hi + 1, -1) ]) ivs)
  in
  let rec go acc depth = function
    | [] -> List.rev acc
    | (p, d) :: rest ->
        let depth = depth + d in
        let acc =
          match rest with
          | (q, _) :: _ when depth >= 2 && q > p ->
              let rec push acc v = if v >= q then acc else push (v :: acc) (v + 1) in
              push acc p
          | _ -> acc
        in
        go acc depth rest
  in
  go [] 0 ev

(* The number of rows [add_all_different] would write for [names]: sum_v C(K_v, 2), by the
   same sweep over the declared ranges' ends as [shared_values], so it costs the number of
   scope variables and not the width or the number of pairs. *)
let pairwise_rows t (names : string list) =
  let ev =
    List.sort compare
      (List.concat_map
         (fun x ->
           let iv = find t x in
           [ (iv.lo, 1); (iv.hi + 1, -1) ])
         names)
  in
  let rec go acc depth = function
    | [] -> acc
    | (p, d) :: rest ->
        let depth = depth + d in
        let acc =
          match rest with
          | (q, _) :: _ when depth >= 2 && q > p ->
              acc + ((q - p) * (depth * (depth - 1) / 2))
          | _ -> acc
        in
        go acc depth rest
  in
  go 0 0 ev

(* THE RULE (see [add_all_different]'s header): does this scope get the per-value rows? *)
let alldiff_per_value t (names : string list) =
  match t.config.alldiff_rows with
  | Pairs -> false
  | Amo -> true
  | Auto -> pairwise_rows t names > t.config.alldiff_threshold

let add_all_different_amo t (names : string list) : amo_family =
  let vs = List.map (fun x -> (x, find t x)) names in
  let rows =
    List.map
      (fun v ->
        let holders = List.filter (fun (_, iv) -> iv.lo <= v && v <= iv.hi) vs in
        let terms =
          List.concat_map
            (fun (x, iv) ->
              List.map
                (fun l -> (1, l))
                (ne_clause_lits ~name:x ~decl_lo:iv.lo ~decl_hi:iv.hi v))
            holders
        in
        (v, add_constraint t (Opb.ge terms (List.length holders - 1))))
      (shared_values (List.map (fun (_, iv) -> (iv.lo, iv.hi)) vs))
  in
  let fam = { af_index = t.n_amo_fams; af_names = names; af_rows = rows } in
  t.amo_fams_rev <- fam :: t.amo_fams_rev;
  t.n_amo_fams <- t.n_amo_fams + 1;
  fam

(* D-0396: an all_different an `inverse` implies, given per-value at-most-one lines
   derived from the channel rows ([derive_channel_amo]) in place of the pairwise root
   lemmas. No .opb row is added: the family's [af_rows] is empty and its values are
   [cs_values], which must be every value two or more of the scope's declared domains
   hold (the values lib/core/prop/alldiff.ml may ask [value_amo_id] for). The caller
   (compile.ml's stage 2) guarantees what the derivation needs: the scope's variables and
   the other array's are disjoint, every value has a cell [cs_other v], and the direct
   encoding of each scope variable is requested. *)
let add_channel_amo t (cs : channel_spec) : amo_family =
  let fam =
    { af_index = t.n_amo_fams; af_names = Array.to_list cs.cs_names; af_rows = [] }
  in
  t.chan_fams_rev <- (fam, cs) :: t.chan_fams_rev;
  t.n_amo_fams <- t.n_amo_fams + 1;
  t.n_chan_fams <- t.n_chan_fams + 1;
  fam

(* The values [add_all_different_amo] writes a row for, exposed for [add_channel_amo]'s
   caller: those two or more of [names]' declared ranges hold. *)
let shared_values_of t (names : string list) =
  shared_values
    (List.map
       (fun x ->
         let iv = find t x in
         (iv.lo, iv.hi))
       names)

(* The direct at-most-one line of [fam] at [v], once [start_proof] has derived it;
   [None] before it, and for a value no two of the scope hold. *)
let value_amo_id t (fam : amo_family) v = Hashtbl.find_opt t.amo_ids (fam.af_index, v)

(* The least and greatest values [sum a_i x_i] can take over the declared domains.
   Zero coefficients contribute nothing, as everywhere else in this module. *)
let linear_span t terms =
  List.fold_left
    (fun (lo, hi) (a, x) ->
      if a = 0 then (lo, hi)
      else
        let v = find t x in
        if a > 0 then (lo + (a * v.lo), hi + (a * v.hi))
        else (lo + (a * v.hi), hi + (a * v.lo)))
    (0, 0) terms

(* A name for an auxiliary Boolean that no FlatZinc identifier can collide with,
   either as this module's own key or as the .opb name [Lit.sanitize] gives it.

   The key cannot collide because '$' is not a FlatZinc identifier character
   (lib/flatzinc/lexer.ml's [is_ident_start]/[is_ident_char]). The .opb name can, in
   principle -- [sanitize] maps '$' to '_', so "$ne0" and a variable actually called
   "_ne0" would both be "_ne0" -- and a silent collision there would merge two
   variables' literals inside [Opb.normalise], which is exactly the failure
   [Compile.check_name_collisions] exists to prevent for model variables. So the
   candidate is checked against every declared variable's sanitised name and bumped
   until it is free. That check is sound only because every model variable is
   declared before any row is posted, which lib/flatzinc/compile.ml's header states
   as a requirement of its own and which [add_int_lin_le] already relies on. *)
let fresh_aux_name t prefix =
  let rec go i =
    let cand = Printf.sprintf "$%s%d" prefix i in
    if Names.mem t.ints cand || Names.mem t.taken (Lit.sanitize cand) then go (i + 1)
    else (
      t.n_aux <- i + 1;
      cand)
  in
  go t.n_aux

(* The two rows of [sum a_i x_i <> rhs], as [Opb.t] values, together with the name of
   the auxiliary Boolean they share. Exposed separately from [add_int_lin_ne] for the
   same reason [expand_int_lin_le] is exposed separately from [add_int_lin_le]: so a
   caller -- or a test -- can look at the rows before they are committed to the .opb.

   The aux variable must already be declared (as a bool, i.e. the order encoding on
   [0, 1], D-0007) when this is called; [add_int_lin_ne] is what declares it. *)
let expand_int_lin_ne t terms rhs ~aux =
  let l, u = linear_span t terms in
  let big_a = u - rhs + 1 in
  let big_b = rhs + 1 - l in
  let row_a = expand_int_lin_le t (terms @ [ (-big_a, aux) ]) (rhs - 1) in
  (* D-0278: [row_a] is alive while [row_b] is built, so [check_row] counts it. Only a
     row past the floor is measured (its length is a walk). *)
  let held =
    match row_a.Opb.terms with
    | [] -> 0
    | ts ->
        let k = List.length ts in
        if k >= !row_check_floor then k * words_per_row_literal else 0
  in
  row_held := held;
  (* sum >= L + big_b * b  is  -sum + big_b * b <= -L. *)
  let row_b =
    Fun.protect
      ~finally:(fun () -> row_held := 0)
      (fun () ->
        expand_int_lin_le t
          (List.map (fun (a, x) -> (-a, x)) terms @ [ (big_b, aux) ])
          (-l))
  in
  (row_a, row_b)

(* Post [sum a_i x_i <> rhs] as two model constraints and hand back both ids, in the
   order they appear in the .opb: (A, B) with A the [sum <= c-1] side. Terms are
   (coefficient, integer-variable-name) pairs, the same shape [add_int_lin_le] takes.

   Declares the auxiliary Boolean as a side effect, so this must be called while the
   .opb is still being built, and the returned ids obey I-X5 like any others. A
   caller that wants the rows without the side effect wants [expand_int_lin_ne]. *)
(* The [int_lin_ne] half of M1-T32's precondition. Its A/B pair is the worst of the
   four arithmetic paths lib/core/checked.ml's header sizes the cap against (path 4),
   so it is the one place where checking only the base row would not be enough.

   Checked here rather than inside [expand_int_lin_ne] for two reasons: that function
   is the inspect-before-committing form, like [expand_int_lin_le] (see the header);
   and this runs before [fresh_aux_name] mints anything, so a refused row leaves no
   auxiliary Boolean declared behind it.

   The auxiliary is a bool on [0, 1], so its contribution to both magnitudes is just
   |coefficient| -- which is why the two augmented rows can be measured before the
   aux exists. That mirrors [expand_int_lin_ne]'s own construction; the two must agree
   about the big-M constants, so the formulas are written the same way round. *)
let check_lin_ne_computable t terms rhs ~what =
  check_lin_le_computable t terms rhs ~what;
  let s, w = row_magnitudes t terms in
  let l, u =
    List.fold_left
      (fun (lo, hi) (a, x) ->
        if a = 0 then (lo, hi)
        else
          let v = find t x in
          if a > 0 then (Arith.add lo (Arith.mul a v.lo), Arith.add hi (Arith.mul a v.hi))
          else (Arith.add lo (Arith.mul a v.hi), Arith.add hi (Arith.mul a v.lo)))
      (0, 0) terms
  in
  let big_a = Arith.add (Arith.sub u rhs) 1 in
  let big_b = Arith.sub (Arith.add rhs 1) l in
  let fits ~big ~rhs' =
    let s = Arith.add s (Arith.abs big) and w = Arith.add w (Arith.abs big) in
    ignore (Arith.add (Arith.add (Arith.abs rhs') s) w : int)
  in
  try
    (* row A:  sum a_i x_i - big_a * aux <= rhs - 1 *)
    fits ~big:big_a ~rhs':(Arith.sub rhs 1);
    (* row B:  -sum a_i x_i + big_b * aux <= -L *)
    fits ~big:big_b ~rhs':(Arith.neg l)
  with Unrepresentable why ->
    raise
      (Unrepresentable
         (Printf.sprintf
            "%s: the disequality's A/B pair does not fit in a 63-bit int (%s). See \
             docs/DECISIONS.md D-0029 and lib/core/checked.ml's envelope, path 4 -- this \
             pair is the widest arithmetic the .opb ever performs."
            what why))

let add_int_lin_ne t terms rhs =
  check_lin_ne_computable t terms rhs ~what:"Encoding.add_int_lin_ne";
  let aux = fresh_aux_name t "ne" in
  declare_bool t aux;
  let row_a, row_b = expand_int_lin_ne t terms rhs ~aux in
  let id_a = add_constraint t row_a in
  let id_b = add_constraint t row_b in
  (id_a, id_b)

(* ---------------------------------------------------------------------------
   A CHOICE group: selector rows and the clause over them (M8-bits-encoding-T3, D-0134
   sections 2.1 and 2.4)
   ---------------------------------------------------------------------------

   [add_choice t ~rows ~pick] posts, for each [(terms, big_m, rhs)], a fresh selector
   Boolean `$mxN` and the row  terms + big_m * b_i <= rhs  (through [add_int_lin_le],
   so a bits term is its bits and an order term its ladder), then the clause
   b_1 + ... + b_n >= 1, and registers the group for [assignment_lits]. It returns the
   rows' ids in order and the clause's id. The selectors are .opb-only like `_neN`: no
   propagator searches on them, a pruning derives through them (lib/core/prop/maxmin.ml's
   selector shape) and a solution lists them. [big_m >= 1] is the caller's arithmetic;
   a row whose selector does not occur in it would leave the selector free and is
   refused here. *)
let add_choice t ~(rows : ((int * string) list * int * int) list) ~pick =
  if rows = [] then invalid_arg "Encoding.add_choice: an empty choice group";
  let posted =
    List.map
      (fun (terms, big_m, rhs) ->
        if big_m < 1 then invalid_arg "Encoding.add_choice: a selector coefficient < 1";
        let sel = fresh_aux_name t "mx" in
        declare_bool t sel;
        let id = add_int_lin_le t (terms @ [ (big_m, sel) ]) rhs in
        (sel, id))
      rows
  in
  let sels = List.map fst posted in
  let clause =
    add_constraint t (Opb.ge (List.map (fun s -> (1, Lit.bool_true s)) sels) 1)
  in
  t.choices_rev <- { ch_sels = sels; ch_pick = pick } :: t.choices_rev;
  t.n_choices <- t.n_choices + 1;
  (List.map snd posted, clause)

(* ---------------------------------------------------------------------------
   Reified variables, and the two doors a definition can come through (M3-T1)
   ---------------------------------------------------------------------------

   A *reified variable* is a Boolean [b] that stands for a condition [C]:

       b  <->  C

   D-0007 already says what [b] is: a FlatZinc [var bool] is the order encoding on
   [0, 1], one PB variable [b_ge_1], and "b is true" is [Lit.bool_true b]. Reification
   introduces NO new naming scheme (section 3's standing warning) -- a reifier is an
   ordinary Boolean, and that is deliberate: it means every existing propagator,
   [assignment_lits], and every [pol] operand already knows how to talk about one.

   The equivalence is two PB rows. With [C] normalised to  sum a_i l_i >= k  (all
   a_i > 0, [Opb.normalise]) and  A = sum a_i:

     FWD   b -> C        sum a_i l_i  +  k ~b        >= k
     BWD   C -> b        sum a_i ~l_i +  (A-k+1) b   >= A-k+1

   FWD reads: with b true the ~b term vanishes and C is asserted; with b false the term
   pays the whole right-hand side and the row is vacuous. BWD is FWD applied to the
   negation of C, which for a normalised row is  sum a_i ~l_i >= A-k+1. The two
   big-M constants are the smallest that work, which matters: a bigger one is still
   sound but weakens what a propagator can derive from the row by cutting planes.

   [k <= 0] and [k > A] are refused ([Reif_constant]). Such a condition is constant on
   the coefficients alone, so "b <-> C" is not a reification at all, it is a fixed
   Boolean -- and the two rows degenerate (FWD stops mentioning b). The caller decides
   what a fixed Boolean means in its model; this module will not guess. The check is
   SYNTACTIC, over the normalised row: a condition that is constant only because of the
   order ladder is not caught here and does not need to be, since the rows stay correct.

   ---------------------------------------------------------------------------
   The two doors, and why there are two
   ---------------------------------------------------------------------------

   [add_reif]     puts FWD and BWD in the .opb, eagerly, as model rows.
   [define_reif]  puts them in the .pbp, lazily, as two [red] lines.

   They share [reif_rows], so the two cannot disagree about the encoding. Which door a
   definition comes through is NOT a matter of taste:

   * A reified constraint the FlatZinc model states -- [int_le_reif(x, y, b)] -- is
     MODEL information about a bool [b] the model also uses elsewhere. It goes in the
     .opb. [red] cannot introduce it, and the checker is the one that says so: [red]
     preserves satisfiability OF THE DATABASE, so it can only add what the database
     already entails up to the witness. If [b_ge_1] occurs in any row already loaded,
     the witness [b_ge_1 -> 0] has to discharge that row under the substitution, and
     for a model that genuinely constrains b it cannot. veripb refuses it, and
     test/unit/test_proof.ml performs that refusal rather than describing it.

   * A condition the model never named -- one a propagator wants to carry as a single
     literal mid-search -- has no row to sit in, because the .opb was written before
     the propagator ran. That is [define_reif]'s case, and it is the same shape as the
     direct encoding above: lazy, introduced by [red], retired by its own ids.

   [define_reif] therefore has a PRECONDITION, and it is not a style rule: the reifier
   must be FRESH -- not mentioned by any row already in the .opb, nor by the objective.
   [Reif_not_fresh] is raised before a single line is written. The exception exists so
   that a caller reaching for the wrong door finds out here, with the variable's name in
   hand, instead of reading a redundance goal failure out of a checker log.

   ---------------------------------------------------------------------------
   Order of the two [red] lines
   ---------------------------------------------------------------------------

   FWD first, under the witness [b_ge_1 -> 0]; BWD second, under [b_ge_1 -> 1]. This is
   the same rule [ensure_direct] states for the channelling clauses and for the same
   reason. FWD is satisfied outright by b -> 0, and when it goes in first nothing else
   in the database mentions b, so it raises no goal. BWD is satisfied by b -> 1, and the
   one goal it does raise -- FWD under b -> 1, which is C itself -- is discharged by
   BWD's own negation: negating BWD forces b to 0 and leaves exactly C. Swapping the
   two witnesses makes veripb reject the definition, which is also performed rather than
   described.

   Deletion: the caller holds the [reif] value and owes [reif_ids] to invariant I-X2,
   exactly as the caller of [Writer.pol] owes the id it receives. There is no registry
   and no idempotence -- unlike [ensure_direct], which is keyed on a variable, a
   definition is keyed on a CONDITION, and the module has no notion of two conditions
   being the same one. Defining the same condition twice is two definitions and two
   deletions.

   The exceptions are declared here rather than with the others at the top of the file
   so that this whole feature is one contiguous block: several sessions edit this file
   at once, and a block appends where a scattered edit conflicts. *)

(* The condition is constant on its coefficients alone, so [b] is fixed; the bool is
   the value it is fixed to. *)
exception Reif_constant of string * bool

(* [define_reif] was asked to define a reifier that already occurs in the .opb. Use
   [add_reif]: see the header. *)
exception Reif_not_fresh of string

(* The condition mentions the reifier. b <-> C(b) is not a definition. *)
exception Reif_in_condition of string

(* A reifier that is declared but is not a bool on [0, 1] (D-0007). *)
exception Reif_not_boolean of string * int * int

(* A definition, and the two ids that are its whole substance: [r_fwd] is what a
   propagator cites to derive the condition from the reifier, [r_bwd] the reverse. *)
type reif = { r_name : string; r_fwd : cid; r_bwd : cid }

let reif_name r = r.r_name
let reif_lit r = Lit.bool_true r.r_name
let reif_fwd r = r.r_fwd
let reif_bwd r = r.r_bwd

(* Every id the definition minted, for invariant I-X2. *)
let reif_ids r = [ r.r_fwd; r.r_bwd ]

(* A reifier name this encoding has not used. Shares [fresh_aux_name]'s counter with
   the disequality auxiliaries, which only ever increases, so a name handed out once is
   never handed out twice. *)
let fresh_reif_name t = fresh_aux_name t "reif"
let reif_pbvar reifier = (Lit.bool_true reifier).Lit.v

(* Does [reifier]'s Boolean occur in anything already committed to the .opb? *)
let reif_occurs t reifier =
  let bv = reif_pbvar reifier in
  let target = Lit.var_name bv in
  let in_terms terms =
    List.exists (fun (_, (l : Lit.t)) -> String.equal (Lit.var_name l.Lit.v) target) terms
  in
  (* By rendered name, as before: [Occurs] is keyed on exactly that (M7-T27 (b)). *)
  Occurs.mem t.occurs bv
  || match t.objective with None -> false | Some o -> in_terms o.Opb.obj_terms

(* The two rows of  reifier <-> cond,  as [Opb.constr] values. Exposed on its own for
   the reason [expand_int_lin_le] is: a caller -- or a test -- can look at the rows
   before either door commits them. Pure; it touches no encoding state, which is what
   lets the .opb door and the .pbp door share it. *)
let reif_rows ~reifier ~cond =
  if Opb.relation cond = Opb.Eq then
    invalid_arg
      "Encoding.reif_rows: an `=` condition is two constraints and cannot be reified as \
       one pair. Reify the two inequalities separately.";
  let c = Opb.normalise cond in
  let terms = Opb.terms c and k = Opb.rhs c in
  let b = Lit.bool_true reifier in
  let bname = Lit.var_name b.Lit.v in
  if List.exists (fun (_, (l : Lit.t)) -> String.equal (Lit.var_name l.Lit.v) bname) terms
  then raise (Reif_in_condition reifier);
  (* [Opb.normalise] leaves every coefficient strictly positive, so A is the largest
     value the left-hand side can take and 0 the smallest. *)
  let big_a = List.fold_left (fun acc (a, _) -> Arith.add acc a) 0 terms in
  if k <= 0 then raise (Reif_constant (reifier, true));
  if k > big_a then raise (Reif_constant (reifier, false));
  let k' = Arith.add (Arith.sub big_a k) 1 in
  let fwd = Opb.ge ((k, Lit.negate b) :: terms) k in
  let bwd =
    Opb.ge ((k', b) :: List.map (fun (a, (l : Lit.t)) -> (a, Lit.negate l)) terms) k'
  in
  (fwd, bwd)

(* The reifier is a bool (D-0007). Declare it if it is new; refuse it if it is declared
   as something else, because then [b_ge_1] is one rung of a longer ladder and the two
   rows above would be saying something other than what the caller means. *)
let ensure_reif_bool t reifier =
  match Names.find_opt t.ints reifier with
  | None -> declare_bool t reifier
  | Some v ->
      if not (v.lo = 0 && v.hi = 1) then raise (Reif_not_boolean (reifier, v.lo, v.hi))

(* The .opb door: the model says  reifier <-> cond.  Returns the two ids, FWD first. *)
let add_reif t ~reifier ~cond =
  ensure_reif_bool t reifier;
  let fwd, bwd = reif_rows ~reifier ~cond in
  let id_f = add_constraint t fwd in
  let id_b = add_constraint t bwd in
  (id_f, id_b)

let add_int_lin_le_reif t terms rhs ~reifier =
  check_lin_le_computable t terms rhs ~what:"Encoding.add_int_lin_le_reif";
  add_reif t ~reifier ~cond:(expand_int_lin_le t terms rhs)

(* The .pbp door: introduce  reifier <-> cond  as two [red] lines. See the header for
   the freshness precondition and for why the order of the two is not free. *)
let define_reif t w ~reifier ~cond =
  (* Every refusal happens before the first line is written, so a rejected definition
     leaves neither the encoding nor the proof file changed. *)
  let fwd, bwd = reif_rows ~reifier ~cond in
  if reif_occurs t reifier then raise (Reif_not_fresh reifier);
  ensure_reif_bool t reifier;
  let bv = reif_pbvar reifier in
  let origin = Printf.sprintf "reif %s" reifier in
  Writer.comment w "definition of the reifier %s" reifier;
  let r_fwd = Writer.red w ~origin ~witness:[ (bv, Writer.Zero) ] fwd in
  let r_bwd = Writer.red w ~origin ~witness:[ (bv, Writer.One) ] bwd in
  { r_name = reifier; r_fwd; r_bwd }

(* The same, for a condition given as  sum a_i x_i <= rhs  over declared variables.
   [check_lin_le_computable] guards it for the reason [add_int_lin_le] is guarded: a
   row whose arithmetic wrapped states something other than the caller posted, and a
   .pbp line is no safer to get wrong than a .opb one. *)
let define_reif_int_lin_le t w ~reifier terms rhs =
  check_lin_le_computable t terms rhs ~what:"Encoding.define_reif_int_lin_le";
  define_reif t w ~reifier ~cond:(expand_int_lin_le t terms rhs)

let retire_reif w r = Writer.delete_many w (reif_ids r)

(* ---------------------------------------------------------------------------
   The same two rows as [int_lin_le] rows, which a propagator can cite (M3-T2, built
   through the reification dispatcher of M3-T4)
   ---------------------------------------------------------------------------

   [add_reif] above posts FWD and BWD as [Opb.constr] values built by [reif_rows] --
   literals and big-M constants, assembled here. That is the right shape for
   [define_reif] (a [red] body is literals) and the wrong one for M3-T2, because a
   propagator does not cite a row by rebuilding it: [Linear] cites [Model_row row_id]
   and reproduces the row from *integer terms and a right-hand side* ([Linear.pb_row], the
   row PB conflict analysis resolves (M2-L6; D-0054 separates such a row from a proof
   line), which test_learn.ml pins against every row the suite compiles).

   So a reified propagator needs the two rows as ordinary [int_lin_le] rows. They are:

     FWD   sum a_i x_i  +  K  b  <=  rhs + K       K  = hi - rhs
     BWD  -sum a_i x_i  -  K' b  <=  -rhs - 1      K' = rhs + 1 - lo

   where [(lo, hi)] is [linear_span] of the condition over the DECLARED domains. Read
   FWD: at b = 1 it is the condition; at b = 0 it is `sum <= hi`, which every
   assignment satisfies. Read BWD: at b = 0 it is `sum >= rhs + 1`, the negation; at
   b = 1 it is `sum >= lo`, vacuous. Both big-Ms are the smallest that work, for the
   reason [reif_rows] gives: a bigger one is sound but weakens what a [pol] over the
   row can cut.

   **These are not a second encoding of reification -- they are the SAME two rows.**
   Expand FWD through [expand_int_lin_le] and normalise, and you get exactly
   [reif_rows]'s FWD, coefficient for coefficient: the reifier is a bool on [0, 1]
   (D-0007) whose single rung carries the whole big-M, and the normalised degree of
   the condition IS [hi - rhs]. test/unit/test_proof.ml performs that comparison on
   both rows rather than leaving this paragraph to be believed -- if the two ever drift
   the .opb door would be saying two different things, which is precisely what
   [reif_rows] was made pure and shared to prevent.

   [Reif_constant] is raised on the same condition [reif_rows] raises it on, and from
   the same numbers: [K <= 0] is a condition the declared domains already entail, and
   [K' <= 0] one they already refute. A caller that wants to keep such a model posts
   the reifier's value as a unit row instead -- lib/flatzinc/compile.ml does exactly
   that, because a FlatZinc model is entitled to say something trivially true. *)

(* [vac] is the value of [reifier] at which the row must say nothing. *)
let guard_row terms rhs ~reifier ~big_m ~vac =
  if vac = 1 then (terms @ [ (Arith.neg big_m, reifier) ], rhs)
  else (terms @ [ (big_m, reifier) ], Arith.add rhs big_m)

(* The two big-M constants of  reifier <-> (sum a_i x_i <= rhs),  smallest first as
   above. Pure: it reads declared bounds and computes, and commits nothing. *)
let reif_big_m t terms rhs =
  let lo, hi = linear_span t terms in
  (Arith.sub hi rhs, Arith.add (Arith.sub rhs lo) 1)

(* The .opb door for a model-stated [int_lin_le_reif], as two int_lin_le rows.
   Returns [(fwd_id, bwd_id, k_fwd, k_bwd)]: the ids to cite and the two big-Ms, which
   the caller needs to build the [Linear.t] that cites them -- the propagator's terms
   must be the row's terms or the citation names a constraint it cannot reproduce. *)
let add_int_lin_le_reif_rows t terms rhs ~reifier =
  check_lin_le_computable t terms rhs ~what:"Encoding.add_int_lin_le_reif_rows";
  ensure_reif_bool t reifier;
  let k_fwd, k_bwd = reif_big_m t terms rhs in
  if k_fwd <= 0 then raise (Reif_constant (reifier, true));
  if k_bwd <= 0 then raise (Reif_constant (reifier, false));
  let neg = List.map (fun (a, x) -> (Arith.neg a, x)) terms in
  let f_terms, f_rhs = guard_row terms rhs ~reifier ~big_m:k_fwd ~vac:0 in
  let b_terms, b_rhs =
    guard_row neg (Arith.sub (Arith.neg rhs) 1) ~reifier ~big_m:k_bwd ~vac:1
  in
  let fwd_id = add_int_lin_le t f_terms f_rhs in
  let bwd_id = add_int_lin_le t b_terms b_rhs in
  (fwd_id, bwd_id, k_fwd, k_bwd)

(* ---------------------------------------------------------------------------
   The equality family: four rows, and why it is not two
   ---------------------------------------------------------------------------

   `b <-> (sum = c)` is not one reification of one inequality, and D-0053 (the record
   on reification's two doors) says so:
   it needs both directions of the equality under [b], and the DISEQUALITY under
   [~b]. The four rows, with [pos] saying whether [b] means "= c" ([int_eq_reif]) or
   "<> c" ([int_ne_reif]):

     LE   sum a x <= c          guarded, vacuous when the equality side is off
     GE  -sum a x <= -c         guarded likewise
     A    sum a x <= c - 1 + big_a * ne_aux    guarded, vacuous when the
     B   -sum a x <= -c - 1 + big_b * ~ne_aux  disequality side is off

   A and B are [expand_int_lin_ne]'s own pair with one more guard term, and the
   auxiliary Boolean is the same .opb-only one a plain [int_lin_ne] uses: nothing
   propagates over it. LE and GE are cited by the enforce-hold face, so their ids come
   back; since M8-bits-encoding-T3 (D-0134 section 8) A and B come back too, with their
   big-Ms, because over a BITS scope the disequality face's nogood is DERIVED through
   them (lib/core/prop/reif_lin_eq.ml), as lib/core/prop/ne.ml derives through the
   unguarded pair. The guard term on the reifier is [-big] in A and B when [pos] (the
   disequality side speaks at b = 0) and [+big] otherwise; that is [guard_row]'s rule,
   and the caller reads it from [pos] rather than from a second copy of the numbers.

   **Why no [p] and [q].** D-0053 left open where the `p <-> (sum<=c)`,
   `q <-> (sum>=c)`, `b <-> p /\ q` decomposition's two fresh reifiers should live.
   The answer taken here is that they are not needed: the only thing the conjunction
   buys is the direction `(sum = c) -> b`, and A/B already carry it -- they are the
   contrapositive `~b -> (sum <> c)` written as PB rows, which is what
   [add_int_lin_ne] has done since M1-T9. Two fresh reifiers would also have to be
   fresh *store* variables, since something must propagate them, and
   bin/main.ml's [assignment_values] rejects any solver variable outside the model's
   own -- so the decomposition is not merely redundant here, it is not reachable
   without a change on the other side of that bridge. *)
type eq_reif_rows = {
  le_id : cid;
  ge_id : cid;
  k_le : int;
  k_ge : int;
  a_id : cid;
  b_id : cid;
  big_a : int;
  big_b : int;
}

let add_int_lin_eq_reif t terms rhs ~reifier ~pos =
  check_lin_ne_computable t terms rhs ~what:"Encoding.add_int_lin_eq_reif";
  ensure_reif_bool t reifier;
  let lo, hi = linear_span t terms in
  let k_le0 = Arith.sub hi rhs and k_ge0 = Arith.sub rhs lo in
  let big_a = Arith.add k_le0 1 and big_b = Arith.add k_ge0 1 in
  (* The declared domains already settle the equality: this is not a reification and
     the caller decides what a fixed Boolean means in its model, exactly as
     [reif_rows] refuses a constant condition. *)
  if k_le0 < 0 || k_ge0 < 0 then raise (Reif_constant (reifier, not pos));
  if k_le0 = 0 && k_ge0 = 0 then raise (Reif_constant (reifier, pos));
  (* One direction of the equality may still be entailed on its own -- `hi = rhs` makes
     `sum <= rhs` free -- and then the smallest big-M is zero, which would make the
     guard TERM vanish and leave a row saying something unconditionally. One is the
     smallest big-M that still has a guard term to cut against, and the row it produces
     is `sum <= rhs` under the literal and `sum <= rhs + 1` without it, both of which
     every assignment the declared domains allow already satisfies. *)
  let k_le = Stdlib.max 1 k_le0 and k_ge = Stdlib.max 1 k_ge0 in
  let neg = List.map (fun (a, x) -> (Arith.neg a, x)) terms in
  (* The equality side is asserted at [b = 1] iff [pos]; so it must be vacuous at the
     other value, and the disequality side at [pos]'s own. *)
  let vac_eq = if pos then 0 else 1 in
  let vac_ne = 1 - vac_eq in
  let le_terms, le_rhs = guard_row terms rhs ~reifier ~big_m:k_le ~vac:vac_eq in
  let ge_terms, ge_rhs = guard_row neg (Arith.neg rhs) ~reifier ~big_m:k_ge ~vac:vac_eq in
  let aux = fresh_aux_name t "ne" in
  declare_bool t aux;
  let a_terms, a_rhs =
    guard_row
      (terms @ [ (Arith.neg big_a, aux) ])
      (Arith.sub rhs 1) ~reifier ~big_m:big_a ~vac:vac_ne
  in
  let b_terms, b_rhs =
    guard_row (neg @ [ (big_b, aux) ]) (Arith.neg lo) ~reifier ~big_m:big_b ~vac:vac_ne
  in
  (* A degenerate side is a row nothing can be derived from and every assignment
     satisfies; it is posted anyway, because the .opb is the artefact a `conclusion SAT`
     is checked against and a missing row there is a relaxation of the model. *)
  let le_id = add_int_lin_le t le_terms le_rhs in
  let ge_id = add_int_lin_le t ge_terms ge_rhs in
  let a_id = add_int_lin_le t a_terms a_rhs in
  let b_id = add_int_lin_le t b_terms b_rhs in
  { le_id; ge_id; k_le; k_ge; a_id; b_id; big_a; big_b }

(* ---------------------------------------------------------------------------
   Views: [s * x + k] over a declared variable, or a constant (M4-T0)
   ---------------------------------------------------------------------------

   A view is [s * x + k] over a DECLARED base variable, or a constant. It has no
   declaration of its own, no ladder, no Boolean and no name: see lib/proof/lit.ml's
   "Views" section for the decision and what the alternative costs.

   This is the committing side of that rendering, in the sense encoding.ml's header
   means: the pure transform lives in [Lit], and the trimming to [Holds]/[Fails] at
   the base's DECLARED bounds happens here, because here is where the declaration is
   known. That split is not cosmetic -- it is what makes a view's [cond] come out of
   the same two comparisons a plain variable's does, rather than out of a second
   copy of them that can drift.

   A constant is not a special case of anything below it. [Const c >= n] is decided
   by comparing two integers, which is what [ge] does for a declared variable whose
   bounds happen to coincide; the constant simply has no ivar to look it up in. It
   never reaches [find], so it is never [Undeclared], and it contributes nothing to
   the .opb -- which is the whole point of admitting constants here rather than
   declaring a width-1 variable for each of them. *)
type view = Const of int | View of string * Lit.affine

let view_of_var x = View (x, Lit.identity)
let view_const c = Const c

(* [v + k] and [-v], flattened: a view of a view is a view (Lit.shift / Lit.flip). *)
let view_shift v k =
  match v with
  | Const c -> Const (Arith.add c k)
  | View (x, a) -> View (x, { a with Lit.offset = Arith.add a.Lit.offset k })

let view_negate = function
  | Const c -> Const (Arith.neg c)
  | View (x, a) ->
      View (x, { Lit.negated = not a.Lit.negated; Lit.offset = Arith.neg a.Lit.offset })

(* The declared bounds of a view, in the view's own units. Used by a caller that has
   to state a view's declared range -- D-0010's chains are measured against the
   DECLARED bound, and for a view that bound is the image of the base's. *)
let view_domain t = function
  | Const c -> (c, c)
  | View (x, a) ->
      let lo, hi = domain t x in
      let l = Lit.apply a lo and h = Lit.apply a hi in
      if a.Lit.negated then (h, l) else (l, h)

(* The translation, in checked arithmetic. [n - offset] is the only subtraction a
   view rendering performs, and a wrapped one would silently name a DIFFERENT
   literal -- the exact failure D-0029 records, one layer down: the .opb row and the
   solver would agree on a name neither of them means. So it raises, like every
   other arithmetic on this side of the module (I-X8's discipline, no wrapped
   arithmetic in the .opb, applied to a name rather than to a row). *)
let view_base_value a n = Arith.sub n a.Lit.offset

let view_ge t v value =
  match v with
  | Const c -> if c >= value then Holds else Fails
  | View (x, a) ->
      let d = view_base_value a value in
      if a.Lit.negated then le t x (Arith.neg d) else ge t x d

let view_le t v value =
  match v with
  | Const c -> if c <= value then Holds else Fails
  | View (x, a) ->
      let d = view_base_value a value in
      if a.Lit.negated then ge t x (Arith.neg d) else le t x d

let view_gt t v value = view_ge t v (Arith.add value 1)
let view_lt t v value = view_le t v (Arith.sub value 1)

(* [=] and [<>] on a view are the base's, at the translated value: the direct
   encoding a view needs is the BASE's direct encoding, and asking for one the base
   does not have raises [No_direct_encoding] naming the base -- which is the
   variable the caller would have to introduce it for. *)
let view_eq t v value =
  match v with
  | Const c -> if c = value then Holds else Fails
  | View (x, a) ->
      let d = view_base_value a value in
      eq t x (if a.Lit.negated then Arith.neg d else d)

let view_ne t v value =
  match view_eq t v value with
  | Holds -> Fails
  | Fails -> Holds
  | Cond l -> Cond (Lit.negate l)

(* The internals the unit tests reach (the interface says so). *)
module For_tests = struct
  module Arith = Arith

  let occurs_count t = t.occurs.Occurs.count
  let renamed_rev t = t.renamed_rev
  let max_direct_values = max_direct_values
  let find = find
  let vars = vars
  let n_constraints = n_constraints
  let constraints = constraints
  let bits_note = bits_note
  let order_note = order_note
  let lin_le_note = lin_le_note
  let objective = objective
  let max_order_width = max_order_width
  let set_warn_sink = set_warn_sink

  (* The configuration a caller that passes none gets ([implicit_config]): a suite sets it
     once (the eight that run on the order encoding) or around one test. *)
  let default () = !implicit_config
  let set_default c = implicit_config := c
  let update_default f = implicit_config := f !implicit_config

  let with_default f k =
    let saved = !implicit_config in
    implicit_config := f saved;
    Fun.protect ~finally:(fun () -> implicit_config := saved) k

  let limit_string = limit_string
  let widest_width = widest_width
  let heap_words_now = heap_words_now
  let words_of_mb = words_of_mb
  let mb_of_words = mb_of_words
  let rebaseline = rebaseline
  let heap_estimate = heap_estimate
  let heap_overrun = heap_overrun
  let heap_read_live = heap_read_live
  let resident_refuses = resident_refuses
  let words_per_direct_value = words_per_direct_value
  let words_per_row_literal = words_per_row_literal
  let row_check_floor = row_check_floor
  let bit_terms = bit_terms
  let hole_id = hole_id
  let has_direct = has_direct
  let eq = eq
  let ensure_direct = ensure_direct
  let derive_at_least_one = derive_at_least_one
  let derive_at_most_one = derive_at_most_one
  let retire_direct = retire_direct
  let has_atom = has_atom
  let direct_requested = direct_requested
  let assignment_lits_of = assignment_lits_of
  let n_root_lemmas = n_root_lemmas
  let expand_int_lin_le_by_steps = expand_int_lin_le_by_steps
  let distinct_owners = distinct_owners
  let expand_int_lin_le = expand_int_lin_le
  let row_magnitudes = row_magnitudes
  let shared_values = shared_values
  let reif_lit = reif_lit
  let reif_fwd = reif_fwd
  let reif_bwd = reif_bwd
  let reif_ids = reif_ids
  let reif_rows = reif_rows
  let add_reif = add_reif
  let add_int_lin_le_reif = add_int_lin_le_reif
  let define_reif = define_reif
  let define_reif_int_lin_le = define_reif_int_lin_le
  let retire_reif = retire_reif
  let reif_big_m = reif_big_m
  let view_of_var = view_of_var
  let view_shift = view_shift
  let view_negate = view_negate
  let view_domain = view_domain
  let view_gt = view_gt
  let view_eq = view_eq
  let view_ne = view_ne
end
