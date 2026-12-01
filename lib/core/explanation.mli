(* Explanations: HOW THE CHECKER IS CONVINCED that a value could be removed -- the
   derivation, as a cutting-planes expression the proof layer renders into `pol` and
   `rup` lines (lib/core/justify.ml does the rendering).

   This is the design centre of the project. Read docs/SPEC.md section 3.3 and
   docs/ARCHITECTURE.md section 4 before changing it.

   A pruning has two halves (D-0026). WHICH FACTS justify it is declarative data in
   lib/core/reason.ml; HOW the checker is convinced is this type. It is higher-order in
   the sense D-0026 settled the open question of D-0003 with: [Combine] with a divisor,
   [Weaken], [Model_row], and [Term (coeff, t)] recursing into another justification --
   an explanation taking explanations as arguments. This type does not double as the
   reason: no propagator projects an [Explanation.t] to get the bound facts a trace line
   negates, and [Store.entry] carries no second, closure-valued reason channel beside it
   (M2-T8 removed it). The one function that looks across the two halves is [owners],
   which exists so that they can be CHECKED against each other instead of kept in
   agreement by a comment.

   Do not add a constructor without a decision record (D-0026 authorises the split, not
   a new constructor), and when one is added, extend [force], [lits] and [to_string]
   rather than adding a catch-all case: the exhaustiveness warning is what will find
   every site that needs updating.

   What this interface enforces (M22-review-T8, D-0293). [t] is private: every module
   matches on it, only the smart constructors below build it, and its mutable fields
   ([line], [cite], a [Combine]'s summands) are written here and through [For_justify]
   alone. [line] is private and [thunk] abstract, so a node's line is built and written by
   [Justify] only, through [For_justify]. Internals only the unit tests reach are under
   [For_tests]. *)

type t = private
  | Decision of Baguette_proof.Lit.t
    (* An assumption the search made: [lit] holds *because we said so*, on this
       branch only. Nothing derives it, so it has no constraint id and can never be
       a [pol] operand -- see explanation.ml's header. *)
  | Clause of {
      mutable lits : Baguette_proof.Lit.t list;
      mutable line : line;
      hid : int;
      mutable cite : summand;
    }
    (* These literals together imply the pruning. Renders to rup. *)
  | Linear of {
      terms : (int * Baguette_proof.Lit.t) list;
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
       [Combine], below -- see explanation.ml's header. *)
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
  | Weaken of (int * Baguette_proof.Lit.t) list
    (* sum of coeff_i * axiom(lit_i): weakens a variable's contribution out of the
       row it is added to. See explanation.ml's header -- never meaningful outside a
       [Combine]'s summand list. *)
  | Defining of int * Baguette_proof.Lit.t
    (* coeff * the id of the line that ESTABLISHES this literal -- the half D-0009 found
       missing (a bound fact in a [pol] is cited by a constraint id, not a literal),
       resolved by [Justify.defining_lit] and always a UNIT line. Cancels the
       same term [Weaken] would and keeps the degree. Like [Weaken], it is not a [t]:
       see explanation.ml's header. *)
  | Linear_term of linear_term
  (* One term of [Linear]'s row, as the snapshot it took of it (M8-bits-encoding-T2,
     D-0132 section 2.4 -- explanation.ml's header says why). Like [Weaken] and
     [Defining] it is not a [t]; it is rendered only inside a [Combine]. *)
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

(* A [Deferred] node's memo cell: abstract outside this file. [is_released] and
   [line_of] read its line; [force] computes its tree. *)
and thunk

(* The line a released thunk's derivation was written as: its constraint id, the
   writer's level when it was written, and what [Justify] needs to tell whether that line
   is still on the page ([epoch], [owner]: its own wipe count and its own identity, so a
   line written through one [Justify.ctx] is never cited by another). This module only
   stores it; [Justify] alone writes it ([For_justify], the type is private) and reads
   it, and [Trace] asks [is_released]. *)
and line = private
  | No_line
  | Line of { cid : int; level : int; epoch : int; owner : int }

type expl = t

type solve_tables
(** The hash-consing table of one solve and its index by level (D-0297): a [Justify.ctx]
    owns one, [For_justify.fresh_tables] makes it, and it is the one every build uses until
    the next is made. *)

val summands_iter : (summand -> unit) -> t -> unit
val summands_exists : (summand -> bool) -> t -> bool
val summands_for_all : (summand -> bool) -> t -> bool
val summands_list : t -> summand list
val hashcons : bool ref
val stats_on : bool
val operand_id : t -> int
val hc_written : t -> int -> unit
val hc_wipe : int -> unit
val set_hashcons : bool -> unit
val producer : int ref
val producer_name : (int -> string) ref
val reuse_epoch : unit -> int
val rebuilds_to : t -> bool
val decision : Baguette_proof.Lit.t -> t
val clause : Baguette_proof.Lit.t list -> t
val built_is_identity : unit -> bool
val fresh_clause : Baguette_proof.Lit.t list -> t
val intern_up_to : int -> unit
val model_row : int -> t
val weaken : (int * Baguette_proof.Lit.t) list -> summand
val defining : int -> Baguette_proof.Lit.t -> summand
val term : int -> t -> summand
val resolve : t list -> t

val linear_term :
  coeff:int -> name:string -> decl_lo:int -> decl_hi:int -> value:int -> t list -> summand

val lt_lit : linear_term -> Baguette_proof.Lit.t option
val lt_width : linear_term -> int
val cite_rows : (int -> int) -> int -> int -> summand list
val expand_rows : t -> summand list
val summand_width : summand -> int
val iter_rows : (int -> unit) -> int -> int -> unit
val combine : summand list -> int -> t
val deferred : (unit -> t) -> t
val same_derivation : t -> t -> bool
val force : t -> t
val reforce : thunk -> t

val line_of : thunk -> line
(** The line a released thunk was written as, or [No_line]. *)

val is_released : thunk -> bool
(** [line_of th <> No_line]: the thunk's derivation is on the page. *)

val summand_count : t -> int
val forget : t -> unit
val owners : t -> String.t list
val to_string : t -> string
val summand_to_string : summand -> string

module Arena : sig
  type id = int
  type t = { mutable items : expl array; mutable len : int }

  val null : id
  val vacant : expl
  val create : ?capacity:int -> unit -> t
  val length : t -> int
  val mem : t -> id -> bool
  val grow : t -> unit
  val add : t -> expl -> id
  val get : t -> id -> expl
  val force_at : t -> id -> expl
  val truncate : t -> int -> unit
  val clear : t -> unit
end

(** The writing of a node's [line] and the release of a thunk: [Justify]'s alone. A
    [line] is private, so no other module can build one, and [t]'s mutable fields are
    private, so no other module can write one; these four functions are the only way, and
    nothing outside lib/core/justify.ml may call them. *)
module For_justify : sig
  val line : cid:int -> level:int -> epoch:int -> owner:int -> line
  val node_line : t -> line
  val set_node_line : t -> line -> unit
  val release : thunk -> line -> unit
  val fresh_tables : unit -> solve_tables
end

(** Internals the unit tests reach; nothing in lib/ or bin/ may use them. *)
module For_tests : sig
  val fresh_model_row : int -> t
  (** A [Model_row] node built fresh, never the interned one [model_row] returns. *)

  val share_from : int ref
  val linear : (int * Baguette_proof.Lit.t) list -> int -> t
  val intern_cap : int
  val intern_below : int ref
  val cut : t -> t -> int -> int -> t
  val lt_axiom_lits : linear_term -> Baguette_proof.Lit.t list
  val is_forced : t -> bool
  val peek : t -> t option
  val lits : t -> Baguette_proof.Lit.t list
  val top_weaken_owners : t -> String.t list
end
