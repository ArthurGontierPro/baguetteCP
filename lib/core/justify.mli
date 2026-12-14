(* Justify: turn an [Explanation.t] into VeriPB proof rules and hand back the id of the
   resulting constraint.

   This lives in [core], not [proof] (docs/ARCHITECTURE.md section 1): the dependency
   direction is [core -> proof], so [proof] cannot see [Explanation] and the bridge has
   to sit on the [core] side of the line, calling down into [Baguette_proof.Writer].

   What this interface enforces (M22-review-T8, D-0293): [ctx] is private, so its claim
   index, interned names and wipe epochs are written here only; a node's line is built
   and written here only ([Explanation.For_justify], whose types make it the only way);
   the 52 helpers the rendering is made of are hidden. How each derivation is written is
   in justify.ml's header. *)

type stated
(** A claim already on the page (the claim index's value). *)

module Claims : sig
  type 'a t
end

module Shapes : sig
  type 'a t
end

module Names : sig
  type 'a t
end

type ctx = private {
  writer : Baguette_proof.Writer.t;
  encoding : Baguette_proof.Encoding.t;
  stated : stated Claims.t;
  mutable pending : (int array * Baguette_proof.Writer.cid) list array;
      (** the deferred claims of the trace lines, by level, each its fingerprint (D-0366,
          justify.ml's "THE DEFERRED CLAIMS"; D-0393) *)
  mutable pending_hi : int;
  mutable stated_by_level : int array list array;
  mutable stated_hi : int;
  names : int Names.t;
  mutable name_of : string array;
  mutable memo_name : string array;
  mutable memo_id : int array;  (** [intern]'s memo by the name's identity (D-0393) *)
  mutable declared : Bytes.t;
  combine_origins : (unit -> string) Shapes.t;
  serial : int;
  mutable epoch : int;
  mutable wiped_at : int array;
  mutable line_hi : int;
  hc_tables : Explanation.solve_tables;
}
(** The rendering context. Private: every module reads [writer] and [encoding] (and may
    read the rest), only [create] builds one, and only this module writes its mutable
    fields (the claim index, the interned names, the wipe epochs). *)

val create : writer:Baguette_proof.Writer.t -> encoding:Baguette_proof.Encoding.t -> ctx

val sort_pairs : int array -> unit
(** The claim key's sort, in place: the pairs [(a.(2i), a.(2i+1))] ascending by their first
    integer, then their second. Exposed for test_justify.ml, which pins its packed long
    path (D-0384) against a reference sort. *)

val writer : ctx -> Baguette_proof.Writer.t
val wipe_level : ctx -> int -> unit
val with_level : ctx -> int -> (unit -> 'a) -> 'a
val state_clause : ctx -> Baguette_proof.Lit.t list -> Baguette_proof.Writer.cid -> unit
val ensure_lit : ctx -> Baguette_proof.Lit.t -> unit

val emit_rup_clause_lazy :
  ?reuse:bool ->
  ?hints:Baguette_proof.Writer.cid list ->
  ctx ->
  origin:(unit -> string) ->
  Baguette_proof.Lit.t list ->
  Baguette_proof.Writer.cid

val emit : ctx -> Explanation.t -> Baguette_proof.Writer.cid

val emit_stating :
  ctx -> claim:Baguette_proof.Opb.constr -> Explanation.t -> Baguette_proof.Writer.cid

val emit_stating_flat :
  ctx -> claim:Baguette_proof.Opb.constr -> Explanation.t -> Baguette_proof.Writer.cid
(** [emit_stating] with every [Combine] and [Deferred] node of the derivation rendered inside
    one `pol` (D-0344): the learned rows of the single PB analysis. *)

val is_bits_derivation : Explanation.t -> bool

val emit_bits_pruning :
  ctx ->
  origin:string ->
  concludes:Reason.fact option ->
  Explanation.t ->
  Baguette_proof.Writer.cid * Baguette_proof.Lit.t list

(** Internals the unit tests reach; nothing in lib/ or bin/ may use them. *)
module For_tests : sig
  val defining_line : ctx -> Baguette_proof.Lit.t list -> Baguette_proof.Writer.cid option
  val defining_lit : ctx -> Baguette_proof.Lit.t -> Baguette_proof.Writer.cid option
  val remembered : ctx -> Explanation.t -> int option

  val emit_rup_clause :
    ctx -> origin:string -> Baguette_proof.Lit.t list -> Baguette_proof.Writer.cid

  val resolve_clause : Explanation.t list -> Baguette_proof.Lit.t list

  val emit_concluding :
    ctx -> concludes:Reason.fact option -> Explanation.t -> Baguette_proof.Writer.cid
end
