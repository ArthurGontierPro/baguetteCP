(* Writing the .pbp proof file.

   This module owns the constraint-id counter. The rule is: an id you receive is an id
   you are responsible for deleting (invariant I-X2). OCaml cannot enforce that
   statically, so [audit] mode tracks live ids and asserts the set is empty at
   [conclusion]. Enable with BAGUETTE_PROOF_AUDIT=1.

   What the audit set contains: the ids handed back by rule emission. The model
   constraints loaded by [f] are *not* in it. ARCHITECTURE section 6 words the
   obligation as "an id you received is an id you are responsible for deleting", and
   nobody receives a model-constraint id -- they are fixed by the .opb. Deleting them
   would be legal but pointless. [model_ids] still lists them, for a caller that does want
   to retire them.

   What this interface enforces (M22-review-T8, D-0293): [t] is abstract, so no module
   outside writer.ml reads or writes the id counter, the live-id table or the level
   tags; the line assembly is hidden. The mutation knobs live in test/unit/mutation.ml
   since M22-review-T9 (D-0296) and reach the writer through ONE door, [hook], which only
   [For_tests.create_hooked] fills. The syntax notes and how a line is assembled are in
   writer.ml. *)

type cid = int

module Pol : sig
  type t =
    | Id of cid
    | Axiom of Lit.t
    | Add of t * t
    | Mul of t * int
    | Div of t * int
    | Sat of t
    | Weaken of t * Lit.pbvar

  val id : cid -> t
  val axiom : Lit.t -> t
  val add : t -> t -> t
  val mul : t -> int -> t
  val div : t -> int -> t
  val saturate : t -> t
  val weaken : t -> Lit.pbvar -> t
  val sum : t list -> t
  val lin_comb : (int * cid) list -> t
  val write_with : Text.t -> (cid -> string) option -> t -> int
  val write_labelled : Text.t -> t -> int
  val to_string_cited : cite:(cid -> string) -> t -> string
  val tokens : t -> int
end

type hook = {
  banner : string;
  on_pol : citable:(unit -> cid list) -> origin:(unit -> string) -> Pol.t -> Pol.t;
      (** [citable] is the ids a step may cite: the model rows and the live derived ids *)
  on_claim : origin:(unit -> string) -> Opb.constr -> Opb.constr;
}
(** The test hook (M22-review-T9, D-0296): what a mutation lane may do to the proof the
    real writer writes. [on_pol] rewrites every `pol` before it is written, [on_claim]
    every [rup]/[red] claim, and [banner] is stamped on the proof as an unconditional
    `DELIBERATELY CORRUPTED PROOF` comment. A writer [create] built has none, and cannot
    be given one. *)

type stop_verdict =
  | Nothing_known
  | Floor_and_incumbent of { floor : int; incumbent : int option }
      (** A proof being written. Abstract: the id counter, the live set and the level tags are
    this module's alone, so every id is handed out by [fresh], a rule, or [red] and taken
    back by [delete] (I-X2). *)

type t

val create :
  ?comments:bool -> ?audit:bool -> ?null:bool -> ?origins:bool -> out_channel -> t
(** [~origins:false] (D-0391): the audit keeps every live id but not its [origin] thunk, so a
    failed audit names a leaked id by number and level only. The default, [true], keeps
    them. *)

val auditing : t -> bool
val is_null : t -> bool
val last_id : t -> cid

type shape_stats = {
  n_pol : int;
  n_rup : int;
  pol_tokens : int;
  pol_tokens_max : int;
  pol_widest : string;
}

val shape_stats : t -> shape_stats
val live_ids : t -> cid list
val is_live : t -> cid -> bool
val is_finished : t -> bool
val time_emission : bool ref
val emitted_us : unit -> int
val emitted_lines : unit -> int
val when_idle : t -> (unit -> unit) -> unit
val idle : t -> bool
val guarded : t -> (unit -> 'a) -> 'a
val comment : t -> ('a, out_channel, unit, unit, unit, unit) format6 -> 'a
val fresh_lazy : t -> origin:(unit -> string) -> cid
val fresh : t -> origin:string -> cid
val e2e_soli : (int -> string) option ref
val header : ?e2e_prefix:string -> t -> n_model_constraints:cid -> unit
val set_level : t -> int -> unit
val current_level : t -> int
val with_level : t -> int -> (unit -> 'a) -> 'a
val wipe_level : t -> int -> unit

val retag : t -> cid -> int -> unit
(** [retag t id l] moves the live derived id [id] to level [l]: [wipe_level l'] for
    [l' <= l] deletes it from now on, and at level 0 only an explicit [delete] does
    (D-0336, the CDCL loop's saved trail). Refused for an id this writer holds no tag for. *)

val tag_level : t -> cid -> int option
(** The level a live derived id is tagged at, [None] when it has no tag. *)

val pol_lazy : t -> origin:(unit -> string) -> Pol.t -> cid
val pol : t -> origin:string -> Pol.t -> cid
val rup_lazy : t -> origin:(unit -> string) -> Opb.constr -> cid
val rup : t -> origin:string -> Opb.constr -> cid

val rup_ladder_half :
  t -> origin:string -> name:string -> bounds:int * int -> v:int -> b1:bool -> cid

val rup_clause_lazy : t -> origin:(unit -> string) -> Lit.t list -> cid

val origins_on : bool
(** BAGUETTE_PROOF_ORIGINS is set (D-0386): every id's origin is rendered and written, so
    a caller may afford a richer origin (D-0397: the trace line names its propagator). *)

val rup_clause_hinted_lazy :
  t -> origin:(unit -> string) -> hints:cid list -> Lit.t list -> cid
(** [rup_clause_lazy] with a hint list (D-0393): `rup <clause> : ~ <hints> ;`, checked by
    propagating the negated clause and then the listed lines in order, nothing else. The
    caller guarantees the lines suffice and are live. *)

val reuse_enabled : t -> bool
(** This writer has the trace-line pool (D-0386): BAGUETTE_TRACE_REUSE is a positive number
    of dormant lines and the writer was not made inside [For_tests.without_reuse]. *)

val rup_clause_reusable :
  ?hints:cid list -> t -> origin:(unit -> string) -> key:int array -> Lit.t list -> cid
(** [rup_clause_lazy] through the trace-line pool (D-0386, writer.ml's [pool]): [key] is
    the clause's fingerprint ([Justify.reuse_key]). A line of the
    same clause that a backjump made dormant comes back retagged to the current level and
    nothing is written. The array is kept: the caller must not mutate it afterwards.
    [?hints] writes a new line as [rup_clause_hinted_lazy] does (D-0393); a revived line
    needs none. *)

type witness_value = Zero | One | To of Lit.t

val red :
  t -> origin:string -> witness:(Lit.pbvar * witness_value) list -> Opb.constr -> cid

(* [red] with its origin rendered only if read (the audit, the mutation hook), D-0384. *)
val red_lazy :
  t ->
  origin:(unit -> string) ->
  witness:(Lit.pbvar * witness_value) list ->
  Opb.constr ->
  cid

val delete_many : t -> cid list -> unit
val delete : t -> cid -> unit
val pol_concluding_lazy : t -> origin:(unit -> string) -> claim:Opb.constr -> Pol.t -> cid
val pol_concluding : t -> origin:string -> claim:Opb.constr -> Pol.t -> cid
val improving : t -> origin:string -> Lit.t list -> cid

exception Audit_failed of string

type verdict =
  | Sat of Lit.t list
  | Unsat of cid option
  | Bounds of {
      lower : int option;
      lower_id : cid option;
      upper : int option;
      upper_assignment : Lit.t list;
    }
  | No_conclusion

val conclusion : ?output:string -> ?audit:bool -> t -> verdict -> unit

(* D-0313: from now on [conclusion t (Sat _)] cuts the proof back to the end of its
   header before writing `sol`, since `conclusion SAT` rests on that line alone.
   [truncate n] shortens the file under the writer's channel to [n] bytes
   ([Unix.ftruncate]; this library does not link [unix]) and says whether it could: on
   [false] nothing is cut. No other verdict cuts, nor does a proof whose header is an
   [--e2e] prefix. Not called, the writer keeps every line. *)
val solution_only : t -> truncate:(int -> bool) -> unit
val interrupted_verdict : t -> verdict
val set_stop_verdict : t -> (unit -> stop_verdict) -> unit
val has_incumbent : t -> bool
val conclude_interrupted : t -> unit

(** {2 Rules and readers no module calls today}
    Kept exported for the callers they were written for; nothing in lib/, bin/ or test/
    uses them at M22-review-T8 (D-0293). *)

val model_ids : t -> int list
val level_marker : int -> string
val implied : t -> origin:string -> hint:int -> Opb.constr -> cid
val delete_core : t -> cid -> unit
val core : t -> int list -> unit

val objective_update :
  t -> origin:string -> [< `Diff | `New ] -> (int * Lit.t) list -> cid

(** Internals the unit tests reach; nothing in lib/ or bin/ may use them. *)
module For_tests : sig
  val create_hooked : ?comments:bool -> ?audit:bool -> hook:hook -> out_channel -> t

  val without_reuse : (unit -> 'a) -> 'a
  (** [f ()] with every writer made inside it without the trace-line pool (D-0387): for a
      lane that stages a deletion the pool would turn into a dormant line. *)

  val cite : 'a -> int -> string
  val live_count : t -> int
  val objective_ids : t -> cid list
  val rule : t -> string -> unit
  val tag_of : t -> cid -> int option
  val strip_label : string -> string
  val rule_body : string -> string
  val level_of_line : string -> int option
  val opens_level : int -> string -> bool
  val rup_clause : t -> origin:string -> Lit.t list -> cid
  val solution : t -> Lit.t list -> unit
  val solution_excluding : t -> origin:string -> Lit.t list -> cid
end
