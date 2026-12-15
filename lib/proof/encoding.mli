(* The pseudo-Boolean encoding of a FlatZinc model: which variables exist, which
   encodings they have been given, and the constraints that keep those encodings
   consistent with one another.

   docs/PROOF-FORMAT.md section 3 is normative here (the names are part of the contract),
   and this module is the only place that is allowed to know the shape of the encoding.
   An integer variable gets one of two encodings in the .opb:

   - the *order* encoding: one Boolean `x_ge_v` per value v in (lo, hi], meaning
     `x >= v`, and the LADDER, one clause `x_ge_(v+1) -> x_ge_v` per interior value,
     written eagerly ([declare_int]);
   - the *bits* encoding, for a variable declared wider than `--bits-above W` whose scope
     is eligible: `bit_length (hi - lo)` Booleans `x_bit_i` for the offset `x - lo`, two
     bound rows and NO ladder ([declare_int_bits]). Its order atoms `x_ge_v` keep their
     names and are minted into the .pbp on demand, at level 0, by a `red` pair
     ([ensure_atom]); the rows that mention it carry `a * 2^i` on `x_bit_i`
     ([linear_terms_int_lin_le]). The default is `--bits-above 0`, so every eligible
     variable of width 2 or more is on bits (D-0201), and `--bits-above none` puts every
     variable on the order encoding. The bits arm was designed in D-0130 and built for
     linear rows by M8-bits-encoding-T2 (D-0132).

   What this interface enforces (M22-review-T8, D-0293). [t] is abstract: the
   declaration table, the row sink, the counters and the lemma and choice queues are
   written and read here only. The heap guard's [live] cell, which "nothing else may
   read", is not exported, so nothing else can. 79 helpers are hidden; internals only
   the unit tests reach are under [For_tests]. How each part is built is in
   encoding.ml. *)

type cid = Writer.cid
type cond = Holds | Fails | Cond of Lit.t

exception Undeclared of string
exception Redeclared of string * string
exception Empty_domain of string
exception No_direct_encoding of string
exception Direct_too_large of string * int
exception Width_too_large of string * int * int
exception Hole_out_of_range of string * int
exception Unrepresentable of string
exception Equality_in_opb

type sink_policy = Retain_rows | Stream_rows_to of string | Discard_rows
type alldiff_rows = Auto | Pairs | Amo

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
(** The encoding's configuration (M22-review-T11, D-0297), one immutable value: bin/main.ml
    builds it, [Compile.compile] reads its eligibility half and gives it to [create]. Each
    field is described in encoding.ml. *)

val default_config : config
val default_alldiff_threshold : int

val resolve_config : config option -> config
(** [Some c] is [c]; [None] is [default_config], or what a test suite set with
    [For_tests.set_default]. bin/main.ml always passes one. *)

type amo_family = { af_index : int; af_names : string list; af_rows : (int * cid) list }
type channel_other = Other_var of string | Other_const of int

type channel_spec = {
  cs_names : string array;
  cs_index : int array;
  cs_values : int list;
  cs_other : int -> channel_other;
  cs_rows : int -> int -> cid option * cid option;
}
(** D-0396: an all_different an `inverse` implies, given per-value at-most-one lines
    derived from the channel rows ([add_channel_amo]); each field is described in
    encoding.ml. *)

type t
(** An encoding being built. Abstract: the declaration table, the row sink, the
    counters and the lemma and choice queues are this module's alone. *)

type ivar
(** One declared integer: its bounds, its encoding and the rows minted for it.
    Abstract; only [For_tests.find] hands one out. *)

type dvar
(** A variable's direct encoding (its value literals and their rows). Abstract. *)

val create : ?config:config -> unit -> t
val config : t -> config
val is_declared : t -> string -> bool
val order_width : t -> string -> int
val domain : t -> string -> int * int
val add_constraint : t -> Opb.constr -> int
val add_equality : t -> Opb.term list -> int -> int * int
val set_objective : t -> Opb.objective -> unit
val warn_sink : (string -> unit) ref
val order_width_limit_string : config -> string

exception Bad_limit of string * string

val limit_of_string : what:string -> string -> int option
val bits_above_string : config -> string
val wants_bits : config -> lo:int -> hi:int -> bool
val order_width_exceeds : config -> lo:int -> hi:int -> bool

type cost = {
  c_ladder_clauses : int;
  c_widest : (string * int * int) option;
  c_direct_values : int;
  c_constraints : int;
  c_bits_vars : int;
  c_bits_rows : int;
  c_held_back : (string * int) list;
  c_choices : int;
}

val cost : t -> cost
val note_held_back : t -> String.t -> unit

type atom_stats = {
  a_atoms : int;
  a_links : int;
  a_bridges : int;
  a_bound_lines : int;
  a_bits_prunings : int;
  a_bits_ladder : int;
  a_bits_rup : int;
}

val atom_stats : t -> atom_stats
val note_bits_pruning : t -> unit
val note_bits_ladder : t -> rup:bool -> unit
val heap_limit_mb : int option ref
val exit_resource : int

type overrun = {
  o_what : string;
  o_kind : string;
  o_lo : int;
  o_hi : int;
  o_adds : int;
  o_already : int;
  o_limit : int;
  o_widest : (string * int * int) option;
}

exception Encoding_too_large of overrun
exception Heap_too_large of overrun

val overrun_message : overrun -> string
val heap_message : overrun -> string
val resource_exit : (unit -> unit) ref
val install_heap_guard : ?address_space:int -> unit -> unit
val heap_poll_seconds : float
val poll_heap : unit -> unit
val out_of_memory_message : unit -> string
val words_per_arith_case : int
val words_per_maxmin_value : int

type fit = {
  f_what : string;
  f_why : string;
  f_where : string;
  f_lo : int;
  f_hi : int;
  f_units : int;
  f_per_unit : int;
  f_total : int;
  f_avail : int;
  f_from : string;
}

exception Will_not_fit of fit

type source = Budget of int | Address_space of int | Machine of int

val reserve :
  what:string ->
  why:string ->
  ?where:(unit -> string) ->
  blo:int ->
  bhi:int ->
  units:int ->
  per_unit:int ->
  unit ->
  unit

val reserve_objective : t -> string -> unit
val fit_message : fit -> string
val limits_from_env : config -> config
val current_heap_limit_mb : unit -> int option
val encoding_budget_string : config -> string
val heap_limit_string : unit -> string
val declare_int : t -> string -> lo:int -> hi:int -> unit
val declare_int_with_holes : t -> string -> holes:int list -> lo:int -> hi:int -> unit
val declare_bool : t -> string -> unit
val declare_int_bits : t -> string -> lo:int -> hi:int -> unit
val is_bits : t -> string -> bool
val n_bits_vars : t -> int
val bits_n : t -> string -> int option
val ge : t -> string -> int -> cond
val le : t -> string -> int -> cond
val consistency_id : t -> string -> int -> int option
val consistency_ids : t -> string -> int -> int option
val close_atoms : t -> unit
val order_bridge : t -> Writer.t -> string -> int -> b1:bool -> cid
val ensure_atom : t -> Writer.t -> string -> int -> cid * cid
val atom_neighbour : t -> string -> int -> below:bool -> (int * cid) option
(* D-0397: the minted atom of bits variable [x] adjacent to the minted atom [v], below or
    above, with the id of the link line between the two ([~x_ge_v \/ x_ge_u] below,
    [~x_ge_w \/ x_ge_v] above); [None] when there is none. *)

val bound_lines : t -> Writer.t -> string -> cid * cid
val request_direct : ?where:(unit -> string) -> t -> string -> unit
val direct_lo_id : t -> string -> int -> cid option
val direct_hi_id : t -> string -> int -> cid option
val direct_fwd_id : t -> string -> int -> cid option
val at_least_one_id : t -> string -> cid option
val assignment_lits : t -> (string * int) list -> Lit.t list
val write_opb : ?comments:string list -> t -> out_channel -> unit
val add_root_lemma : t -> Opb.constr -> unit

type lemma = int

val add_cited_lemma : t -> Opb.constr -> lemma
val root_lemma_id : t -> lemma -> Writer.cid option
val e2e_on : t -> bool
val e2e_begin : t -> name:string -> E2e.spec -> unit
val e2e_end : t -> unit
val e2e_objective : t -> string -> sign:int -> unit
val e2e_copy : t -> copy:string -> orig:string -> unit
val e2e_flag : t -> var:string -> cake:string -> unit
val e2e_guard : t -> var:string -> x:string -> at:int -> pos:bool -> unit
val start_proof : t -> Writer.t -> unit

val at_start_proof : t -> (Writer.t -> unit) -> unit
(** [at_start_proof t f]: run [f w] at the end of [start_proof t w], after the root lemmas,
    under every writer (the null one of --no-proof included). Callbacks run in the order
    they were registered; none registered, nothing runs and no byte moves. Asked by
    agent-cumul for cumulative's capacity rows derived in the proof (M25-gap-T3 stage 3). *)

val linear_terms_int_lin_le : t -> (int * string) list -> (int * Lit.t) list * int
val add_int_lin_le : t -> (int * string) list -> int -> int
val ne_clause_lits : name:string -> decl_lo:int -> decl_hi:int -> int -> Lit.t list
val ne_clause : t -> string -> int -> Lit.t list
val add_all_different : t -> string list -> ((string * string * int) * cid) list
val alldiff_per_value : t -> string list -> bool
val add_all_different_amo : t -> string list -> amo_family
val value_amo_id : t -> amo_family -> int -> Writer.cid option

val add_channel_amo : t -> channel_spec -> amo_family
(** D-0396: register an inverse's stage-2 scope whose per-value at-most-one lines
    [start_proof] derives from the channel rows, one `pol` a value; no .opb row. *)

val shared_values_of : t -> string list -> int list
(** The values two or more of the declared ranges of [names] hold, in increasing order. *)

val add_int_lin_ne : t -> (int * string) list -> int -> int * int

val add_choice :
  t ->
  rows:((int * string) list * int * int) list ->
  pick:((string -> int) -> int) ->
  int list * int

exception Reif_constant of string * bool
exception Reif_not_fresh of string
exception Reif_in_condition of string
exception Reif_not_boolean of string * int * int

type reif = { r_name : string; r_fwd : cid; r_bwd : cid }

val add_int_lin_le_reif_rows :
  t -> (int * string) list -> int -> reifier:string -> int * int * int * int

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

val add_int_lin_eq_reif :
  t -> (int * string) list -> int -> reifier:string -> pos:bool -> eq_reif_rows

type view = Const of int | View of string * Lit.affine

val view_const : int -> view
val view_ge : t -> view -> int -> cond
val view_le : t -> view -> int -> cond

(** {2 Readers and rules no module calls today}
    Kept exported for the callers they were written for; nothing in lib/, bin/ or test/
    uses them at M22-review-T8 (D-0293). *)

val direct_values_limit_string : config -> string
val gt : t -> string -> int -> cond
val lt : t -> string -> int -> cond
val ne : t -> string -> int -> cond
val retire_all_direct : t -> Writer.t -> unit

val hole_atom_lit : string -> int -> int -> Lit.t
(** BAGUETTE_HOLE_FACTS (M25-gap-T4, D-0325): the value literal [x_eq_a] ([a = b]) or the
    interval literal [x_in_a_b] ([a < b]) of an order variable, defined in the .pbp at
    level 0 the first time it is named, by three [red] lines (encoding.ml). Nothing while
    the switch is at [bounds]. *)

val ensure_hole_atom : ?run:bool -> t -> Writer.t -> string -> int -> int -> unit
val atoms_closed : t -> bool
val e2e_stats : t -> (int * int * int * int * int * int * int) option
val reif_name : reif -> string
val fresh_reif_name : t -> string
val view_lt : t -> view -> int -> cond

(** Internals the unit tests reach; nothing in lib/ or bin/ may use them. *)
module For_tests : sig
  module Arith : sig
    val fail : ('a, unit, string, 'b) format4 -> 'a
    val neg : int -> int
    val abs : int -> int
    val add : int -> int -> int
    val sub : int -> int -> int
    val small : int
    val mul : int -> int -> int
  end

  val occurs_count : t -> int
  val renamed_rev : t -> string list
  val max_direct_values : int
  val find : t -> string -> ivar
  val vars : t -> string list
  val n_constraints : t -> int
  val constraints : t -> Opb.constr list
  val bits_note : string -> lo:int -> hi:int -> n:int -> string
  val order_note : string -> lo:int -> hi:int -> string
  val lin_le_note : (int * string) list -> int -> string
  val objective : t -> Opb.objective option
  val max_order_width : int
  val set_warn_sink : (string -> unit) -> unit
  val default : unit -> config
  val set_default : config -> unit
  val update_default : (config -> config) -> unit
  val with_default : (config -> config) -> (unit -> 'a) -> 'a
  val limit_string : int option -> string
  val widest_width : ('a * int * int) option -> int
  val heap_words_now : unit -> int
  val words_of_mb : int -> int
  val mb_of_words : int -> int
  val rebaseline : unit -> unit
  val heap_estimate : unit -> int
  val heap_overrun : int -> int option
  val heap_read_live : bool ref
  val resident_refuses : limit:int -> resident:int -> size:int -> cap:int option -> bool
  val words_per_direct_value : proof:bool -> int
  val words_per_row_literal : int
  val row_check_floor : int ref
  val bit_terms : string -> int -> (int * Lit.t) list
  val hole_id : t -> string -> int -> cid option
  val has_direct : t -> string -> bool
  val eq : t -> string -> int -> cond
  val ensure_direct : t -> Writer.t -> string -> dvar
  val derive_at_least_one : t -> Writer.t -> string -> Writer.cid
  val derive_at_most_one : t -> Writer.t -> string -> int -> int -> Writer.cid
  val retire_direct : t -> Writer.t -> string -> unit
  val has_atom : t -> string -> int -> bool
  val direct_requested : t -> string list
  val assignment_lits_of : t -> string -> int -> Lit.t list
  val n_root_lemmas : t -> int
  val expand_int_lin_le_by_steps : t -> (int * string) list -> int -> Opb.constr
  val distinct_owners : (int * string) list -> bool
  val expand_int_lin_le : t -> (int * string) list -> int -> Opb.constr
  val row_magnitudes : t -> (int * string) list -> int * int
  val shared_values : (int * int) list -> int list
  val reif_lit : reif -> Lit.t
  val reif_fwd : reif -> cid
  val reif_bwd : reif -> cid
  val reif_ids : reif -> cid list
  val reif_rows : reifier:string -> cond:Opb.constr -> Opb.constr * Opb.constr
  val add_reif : t -> reifier:string -> cond:Opb.constr -> int * int
  val add_int_lin_le_reif : t -> (int * string) list -> int -> reifier:string -> int * int
  val define_reif : t -> Writer.t -> reifier:string -> cond:Opb.constr -> reif

  val define_reif_int_lin_le :
    t -> Writer.t -> reifier:string -> (int * string) list -> int -> reif

  val retire_reif : Writer.t -> reif -> unit
  val reif_big_m : t -> (int * string) list -> int -> int * int
  val view_of_var : string -> view
  val view_shift : view -> int -> view
  val view_negate : view -> view
  val view_domain : t -> view -> int * int
  val view_gt : t -> view -> int -> cond
  val view_eq : t -> view -> int -> cond
  val view_ne : t -> view -> int -> cond
end
