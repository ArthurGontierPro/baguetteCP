(* The backtrackable domain store: the current domain of every variable, the TRAIL of
   every change made to them, and the decision-level marks into that trail.

   The mutators. A propagator changes a domain only through [set_lo], [set_hi], [remove]
   and [fix], and each takes ONE [Reason.justified]: the facts the pruning read (its
   reason), the derivation that convinces the checker (its justification) and the bound
   it concludes. All four go through [apply], which pushes a trail [entry] recording the
   old and new domain, those three halves, and the propagator instance that made the
   change (stamped from the slot the engine sets around each run, so no mutator takes an
   id; see [with_running]). Every change therefore carries its explanation (invariant
   I-P4, enforced by the mutators' types: none takes an optional reason).

   One more mutator, the BULK RULE ([remove_interior], D-0268): several interior values
   of one variable removed by ONE entry, with one reason shared by every value and a
   derivation per value ([removal_explanation] reads it). It is the run of [remove]
   entries a Single_row propagator would push with the same reason, merged; the comment
   at [remove_interior] goes through every reader of an entry and how it is answered.
   Element's result pruning uses it, where it pushed 15 million entries of 650 bytes for
   one declared gap (D-0265). Since D-0269 [Trace] writes ONE line per maximal run of
   consecutive values such an entry removed, `~x_ge_a \/ x_ge_(b+1)`, instead of one per
   value, which is a second obligation on a caller (stated at [remove_interior]).

   Backtracking. A level mark records where the trail and the explanation arena stood
   when the level opened; [backtrack] pops entries back to it, writing each entry's [old]
   domain back. Three trail invariants (docs/INVARIANTS.md) hold:
     I-T1  [backtrack_to l] restores every domain to exactly its state when level [l]
           was opened;
     I-T2  trail entries are ordered by level, so the level marks are monotone;
     I-T3  every live entry's explanation index resolves in the arena (no orphan
           reasons), because the mark rewinds the arena with the trail.

   What this interface enforces (M22-review-T8, D-0293). [t] is abstract: no module
   outside store.ml reads or writes its arrays, the trail or the marks except through
   the functions below ([names], [trail_mark_at] are the two readers that replaced
   direct field reads in clause.ml and trace.ml). [entry] and [conflict] are private:
   every module reads their fields, only this file builds them, and an entry's one
   mutable field, [cites], is written through [set_cites] alone ([Analysis]'s memo).
   [history] is abstract. The per-function comments stay at the definitions in
   store.ml. *)

val no_prop : int
val no_support : int

type entry = private {
  var : Var.t;
  old : Domain.t;
  now : Domain.t;
  why : Explanation.Arena.id;
  reason : Reason.t;
  concludes : Reason.fact option;
  prop : int;
  ahead : bool;
  sup_lo : int;
  sup_hi : int;
  pos : int;
  per_value : (int -> Explanation.t) option;
  mutable cites : int array option;
}

type t

type conflict = private {
  c_prop : int;
  c_why : Explanation.t;
  c_reason : Reason.t;
  c_ahead : bool;
}

type outcome = Unchanged | Changed | Conflict of conflict

val dummy_entry : entry
val create : names:Baguette_proof.Name_tbl.key array -> domains:Domain.t array -> t
val n_vars : t -> int
val get : t -> int -> Domain.t

val n_unfixed : t -> int
(** The UNFIXED SET (D-0376): the variables whose domain is not fixed, kept by the store
    from the trail's own writes. [n_unfixed] counts them, [next_unfixed t i] is the
    smallest at index [i] or above ([-1] when there is none), and [unfixed_vars] is all of
    them in index order, the array a scan of every domain for [not (Domain.is_fixed d)]
    gives. *)

val next_unfixed : t -> int -> int

val unfixed_words : t -> int
(** The set's words: word [w] holds variables [32w] to [32w + 31], bit [b] set iff
    variable [32w + b] is unfixed. For a reader that walks the set inline. *)

val unfixed_word : t -> int -> int
val unfixed_vars : t -> int array
val name : t -> int -> string
val level : t -> int
val lo_support : t -> int -> int
val hi_support : t -> int -> int
val hi_below : t -> int -> int -> int
val lo_at_least : t -> int -> int -> int
val trail_length : t -> int
val run_as : t -> int -> ('a -> 'b) -> 'a -> 'b
val with_running : t -> int -> (unit -> 'a) -> 'a
val deriving_ahead : t -> (unit -> 'a) -> 'a
val var_index_named : t -> Baguette_proof.Name_tbl.key -> int
val var_named : t -> Baguette_proof.Name_tbl.key -> int option
val name_rep : t -> int -> int
val at_root : t -> int -> bool
val conflict : t -> Reason.justified -> conflict
val unattributed_conflict : t -> Explanation.t -> conflict
val set_lo : t -> Var.t -> int -> Reason.justified -> outcome
val set_hi : t -> Var.t -> int -> Reason.justified -> outcome
val remove : t -> Var.t -> int -> Reason.justified -> outcome
val fix : t -> Var.t -> int -> Reason.justified -> outcome

val remove_interior :
  t -> Var.t -> int array -> Reason.t -> justify:(int -> Explanation.t) -> outcome

val new_level : t -> unit
val register_low_water : t -> int
val take_low_water : t -> int -> int
val backtrack : t -> unit
val level_marks : t -> int list
val explanation : t -> entry -> Explanation.expl
val removal_explanation : t -> entry -> int -> Explanation.expl
val trail_entry : t -> int -> entry
val establishes : entry -> is_lower:bool -> value:int -> bool
val var_support : t -> int -> is_lower:bool -> value:int -> int
val bound_support : t -> before:int -> int -> is_lower:bool -> value:int -> int
val remover : t -> before:int -> var:Var.t -> int -> entry option
val settled_over_lo : Domain.t -> cur:int -> int list
val settled_over_hi : Domain.t -> cur:int -> int list
val lo_reasons : t -> Var.t -> Explanation.expl list
val hi_reasons : t -> Var.t -> Explanation.expl list

type history

val history : t -> history
val history_name : history -> int -> string
val history_upto : history -> int
val check_history : history -> unit

(* Whether the trail still holds every entry the history saw, unchanged ([check_history]
   without the raise); [Pb]'s since-last-run wake asks it (D-0287). *)
val history_live : history -> bool
val lo_support_at : history -> int -> int
val hi_support_at : history -> int -> int
val lo_at : history -> int -> int
val hi_at : history -> int -> int
val lo_reasons_at : history -> Var.t -> Explanation.expl list
val hi_reasons_at : history -> Var.t -> Explanation.expl list
val remover_at : history -> var:Var.t -> int -> entry option
val removal_explanation_at : history -> entry -> int -> Explanation.expl
val at_root_at : history -> int -> bool
val level_of_index : t -> int -> int
val is_level_start : t -> int -> bool
val explanation_at : history -> entry -> Explanation.expl

val to_string : t -> string
(** A readable dump of every domain, for debugging. *)

val names : t -> string array
(** Every variable's name, by index (the store's own array: do not mutate it). *)

val last_created_names : unit -> string array
(** The [names] array of the store [create] made last, compared by physical equality with
    [names t] to tell whether [t] is that store (D-0390: [Justify.create] ties the predicate
    it installs in lib/core/prop/linear.ml to the store of its own model). *)

val trail_mark_at : t -> int -> int
(** The trail length at which level mark [k] was set. *)

val set_cites : entry -> int array -> unit
(** [Analysis.cites_of]'s memo of what the entry's reason cites. *)

(** Internals the unit tests reach; nothing in lib/ or bin/ may use them. *)
module For_tests : sig
  val hi_below_walk : t -> int -> int -> int
  val lo_at_least_walk : t -> int -> int -> int
  val reasons : t -> Explanation.Arena.t
  val running : t -> int
  val memo_size : int
  val memo_slot : string -> int
  val var_named_scan : t -> String.t -> int option
  val root_holds : t -> Baguette_proof.Lit.t -> bool
  val drop_page_only_lemmas : Explanation.summand list -> Explanation.summand list
  val agreement_holds : t -> Reason.justified -> bool

  val conclusion_holds :
    t -> int -> old:Domain.t -> now:Domain.t -> Reason.justified -> bool

  val decision_concludes_nothing : Reason.justified -> bool
  val backtrack_to : t -> int -> unit
  val all_fixed : t -> bool
  val snapshot : t -> Domain.t array
  val same_domains : t -> Domain.t array -> bool
  val trail_entries : t -> entry list
  val remover_scan : t -> before:int -> var:Var.t -> int -> entry option
  val created_domain_by_history : t -> int -> Domain.t
  val created_domain : t -> int -> Domain.t
  val check_unfixed : t -> unit
  val is_level_start_by_marks : t -> int -> bool
  val check_invariants : t -> bool
end
