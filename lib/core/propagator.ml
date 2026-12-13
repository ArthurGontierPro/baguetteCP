(* The propagator interface: the module type [S] every constraint family implements, and
   [instance], the record the engine actually runs once a propagator has been packed.
   lib/core/prop/linear.ml is the reference implementation; read it next.

   Every propagator MUST document its consistency level in [consistency] and the shape of
   the proof step it emits in its module header, because the consistency level bounds what
   its explanations are allowed to claim (docs/SPEC.md section 3.2, and the table of
   docs/PROOF-FORMAT.md section 4).

   [propagate] runs until it has nothing more to say about its own constraint, then
   returns [Fixpoint]. Three properties are required of it (docs/INVARIANTS.md): it is
   SOUND, removing only values that extend to no solution of its constraint (I-P1);
   CHECKING, so that with every variable fixed it fails if and only if the assignment
   violates the constraint (I-P3); and IDEMPOTENT AT THE INTERFACE, so that run again at
   the engine's fixpoint it changes nothing (I-P2). Every domain change it makes carries
   its explanation, because the mutators of lib/core/store.ml take one (I-P4). *)

(* A conflict is a [Store.conflict]: the explanation ([c_why]), the bound facts the
   conflict read, which the branch writes as its own reason line before its nogood (D-0018
   point 3), and the id of the instance that reported it (M2-T7).

   A propagator never writes its own id. Either it forwards, unchanged, the
   [Store.conflict] a failing mutator handed it, or it builds one with [Store.conflict
   store], which stamps whichever instance [Engine] said was running. No function a
   propagator calls to change a domain or to report a conflict takes an id, so naming the
   wrong one would mean going out of its way through [Store.with_running], which the
   engine needs public. That route is not sealed, because [Store] cannot tell an engine
   from a propagator (it sees neither type); it is CHECKED instead, by
   [Engine.check_attribution], and test_engine.ml's [Steals_credit] takes it on purpose
   to prove the check fires. *)
type result = Fixpoint | Conflict of Store.conflict

(* One of these, not a free-form string, so that a typo cannot silently claim a stronger
   consistency than the code delivers. docs/GLOSSARY.md defines each. *)
type consistency = Bounds | Domain | Value | Checking

let consistency_to_string = function
  | Bounds -> "bounds"
  | Domain -> "domain"
  | Value -> "value"
  | Checking -> "checking"

module type S = sig
  type t

  val name : string
  val consistency : consistency
  val vars : t -> Var.t list
  val propagate : t -> Store.t -> result
end

(* ------------------------------------------------------------------ the PB row

   The pseudo-Boolean inequality an instance IS, as the .opb already contains it:
   [sum r_terms >= r_degree] over order literals, with [r_cid] the id of that very
   constraint on the page. It exists for PB conflict analysis (M2-L6).

   PB conflict analysis (lib/core/pb_analysis.ml) resolves ROWS, not clauses, and that is
   the whole of why it can learn something the clause path cannot. It therefore needs,
   for a propagation, the constraint that DID the propagating -- which for a PB solver is
   not "the facts the propagator read" but the row itself. lib/core/analysis.ml's graph
   answers the first question; this field answers the second, and nothing else in the
   codebase did.

   Three things about the shape, each deliberate:

     - it is a plain [(coeff, lit) list] and not a [Learned.t], because [Learned] depends
       on [Linear] which depends on this module. The dependency runs one way and this
       field must not turn it into a cycle. [Learned.of_pb_row] is the conversion and it
       lives where the cycle allows it.
     - it is a FUNCTION of the store, not a value, because an instance is packed before
       any store exists ([Compile] builds pending instances first) and because the
       expansion needs each variable's NAME. It is emphatically not a function of the
       store because it reads live domains: [Linear.pb_row] reads [Store.name] and the
       DECLARED bounds the instance froze at [make] time, and nothing else. A row that
       moved with the search would break I-X6 (an explanation reads a snapshot, never live
       domains), and every [pol] built on it would derive something other than what the
       .opb actually says.
     - [r_cid] is required, not optional. A row nobody can cite is a row no [pol] can be
       built from; an instance offering terms without an id would be offering arithmetic
       with no proof behind it.

   [None] -- the default -- means "this instance does not expose a PB row", which is the
   honest answer for [Ne] (a disequality is a pair of big-M rows, not one), for
   [Bool_clause] and for [Bool2int]. That is not a defect. It is exactly the condition
   under which PB analysis falls back to 1UIP clause learning (lib/core/learn.ml, M2-L3),
   and how often it is the answer is the fallback rate [Search] reports. D-0044 decided
   that the learned object is a PB inequality with the clause as its degree-1 case, so
   the clause path is permanent, and this field is the mechanism that makes it so. *)
type pb_row = {
  r_terms : (int * Baguette_proof.Lit.t) list;
  r_degree : int;
  r_cid : int;
  r_base : pb_base option;
}

(* A DERIVED reason row (D-0321). [r_base = None], every family but one, is the row above:
   the .opb's own, and its derivation is the citation of [r_cid]. [Some b] says that
   [r_terms >= r_degree] is NOT the row [r_cid] names but a consequence of it and of
   other .opb rows: [b_expl] derives it, from model rows and literal axioms only (no
   [Defining], no trace line, so I-S4's discharge in lib/core/pb_analysis.ml still
   holds), and [b_premises] lists every .opb row [b_expl] cites, the row [r_cid] first,
   each with [r_base = None], for the antecedents an analysis reports. It is lazy: the
   analysis forces it for a row it learns, and most analyses learn none.

   It exists for [Cumulative]. A time-table push rests on the capacity row of one time
   point with the tasks it does not lean on CLEARED by their ladder chains
   (cumulative.ml, "The derivation of a push"); the bare capacity row counts each such
   task twice in its slack and does not PB-propagate the push, and no weakening inside a
   reduction can recover what the ladder knows. So the family hands over the cleared row
   with its derivation. The same reason the ladder lift exists (lib/core/ladder.ml), on
   the other side of the row. *)
and pb_base = { b_expl : Explanation.t; b_premises : pb_row list Lazy.t }

(* WHICH row, for a family that holds several (D-0321). [Linear] is one row and answers
   the same whatever is asked. [Cumulative] is one row per time point, and the row a
   pruning rests on depends on the pruning, so the question names it:

     [q_at]     the trail position of the entry whose reason is asked, or [-1] for the
                conflict the instance has just reported;
     [q_pivot]  the literal that entry made TRUE and the analysis resolves on, when it
                has one (the conflict has none). A family whose row holds one literal of
                the pruned variable's ladder walks that literal onto the pivot.

     [q_pb_only] whether the analysis asking is BAGUETTE_PB_ONLY's (D-0328), the one PB
                analysis whose row is the conflict's only learned constraint. A family may
                hand its row to that analysis only (D-0321 section 6).

   An instance answers from what it recorded at the push (I-X6: nothing read here may
   come from the live store), or [None]. *)
type row_query = { q_at : int; q_pivot : Baguette_proof.Lit.t option; q_pb_only : bool }

(* A WATCH, as the engine's wake index keys it: the variable of one watched literal and
   the bound move that can FALSIFY it.

     [watch_any v]  any change of [v] may falsify it (the general case);
     [watch_lo v]   only a move of [v]'s LOWER bound can falsify it (an order literal
                    `v <= k`);
     [watch_hi v]   only a move of [v]'s UPPER bound can falsify it (`v >= k`).

   A watch is an int, three per variable, so the index is an array. What the engine does
   with it, and why it wakes exactly what a per-variable index woke, is
   lib/core/engine.ml's "The wake index by direction". The directional watches were item
   E1 of the complexity inventory (D-0140), built by M11-complexity-T3 (D-0142). *)
type watch = int

let watch_any v = 3 * Var.to_int v
let watch_lo v = (3 * Var.to_int v) + 1
let watch_hi v = (3 * Var.to_int v) + 2
let watch_var (w : watch) = Var.of_int (w / 3)

(* [rests], in the SECOND place of an [inst_watched] pair [(w, rests)], says the instance
   RESTS on the literal behind [w]: that literal is TRUE, so the instance (a satisfied
   learned clause, typically) has nothing to do and its advisor answers [false] for every
   change while the store keeps it true, and only a backtrack can undo it. The engine then
   indexes the instance under [w] alone, and wakes it again at the first propagation after
   a backtrack that popped the bound holding the literal up (see [Engine.rest_on]). Never
   a real slot: those are [>= 0]. D-0173 (M11-complexity-T17) measured that the learned
   clauses which "could not prune" were satisfied ones, and introduced this. Resting is
   OFF by default, because it changes the order prunings land in and so the trees and the
   proofs: BAGUETTE_REST_SATISFIED=on turns it on. *)
let rests : watch = -1

(* The KEYS of a watch set ([inst_watch_keys], D-0342): [wc_cell] is parallel to the watch
   set, each slot a [watch_lo] or a [watch_hi], and gives the CELL of the slot's variable
   (the slots of one variable share it); [wc_hi] and [wc_lo] are the instance's own arrays of
   thresholds by cell, [min_int] and [max_int] for none, which its runs write and its
   advisor reads. The engine keeps the arrays, not their contents, and reads them when it
   asks.

   [wc_var] and [wc_take] (D-0344) are the instance's watch set BY DELTA: [wc_var] gives the
   variable of each cell, and [wc_take f] calls [f] on every cell whose requirement may have
   changed since the last [wc_take] (every cell the first time), then forgets them. A cell
   [c] has the slot [watch_hi] of its variable iff [wc_hi.(c) <> min_int] and [watch_lo]
   iff [wc_lo.(c) <> max_int], so the engine brings its index to the set from those cells
   alone ([Engine.sync_keyed]). [wc_cell] is the cell of each slot of [inst_watch_set]'s
   array, read by the tests only since D-0344.

   [wc_fail store c d] (D-0344) tells the instance that its key failed on cell [c] (an
   ask answered yes), [d] being the current domain of the cell's variable (the walk's start
   it also took until D-0357: a counting row tags what it counts with the last trail
   position instead, since a seed's walk may span two levels), and [wc_full ()] that it will run
   without its failures all named (a run the engine makes without an ask: the newborn rule, a
   seed of every slot), so that a run reads only the named cells when every failure since its
   last run was named. [wc_fail]'s answer is whether the instance wants the run after all
   (D-0346): a group watch always does, so its asks are the advisor's; a learned row that
   COUNTS (lib/core/prop/pb.ml, "COUNTING PROPAGATION") lowers its counter by the mass the
   failure falsified and wants the run only when the counter says a run may prune. A
   [false] is a decline in every sense of I-P7: the engine counts it as [advised] and checks
   it under BAGUETTE_DEBUG as it checks an advisor's. *)
(* THE KEY COPY (D-0383): the engine keeps, beside each slot entry of a keyed instance, a copy
   of the entry's KEY, the instance's [wc_hi.(c)] on an upper slot ([watch_hi]) and
   [wc_lo.(c)] on a lower one ([watch_lo]), so that an ask the key answers reads no line of the
   instance. [kc_v.(s).(p)] is the copy of the entry at position [p] of slot [s]; the engine
   replaces the inner arrays when it grows them, so a writer reads [kc_v] at every write. The
   instance WRITES THROUGH: [wc_bind kc pos] hands it, once, the engine's copies and its own
   array of entry positions ([pos.(2 c)] the lower entry of cell [c], [pos.(2 c + 1)] the
   upper one, [-1] for none, kept by the engine as entries move and filled with [-1] when the
   engine removes the instance), and from then on every write of [wc_hi.(c)] or [wc_lo.(c)]
   writes the copy of the cell's entry on that side too, if it has one. So the copy equals the
   instance's key at every ask. The one exception is the write [unit_decline] makes, whose
   copy the engine writes itself after the call (it knows the entry's position). *)
type key_copy = { mutable kc_v : int array array }

type watch_cells = {
  wc_cell : int array;
  wc_hi : int array;
  wc_lo : int array;
  wc_var : int array;
  wc_take : (int -> unit) -> unit;
  wc_fail : Store.t -> int -> Domain.t -> bool;
  wc_full : unit -> unit;
  wc_unit : int array;
  wc_slot : int;
  wc_remove : unit -> unit;
  wc_bind : key_copy -> int array -> unit;
}

(* THE UNIT ASK (D-0363). [wc_unit] is, per cell, the coefficient of a counting row's UNIT
   CELL (one term: [+a] positive, on its upper slot; [-a] negative, on its lower one) and 0
   for every other cell, or [[||]]; [wc_slot] the row's slot in lib/core/prop/pb.ml's dense
   table of counting numbers ([-1]: none); [wc_remove] is called by [Engine.remove] (the
   row frees its slot). The engine keeps a unit cell's coefficient beside its slot entry and,
   on an ask of that entry, first calls [!unit_decline store slot c a keys k x d] with [keys]
   the key array of the entry's side ([wc_hi] for [a > 0], [wc_lo] for [a < 0]), [k] its key
   [keys.(c)] as the engine's copy holds it, and [x] the cell's variable (its undo record
   keeps it), both for THE KEY COPY (D-0383): [true]
   means the row counted the cell and declines, exactly as its [wc_fail] would have (its
   state written the same way), without the row's closure or record; [false] means nothing
   was done, and the engine asks [wc_fail] as before. lib/core/prop/pb.ml ("THE UNIT ASK")
   says why every such decline is the one [wc_fail] would give (I-P7). *)
let unit_decline :
    (Store.t -> int -> int -> int -> int array -> int -> int -> Domain.t -> bool) ref =
  ref (fun _ _ _ _ _ _ _ _ -> false)

(* Called by [Engine.propagate] at the start of every call, before its seed asks anything
   (D-0346): lib/core/prop/pb.ml's counting rows undo there what the backtracks since the last
   call popped ("COUNTING PROPAGATION", "THE UNDO"). A no-op unless BAGUETTE_PB_WAKE=count. *)
let before_propagate : (Store.t -> unit) ref = ref (fun _ -> ())

(* BAGUETTE_PB_LEN_DIAG=1 (D-0382): the engine hands each keyed slot it walks to [kvisit]
   (the entries' table slots, [wc_slot], and their number) once per walk of the slot, for
   lib/core/prop/pb.ml's diagnosis of the learned rows by length. Counters only. *)
let len_diag = Sys.getenv_opt "BAGUETTE_PB_LEN_DIAG" = Some "1"
let kvisit : (int array -> int -> unit) ref = ref (fun _ _ -> ())

(* BAGUETTE_PB_PARTIAL=on (D-0382, lib/core/prop/pb.ml "PARTIAL COUNTING"): a learned row may
   give up a slot entry inside its ask by setting the entry's key to the one no slot has
   ([min_int] on an upper slot, [max_int] on a lower one); the engine then removes that entry
   in place, in the walk and in the seed. lib/core/prop/pb.ml's [partial_on] is this
   reference. Off by default, and nothing sets such a key during an ask without it. *)
let partial_drop : bool ref =
  ref
    (match Sys.getenv_opt "BAGUETTE_PB_PARTIAL" with
    | None | Some ("" | "0" | "off") -> false
    | Some ("1" | "on") -> true
    | Some v ->
        prerr_endline
          (Printf.sprintf
             "baguette: BAGUETTE_PB_PARTIAL=%S is not a setting. Use on or off." v);
        exit 2)

(* Set by an instance whose [wc_fail] moved its keys during the ask (D-0353: under
   BAGUETTE_PB_HYBRID a watched learned row replaces a failed watch, or turns to counting,
   inside the ask). The engine reads and clears it after each [wc_fail] and brings that
   instance's slots to its keys at the end of the walk or the seed, before anything runs
   ("THE KEYED WATCH SET", lib/core/engine.ml). Never set otherwise. *)
let keys_moved : bool ref = ref false

(* The engine holds a heterogeneous collection of propagators, so it needs them erased to
   a common type. Packing at registration time keeps [propagate] a plain closure call on
   the hot path instead of a first-class-module application. *)
type instance = {
  id : int;
  inst_name : string;
  inst_consistency : consistency;
  inst_vars : Var.t list;
  run : Store.t -> result;
  inst_row : Store.t -> pb_row option;
      (* See [pb_row] above. [pack] defaults it to "no row", so a propagator family that
         has not been taught its own row is not silently credited with one. *)
  inst_row_at : (Store.t -> row_query -> pb_row option) option;
      (* [Some f] for a family whose row depends on the pruning ([row_query] above):
         [Engine.row_of] asks [f] when it is given a query and [inst_row] otherwise. *)
  inst_advise : Store.t -> Var.t -> bool;
      (* The ADVISOR (Gecode's term). Asked by [Engine] before a wake on [v] is queued:
         [false] drops the wake. It may answer [false] only if, every change since this
         instance's last run on a variable it names having been answered [false], a run
         now would change nothing and not fail (invariant I-P7). The default always
         answers [true]. Under BAGUETTE_DEBUG the engine runs every dropped wake anyway
         and raises if it did anything ([Engine.check_advise]). Introduced for learned
         clauses, which were where the propagator runs went (D-0104, M6-T20). *)
  inst_watched : (unit -> watch * watch) option;
      (* [Some w] when [inst_advise] answers [false] for EVERY variable except the two
         [w ()] returns (the same variable twice is allowed), whatever the store says:
         the two variables a watched-literal propagator currently watches, or
         [(w, rests)] for an instance resting on [w] (see [rests]). Each comes as a
         [watch], which also says which bound move can falsify the literal, so the engine
         asks only on that move when the watch is directional.
         The engine then wakes the instance only from changes of those two variables,
         asking [w] again after each run, instead of from its whole scope. The answers
         are the advisor's own, so the runs are the same; what goes is the asking, which
         was the per-node cost on the XOR codes (D-0138, M6-T22).
         [None], the default, is "my advisor may want any variable of my scope". Under
         BAGUETTE_DEBUG the claim is checked after every run ([Engine.check_watched]). *)
  inst_watch_set : (unit -> watch array) option;
      (* [Some w] when [inst_advise] answers [false] for every change except on the watch
         SLOTS [w ()] returns: [inst_watched] for any number of watches (D-0328, a learned
         PB row watches non-false literals whose coefficients reach its degree plus its
         largest possible open sum, see lib/core/prop/pb.ml "WATCHED PROPAGATION"). The
         slots must be SORTED and DISTINCT (the engine does not sort them; checked under
         BAGUETTE_DEBUG), and an unchanged set is best returned as the same array. The
         engine then indexes the instance under those slots, re-read after each run, and
         wakes it from them only. At most one of [inst_watched] and [inst_watch_set] is
         [Some]. Under BAGUETTE_DEBUG the claim is checked after every run. *)
  inst_watch_keys : (unit -> watch_cells) option;
      (* [Some k] only beside [inst_watch_set = Some w] (D-0342), see [watch_cells]: the
         advisor's answer to a change of [v] is EXACTLY [hi v < wc_hi.(c) || lo v >= wc_lo.(c)]
         with [c] the cell of [v]'s slots, the two arrays read at the time of the ask. The
         engine then answers the asks on those slots itself, without calling the advisor
         (lib/core/engine.ml, "THE KEYED WATCH SET"): the same answers, so the same wakes in
         the same order. Read after a run whose watch set changed. Under BAGUETTE_DEBUG every
         keyed answer is compared with the advisor's. *)
  inst_idempotent : bool;
      (* The CLAIM that one call of [run] reaches this instance's own fixpoint: run it
         again straight after, with nothing else having moved, and it prunes nothing and
         does not fail. [Engine] uses it to skip re-waking an instance off its own
         prunings (GCS's self-wake veto, M2-T6), and only HONOURS it when the scope has
         no aliased variable -- see [Engine.honours_claim]. A wrong claim is invisible in
         the answer and in the proof and visible only in pruning lost (GCS issue #889:
         767 -> 1 089 375 nodes), so under BAGUETTE_DEBUG every honoured claim is re-run
         and checked at the moment it is relied on ([Engine.check_claim]). The default is
         [false]: an instance that has not stated the claim is re-woken, which is never
         unsound, only slower. *)
  inst_attach : (unit -> unit) -> unit;
      (* [Engine.add] calls it ONCE, with the function that takes this instance out of
         that engine: its slot, its subscriptions and the closures it holds, so that the
         GC can reclaim them. An instance that may be removed keeps the function and calls
         it when its owner says so. The only such owner is the learned-constraint
         database, through [Retention.gate]'s wrapper: an evicted learned constraint
         leaves the engine as well as the proof (D-0226). The default, [attach_never],
         drops the function: a model propagator lives as long as its engine. *)
}

let no_row : Store.t -> pb_row option = fun _ -> None
let attach_never : (unit -> unit) -> unit = fun _ -> ()
let advise_always : Store.t -> Var.t -> bool = fun _ _ -> true

(* What [pack]'s [?advise] takes: the advisor ([inst_advise]) and, for a watched-literal
   advisor, the two variables it watches ([inst_watched]). A record, so that the packing
   site hands over both halves of one object ([Clause.Learned_clause.advise]) and cannot
   pass one without the other. *)
type advisor = {
  ask : Store.t -> Var.t -> bool;
  watched : (unit -> watch * watch) option;
  watch_set : (unit -> watch array) option;
}

let no_advisor = { ask = advise_always; watched = None; watch_set = None }

(* The single-call idempotence claim is made AT THE PACKING SITE, by passing
   [~idempotent:true], and nowhere else: [Compile.pack_linear] and
   [Compile.pack_arith_row] claim it, every other site does not. The packing site is the
   one place that knows which face of a builtin it packs. A table by packed name, which is
   what preceded it (D-0098, M6-T18), could not tell the arithmetic ROW faces
   ([Arith.Times_row] and friends, which are [Linear.t] and qualify) from the arithmetic
   GUARD faces (reifications, which do not), because they share their builtin names.

   The argument for [Linear] is in its header ("Idempotence"): the slack is computed once
   from every term's MINIMUM contribution, the push on term i reads only the other terms'
   minima, and tightening x_i's upper bound (a_i > 0) or lower bound (a_i < 0) never moves
   x_i's own minimum -- so after one pass no term's bound can move again. That argument is
   about DISTINCT variables, and [Engine.honours_claim] refuses the claim for an aliased
   scope rather than trusting the packing site. [Pb] (aliased by construction: several
   literals can be rungs of one ladder), [Ne], the clause family, [Reif], [Alldiff] (two
   stages, the second deliberately not claiming), [Gcc], [Element], [Maxmin] and
   [Bool2int] make no claim. The default is [false]: an instance whose packing site says
   nothing is re-woken off its own prunings, which is never unsound, only slower. *)
let pack (type a) ?(row = no_row) ?row_at ?(advise = no_advisor) ?watch_keys
    ?(idempotent = false) ~id (module P : S with type t = a) (p : a) : instance =
  if Option.is_some watch_keys && Option.is_none advise.watch_set then
    invalid_arg "Propagator.pack: ~watch_keys needs an advisor with a watch set (D-0342)";
  {
    id;
    inst_name = P.name;
    inst_consistency = P.consistency;
    inst_vars = P.vars p;
    run = (fun store -> P.propagate p store);
    inst_row = row;
    inst_row_at = row_at;
    inst_advise = advise.ask;
    inst_watched = advise.watched;
    inst_watch_set = advise.watch_set;
    inst_watch_keys = watch_keys;
    inst_idempotent = idempotent;
    inst_attach = attach_never;
  }

(* ------------------------------------------------------------ pass counters

   MEASUREMENT ONLY, and global on purpose: a propagator holds no handle on the engine or
   the search, and threading one through every [propagate] to carry two integers would be
   the wrong trade. [passes] counts snapshots taken by the propagators that apply every
   deduction of a snapshot in one pass (invariant I-P6, "one snapshot, every deduction":
   alldiff, cumulative, gcc, element); [deductions] counts the domain changes those passes
   made. Before M6-T19 every deduction cost its own pass, so [passes] was [deductions]
   plus one per call; the ratio now is what that task bought. Printed on stderr under
   --stats by bin/main.ml, never on stdout, so the determinism gate does not see them.
   They are [Counters.c.passes] and [Counters.c.deductions] since D-0297. *)

(* ------------------------------------------------------ cost classes

   Under BAGUETTE_PRIORITY=classes the engine keeps one FIFO per COST CLASS and always
   runs from the cheapest non-empty one (Gecode's PropCost, Chuffed's two priorities);
   under [off], the default, the classes are computed and never read (D-0246, which
   measured [classes] and kept [off]). The class is a statement about what ONE RUN costs,
   nothing else: it is never read by a propagator, a reason or the proof, so a wrong class
   costs time and never soundness.

   One rule, in two parts, for every instance:
     (1) a scope of at most two distinct variables is [Cheap], whatever the family: a run
         over two variables is constant work (Gecode's PropCost::binary);
     (2) otherwise the FAMILY's class, from the table below, which is the only place a
         family states its class. A family the table does not name (a test's propagator,
         a family added later) falls back on its declared consistency: [Bounds] and
         [Value] read bounds or test one value, so [Row]; [Domain] and [Checking] are
         the shape of the globals, so [Global]. A new family lands somewhere sound and
         its author moves it by adding its name here.

   The classes, cheapest first:
     [Cheap]   clauses over order literals, the Boolean clause family, learned clauses
               (watched literals, Chuffed's SAT engine runs these before any
               propagator), bool2int, the binary comparisons and their reifications;
     [Row]     rows whose pass is linear in the scope: int_lin_le/ne and the reified
               row, the arithmetic rows and guards, model PB rows, max/min, element and
               member (one pass over the index domain or the selectors);
     [Learned_row] learned PB rows: linear, but there may be tens of thousands of them, and
               a model row is more likely to prune than one of them;
     [Global]  the globals whose pass is superlinear: all_different's matching, gcc,
               cumulative, regular, circuit, table, inverse.

   Why a table by NAME is acceptable here when the idempotence claim was moved off one
   (see [pack]): a name could not tell an arithmetic row from an arithmetic guard, which
   differ in whether the claim is TRUE; they do not differ in cost class, and a wrong
   class is never unsound. The table lives here and not as a [val cost] in [S] because [S]
   is implemented outside lib/core (compile.ml, the test suites), and a field every
   implementer must state would change all of them for a scheduling hint. *)
type cost = Cheap | Row | Learned_row | Global

let n_cost_classes = 4
let cost_rank = function Cheap -> 0 | Row -> 1 | Learned_row -> 2 | Global -> 3

let cost_of_family ~name consistency =
  match name with
  | "clause" | "learned_clause" | "bool_clause" | "array_bool_or" | "array_bool_and"
  | "bool_eq" | "bool_not" | "bool2int" | "int_le" | "int_lt" | "int_ne" | "int_le_reif"
  | "int_eq_reif" | "int_ne_reif" ->
      Cheap
  | "int_lin_le" | "int_lin_ne" | "int_lin_le_reif" | "int_times" | "int_div" | "int_abs"
  | "pb" | "array_int_maximum" | "array_int_minimum" | "array_int_element" | "member" ->
      Row
  | "learned_pb" -> Learned_row
  | "all_different_int" | "global_cardinality" | "cumulative" | "regular" | "circuit"
  | "table" | "inverse" ->
      Global
  | _ -> ( match consistency with Bounds | Value -> Row | Domain | Checking -> Global)

(* The rule above, for an instance whose scope has [arity] distinct variables. *)
let cost_class (inst : instance) ~arity =
  if arity <= 2 then Cheap else cost_of_family ~name:inst.inst_name inst.inst_consistency

(* The counters this module writes (lib/core/counters.ml, D-0297), read through a
   module-local alias so an update costs what [incr] on a local ref did. *)
let tally = Counters.c
let count_pass () = tally.passes <- tally.passes + 1
let count_deduction () = tally.deductions <- tally.deductions + 1
