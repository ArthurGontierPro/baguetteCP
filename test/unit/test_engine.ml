(* Unit tests for the propagation engine (lib/core/engine.ml) and depth-first search
   with a proof (lib/core/search.ml) -- M1-T10.

   Follows test_justify.ml's shape: cheap unit checks, plus real invocations of veripb
   for the tests that matter (I-X1: every emitted rule is accepted by VeriPB). Tests 1
   through 3 exercise the solver side directly against [Store]/[Engine]/[Search]; test
   4 is the one the task calls out as the one that matters -- a real search, both SAT
   and UNSAT, each forced to backtrack at least once, checked end to end by the real
   checker. Test 5 checks the proof-audit invariant (I-X2). *)

module Domain = Baguette_core.Domain
module Store = Baguette_core.Store
module Var = Baguette_core.Var
module Explanation = Baguette_core.Explanation
module Reason = Baguette_core.Reason
module Propagator = Baguette_core.Propagator
module Linear = Baguette_core.Linear
module Ne = Baguette_core.Ne
module Engine = Baguette_core.Engine
module Oracle = Baguette_core.Oracle
module Justify = Baguette_core.Justify
module Search = Baguette_core.Search
module Lit = Baguette_proof.Lit
module Opb = Baguette_proof.Opb
module Writer = Baguette_proof.Writer
module Encoding = Baguette_proof.Encoding

(* M1-T53: the inner heap guard; see mem_guard.ml for what it cannot see. *)
let () = Mem_guard.install ()
let failures = ref 0

let check name cond =
  if cond then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n" name)

(* ------------------------------------------------------------------- helpers *)

let mk_store bounds =
  let names = Array.of_list (List.map (fun (n, _, _) -> n) bounds) in
  let domains = Array.of_list (List.map (fun (_, lo, hi) -> Domain.make lo hi) bounds) in
  Store.create ~names ~domains

let var i = Var.of_int i

(* [~idempotent:true] as [Compile.pack_linear] packs it (M6-T18 moved the claim from a
   by-name table to the packing site). *)
let pack_linear id (lin : Linear.t) : Propagator.instance =
  Propagator.pack ~id ~idempotent:true
    (module Linear : Propagator.S with type t = Linear.t)
    lin

let pack_ne id (ne : Ne.t) : Propagator.instance =
  Propagator.pack ~id (module Ne : Propagator.S with type t = Ne.t) ne

(* M1-T31 made [Linear.make]'s [~row_id] required, and the propagation-only tests
   below build no encoding, open no writer and render no explanation -- there is no
   .opb for a row id to be an id *of*. [unrendered_row ()] says exactly that, rather
   than threading a plausible-looking id through a test that would never look at it:
   the values are distinct so that two instances in one test stay two instances
   (D-0011), and if one of these tests ever did emit a proof it would cite an id the
   .opb does not have and be rejected, which is the right way round. The scenes that
   DO emit a proof ([sat_scene]/[unsat_scene]) use the encoding's own ids. *)
let next_unrendered_row = ref 900

let unrendered_row () =
  incr next_unrendered_row;
  !next_unrendered_row

(* ===================================================================== *)
(* 1. Engine fixpoint (I-P2), and that a conflict returns a usable        *)
(*    explanation.                                                       *)
(* ===================================================================== *)

(* x1 in [0,5], x2 in [3,5], x1 + x2 <= 3: propagation must tighten x1's hi to 0
   (the only way the row can hold once x2 >= 3). *)
let test_fixpoint_tightens_and_settles () =
  let store = mk_store [ ("x1", 0, 5); ("x2", 3, 5) ] in
  let lin = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] 3 in
  let engine = Engine.create [ pack_linear 0 lin ] in
  (match Engine.propagate engine store with
  | Engine.Conflict _ ->
      incr failures;
      Printf.printf "FAIL fixpoint: unexpected conflict\n"
  | Engine.Fixpoint ->
      check "fixpoint: x1's hi is tightened to 0" (Domain.hi (Store.get store (var 0)) = 0));
  (* I-P2, tested directly: propagating again from the same fixpoint changes nothing. *)
  let trail_before = Store.trail_length store in
  (match Engine.propagate engine store with
  | Engine.Conflict _ ->
      incr failures;
      Printf.printf "FAIL fixpoint: second propagate call conflicted\n"
  | Engine.Fixpoint -> ());
  check "I-P2: propagating again at a fixpoint changes nothing"
    (Store.trail_length store = trail_before)

(* x1, x2 declared [0,5] (so D-0010's chain is non-trivial: x2's lower bound of 4 is
   not the *declared* bound, it is a pruning this test applies by hand, exactly
   test_justify.ml's [setup_int_lin_le] pattern), x1 + x2 <= 3: infeasible once x2 is
   pushed to >= 4, a conflict carrying a usable (forceable) explanation whose chain
   actually mentions the literals that witness x2's bound. *)
let test_conflict_carries_explanation () =
  let store = mk_store [ ("x1", 0, 5); ("x2", 0, 5) ] in
  let lin = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] 3 in
  (match
     Store.set_lo store (var 1) 4
       (Reason.because ~concludes:None Reason.none (Explanation.model_row 1))
   with
  | Store.Conflict _ -> failwith "test_conflict_carries_explanation: setup failed"
  | Store.Changed | Store.Unchanged -> ());
  let engine = Engine.create [ pack_linear 0 lin ] in
  match Engine.propagate engine store with
  | Engine.Fixpoint ->
      incr failures;
      Printf.printf "FAIL conflict: expected Conflict, got Fixpoint\n"
  | Engine.Conflict c ->
      let forced = Explanation.force c.Store.c_why in
      check "conflict: explanation forces without raising"
        (match forced with Explanation.Deferred _ -> false | _ -> true);
      check "conflict: explanation mentions the literals witnessing the pruned bound"
        (Explanation.For_tests.lits forced <> [])

(* Only watchers of a changed variable are woken: two independent constraints over
   disjoint variables, propagating one must not need to re-run the other to reach a
   quiescent fixpoint (I-P2 again, from the other side -- nothing is left to say
   after the first pass either way, whether or not the watch table filters). This
   mainly guards against "propagate everyone every round" silently still being
   correct but doing needless work; the trail length settling either way is the part
   that has to hold regardless, so that is what is checked. *)
let test_independent_constraints_reach_fixpoint () =
  let store = mk_store [ ("x1", 0, 5); ("x2", 3, 5); ("y1", 0, 5); ("y2", 3, 5) ] in
  let lin_x =
    Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] 3
  in
  let lin_y =
    Linear.make ~row_id:(unrendered_row ()) store [ (1, var 2); (1, var 3) ] 3
  in
  let engine = Engine.create [ pack_linear 0 lin_x; pack_linear 1 lin_y ] in
  (match Engine.propagate engine store with
  | Engine.Conflict _ ->
      incr failures;
      Printf.printf "FAIL independent: unexpected conflict\n"
  | Engine.Fixpoint ->
      check "independent: x1 tightened" (Domain.hi (Store.get store (var 0)) = 0);
      check "independent: y1 tightened" (Domain.hi (Store.get store (var 2)) = 0));
  let trail_before = Store.trail_length store in
  ignore (Engine.propagate engine store);
  check "independent: settled, no further changes on re-propagation"
    (Store.trail_length store = trail_before)

(* ===================================================================== *)
(* 1c. M2-T7: the trail names the propagator that made each change, and  *)
(*     the engine reads that stamp back.                                 *)
(*                                                                       *)
(* These exist because an id that is threaded but never read changes no   *)
(* behaviour at all, and this codebase's signature failure is a check     *)
(* that cannot see its own subject fail (M1-T45's dead `if true || ...`,  *)
(* M1-T50's deliberately wrong decision literal). So two of the four      *)
(* tests below PERFORM the mis-attribution rather than reasoning about    *)
(* it: one propagator claims another's id, one prunes a variable it never *)
(* declared, and each must be refused.                                   *)
(* ===================================================================== *)

(* Two rows over disjoint variables, each with one variable already fixed by its
   declaration so that each row has exactly one pruning to make. The trail then has one
   entry per instance and every entry must name its own. *)
let test_attribution_names_the_right_instance () =
  let store = mk_store [ ("x1", 0, 5); ("x2", 3, 3); ("y1", 0, 5); ("y2", 3, 3) ] in
  let row_x =
    Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] 3
  in
  let row_y =
    Linear.make ~row_id:(unrendered_row ()) store [ (1, var 2); (1, var 3) ] 3
  in
  let engine = Engine.create [ pack_linear 0 row_x; pack_linear 1 row_y ] in
  (match Engine.propagate engine store with
  | Engine.Conflict _ -> failwith "attribution: unexpected conflict"
  | Engine.Fixpoint -> ());
  check "attribution: both rows pruned, so there is something to attribute"
    (Store.trail_length store = 2);
  let owner name =
    let found = ref None in
    for i = 0 to Store.trail_length store - 1 do
      let e = Store.trail_entry store i in
      if Store.name store e.Store.var = name then found := Some e.Store.prop
    done;
    !found
  in
  check "attribution: x1's pruning names the instance holding x1's row"
    (owner "x1" = Some 0);
  check "attribution: y1's pruning names the instance holding y1's row"
    (owner "y1" = Some 1);
  (* The check that would still pass if [prop] were a constant: it must not. *)
  check "attribution: the two prunings are attributed differently"
    (owner "x1" <> owner "y1")

(* A conflict is where M2-T3's resolution starts, so it must name its constraint too.
   Instance 0 is a row with nothing to say, so the conflict comes from instance 1 and a
   stamp of "whoever ran first" or a hardcoded 0 would be visible here. *)
let test_conflict_names_its_propagator () =
  let store = mk_store [ ("z", 0, 5); ("x1", 0, 5); ("x2", 0, 5) ] in
  let quiet = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0) ] 5 in
  let doomed =
    Linear.make ~row_id:(unrendered_row ()) store [ (1, var 1); (1, var 2) ] 3
  in
  (match
     Store.set_lo store (var 2) 4
       (Reason.because ~concludes:None Reason.none (Explanation.model_row 1))
   with
  | Store.Conflict _ -> failwith "conflict-id: setup failed"
  | Store.Changed | Store.Unchanged -> ());
  let engine = Engine.create [ pack_linear 0 quiet; pack_linear 1 doomed ] in
  match Engine.propagate engine store with
  | Engine.Fixpoint ->
      incr failures;
      Printf.printf "FAIL conflict-id: expected a Conflict\n"
  | Engine.Conflict c ->
      check "conflict: the conflict names the instance that reported it"
        (c.Store.c_prop = 1);
      check "conflict: and still carries its explanation"
        (Explanation.For_tests.lits (Explanation.force c.Store.c_why) <> [])

(* THE BREAK, performed rather than argued: a propagator that does the real work of a
   linear row while claiming, through [Store.with_running], to be a different instance.
   [Store.with_running] is public -- the engine needs it -- so this back door exists, and
   the whole value of [Engine.check_attribution] is that walking through it is refused
   instead of yielding a trail that credits instance 1 with instance 0's pruning.
   Without that check this scene answers correctly, verifies, and says nothing at all. *)
module Steals_credit = struct
  type t = Linear.t

  let name = "steals_credit"
  let consistency = Propagator.Bounds
  let vars t = Linear.vars t
  let propagate t store = Store.with_running store 1 (fun () -> Linear.propagate t store)
end

let contains msg needle =
  let n = String.length needle and m = String.length msg in
  let rec at i = i + n <= m && (String.sub msg i n = needle || at (i + 1)) in
  at 0

let test_stolen_credit_is_refused () =
  let store = mk_store [ ("x1", 0, 5); ("x2", 3, 3) ] in
  let lin = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] 3 in
  let thief =
    Propagator.pack ~id:0
      (module Steals_credit : Propagator.S with type t = Steals_credit.t)
      lin
  in
  let other =
    pack_linear 1 (Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0) ] 5)
  in
  let engine = Engine.create [ thief; other ] in
  let caught =
    match Engine.propagate engine store with
    | _ -> None
    | exception Engine.Mis_attributed msg -> Some msg
  in
  check "M2-T7: a prune attributed to another instance is refused" (Option.is_some caught);
  check "M2-T7: and the refusal names the variable whose attribution is wrong"
    (match caught with Some msg -> contains msg "x1" | None -> false)

(* The second arm: a stamp that IS the running instance's own id, but on a variable that
   instance never declared. That is not a threading bug, it is a scope bug -- I-P1's
   soundness is stated about a propagator's OWN constraint, so a prune outside its
   declared variables has no I-P1 to appeal to, and the variable would also be starved of
   wakes (M2-T5). [vars] under-reports here in the most ordinary way there is: a row
   whose second variable was forgotten. *)
module Under_declared = struct
  type t = Linear.t

  let name = "under_declared"
  let consistency = Propagator.Bounds

  (* Deliberately WRONG: the row is over x1 and x2 and prunes x1, but only x2 is
     declared. *)
  let vars t = match Linear.vars t with [] -> [] | _ :: rest -> rest
  let propagate t store = Linear.propagate t store
end

let test_undeclared_variable_is_refused () =
  let store = mk_store [ ("x1", 0, 5); ("x2", 3, 3) ] in
  let lin = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] 3 in
  let inst =
    Propagator.pack ~id:0
      (module Under_declared : Propagator.S with type t = Under_declared.t)
      lin
  in
  let engine = Engine.create [ inst ] in
  let caught =
    match Engine.propagate engine store with
    | _ -> false
    | exception Engine.Mis_attributed _ -> true
  in
  check "M2-T7: a prune of an undeclared variable is refused" caught

(* ===================================================================== *)
(* 1b. M1-T24: the trail-cursor walk wakes watchers in exactly the order  *)
(*     the old whole-trail walk did.                                     *)
(*                                                                       *)
(* [Engine.watchers_of_new_entries] used to call [Store.For_tests.trail_entries],   *)
(* which builds the entire trail as a fresh newest-first list, and then   *)
(* kept only its first [trail_length - since] elements. It now walks the  *)
(* positions [since .. trail_length - 1] by index via [Store.trail_entry] *)
(* instead, allocating nothing proportional to the whole trail.           *)
(*                                                                       *)
(* The *set* of woken propagators is the part correctness needs, but the  *)
(* ORDER is what [propagate] enqueues in, and the enqueue order fixes the *)
(* propagation order, which fixes the search tree, which fixes the        *)
(* emitted proof text. So "same set" is not good enough to call this a    *)
(* pure perf change: the order has to be identical too. Rather than argue *)
(* that from the code, [reference_watchers] below is the OLD algorithm    *)
(* written out verbatim, and the test asserts the two lists are equal --  *)
(* so if anyone later "simplifies" the walk into the natural oldest-first *)
(* direction (which reverses the result), this goes red and says so.      *)
(* ===================================================================== *)

(* The pre-M1-T24 implementation, kept here as the oracle. Do not "tidy" this into
   the new one; its whole job is to be the independent second opinion. *)
let reference_watchers (t : Engine.t) store ~since =
  let len = Store.trail_length store in
  let n_new = len - since in
  if n_new <= 0 then []
  else
    let entries = Store.For_tests.trail_entries store in
    let acc = ref [] in
    List.iteri
      (fun i (e : Store.entry) ->
        if i < n_new then acc := List.rev_append (Engine.watchers_of t e.var) !acc)
      entries;
    !acc

let test_wake_order_is_unchanged () =
  let store =
    mk_store [ ("x0", 0, 100); ("x1", 0, 100); ("x2", 0, 100); ("x3", 0, 100) ]
  in
  (* Overlapping pairs, so the interesting variables carry several watchers each and a
     per-entry ordering is actually observable: x0 -> {0,2}, x1 -> {0,1},
     x2 -> {1,2,3}, x3 -> {3}. The rows are slack (each variable is <= 100 and the
     bound is 500), so nothing here prunes -- this test is about the wake-up
     bookkeeping, not about propagation. *)
  let row a b =
    Linear.make ~row_id:(unrendered_row ()) store [ (1, var a); (1, var b) ] 500
  in
  let engine =
    Engine.create
      [
        pack_linear 0 (row 0 1);
        pack_linear 1 (row 1 2);
        pack_linear 2 (row 0 2);
        pack_linear 3 (row 2 3);
      ]
  in
  let bump v n =
    match
      Store.set_lo store (var v) n
        (Reason.because ~concludes:None Reason.none (Explanation.model_row 1))
    with
    | Store.Conflict _ -> failwith "wake order: setup conflicted"
    | Store.Changed | Store.Unchanged -> ()
  in
  let since_empty = Store.trail_length store in
  check "wake order: nothing pushed since the cursor wakes nobody"
    (Engine.watchers_of_new_entries engine store ~since:since_empty = []);
  bump 2 5;
  bump 0 7;
  (* A cursor part-way along the trail, which is the only case [propagate] ever uses:
     entries below [since] must not be looked at, and the walk must not start at 0. *)
  let since_mid = Store.trail_length store in
  bump 1 9;
  bump 2 11;
  bump 3 13;
  let got_mid = Engine.watchers_of_new_entries engine store ~since:since_mid in
  let got_all = Engine.watchers_of_new_entries engine store ~since:since_empty in
  check "wake order: a mid-trail cursor reproduces the old walk exactly"
    (got_mid = reference_watchers engine store ~since:since_mid);
  check "wake order: a from-zero cursor reproduces the old walk exactly"
    (got_all = reference_watchers engine store ~since:since_empty);
  (* Guard against the above passing vacuously: both walks returning [] would satisfy
     equality while testing nothing. This is the project's recurring failure mode (see
     WORKLOG: "the instance chosen to test a thing could not see the thing break"). *)
  check "wake order: the mid-trail walk actually woke somebody" (got_mid <> []);
  check "wake order: the mid-trail cursor is a strict suffix, not the whole trail"
    (List.length got_mid < List.length got_all);
  (* And the direction really is observable on this instance: were the walk to run
     oldest-first instead, the answer would be the reverse of this one. If that ever
     stops being true the test above has gone blind. *)
  check "wake order: this instance can see a reversed walk" (got_all <> List.rev got_all)

(* ===================================================================== *)
(* 1c. M2-T5: trigger masking, and the I-P2 re-run check that is the      *)
(*     only instrument able to tell a safe mask from an unsafe one.       *)
(*                                                                       *)
(* The hazard, stated once: an over-aggressive mask starves a propagator  *)
(* of a wake it needed. Nothing raises. The proof still verifies, because *)
(* every line that WAS written was derived correctly -- the missing       *)
(* pruning simply has no line. The search just prunes less, and in the    *)
(* worst case prints an assignment violating a constraint nobody woke to  *)
(* check. So "the 29 models still pass" is not evidence about the mask;   *)
(* it is evidence that those 29 models do not depend on the wakes it      *)
(* removes. (They do not. Measured: across the whole model suite the mask *)
(* drops ZERO wakes, because no model ever punches an interior hole.)     *)
(*                                                                       *)
(* What IS evidence is I-P2: at a real fixpoint no propagator has         *)
(* anything left to say, so a starved propagator shows up as one that     *)
(* still prunes when re-run. The scenes below are built so that the       *)
(* engine's mask is wrong on purpose in one of them, and assert that      *)
(* [Engine.check_fixpoint] catches exactly that -- with the matching      *)
(* correctly-masked scene next to it, so a check that raised on           *)
(* everything would not pass either.                                     *)
(* ===================================================================== *)

(* Two test-local propagators. They are here rather than taken from lib/core/prop/
   because the tree has no hole-sensitive propagator yet: [linear] and [bool2int] read
   only [Domain.lo]/[Domain.hi], [bool_clause] lives on 0/1 variables where interior
   holes cannot exist, and [ne] prunes off fixedness. That absence is precisely why the
   model suite cannot exercise this mask, and precisely why the scene has to be built
   here. [Eq_dom] is a fair stand-in: domain-consistent equality is an ordinary
   propagator and reads exactly what [all_different] and [element] will read in M4.

   Both prune with a placeholder [Model_row] justification and [Reason.none]. Since
   M2-T8 (D-0026) that is one value and the empty reason is written out rather than
   defaulted, which is what makes it *visible* that these two do not record what they
   read. It is fine only because nothing here writes a proof (see I-P5: a bound-moving
   prune with an empty reason would write a trace line with an empty tail, an
   unconditional claim). No [Engine] test below emits proof rules from these two. *)

let no_facts_placeholder =
  Reason.because ~concludes:None Reason.none (Explanation.model_row 1)

module Punch = struct
  type t = { px : Var.t; pv : int }

  let name = "punch"

  (* [Value]: it names the value it removes and claims nothing about the rest. Keeps
     [wake_on_any], which is what we want -- the mask under test is the OTHER one's. *)
  let consistency = Propagator.Value
  let vars p = [ p.px ]

  let propagate p store =
    match Store.remove store p.px p.pv no_facts_placeholder with
    | Store.Conflict e -> Propagator.Conflict e
    | Store.Changed | Store.Unchanged -> Propagator.Fixpoint
end

module Eq_dom = struct
  type t = { ex : Var.t; ey : Var.t }

  let name = "eq_dom"

  (* Domain consistent, and genuinely hole-reading: it consults [Domain.mem] on one
     variable for every value of the other. A hole punched in the middle of [ex] must
     be mirrored into [ey], which is a pruning no bounds reasoning can find. *)
  let consistency = Propagator.Domain
  let vars p = [ p.ex; p.ey ]

  (* Remove from [b] every value absent from [a]. The list is materialised before the
     removals so the iteration is not walking a domain being mutated under it. *)
  let mirror store a b =
    let da = Store.get store a in
    let gone =
      List.filter (fun v -> not (Domain.mem da v)) (Domain.to_list (Store.get store b))
    in
    List.fold_left
      (fun acc v ->
        match acc with
        | Propagator.Conflict _ -> acc
        | Propagator.Fixpoint -> (
            match Store.remove store b v no_facts_placeholder with
            | Store.Conflict e -> Propagator.Conflict e
            | Store.Changed | Store.Unchanged -> Propagator.Fixpoint))
      Propagator.Fixpoint gone

  let propagate p store =
    match mirror store p.ex p.ey with
    | Propagator.Conflict e -> Propagator.Conflict e
    | Propagator.Fixpoint -> mirror store p.ey p.ex
end

let pack_punch id p =
  Propagator.pack ~id (module Punch : Propagator.S with type t = Punch.t) p

let pack_eq_dom id p =
  Propagator.pack ~id (module Eq_dom : Propagator.S with type t = Eq_dom.t) p

(* x, y in 0..4 with x = y (domain consistent), and a propagator that removes the value
   2 from x -- an INTERIOR removal, so a [Domain.Holes] change that moves no bound.
   [Eq_dom] is instance 0 so that it runs before [Punch] on the seeding pass and can
   only learn about the hole by being woken by it. Domains are five values wide: this
   machine is shared and no test here needs a wide domain. *)
let hole_scene ?trigger () =
  let store = mk_store [ ("x", 0, 4); ("y", 0, 4) ] in
  let insts =
    [
      pack_eq_dom 0 { Eq_dom.ex = var 0; ey = var 1 };
      pack_punch 1 { Punch.px = var 0; pv = 2 };
    ]
  in
  (store, Engine.create ?trigger insts)

let raises_not_at_fixpoint engine store =
  match Engine.check_fixpoint engine store with
  | () -> None
  | exception Engine.Not_at_fixpoint msg -> Some msg

let contains msg sub =
  let n = String.length sub and h = String.length msg in
  let rec go i = i + n <= h && (String.sub msg i n = sub || go (i + 1)) in
  go 0

(* (a) The mask set correctly: [Eq_dom] declares [Domain] consistency, so the default
   derivation gives it [wake_on_any], it is woken by the hole, and the fixpoint is a
   real one. *)
let test_hole_wake_delivered () =
  let store, engine = hole_scene () in
  Engine.reset_stats ();
  (match Engine.propagate engine store with
  | Engine.Conflict _ ->
      incr failures;
      Printf.printf "FAIL hole wake: unexpected conflict\n"
  | Engine.Fixpoint -> ());
  let _, _, masked = Engine.stats () in
  check "hole wake: a Domain-consistency propagator IS woken by an interior hole"
    (not (Domain.mem (Store.get store (var 1)) 2));
  check "hole wake: nothing was masked in this scene" (masked = 0);
  check "hole wake: the fixpoint survives the I-P2 re-run check"
    (raises_not_at_fixpoint engine store = None)

(* (b) The same scene with the mask deliberately wrong: [Eq_dom] is forced to
   bounds-only, which starves it of the one wake it needs.

   This is the break the task asks be made on purpose and watched go red. Note what
   does NOT happen: no exception, no conflict, no wrong-looking domain unless you know
   to look at y. [Engine.propagate] cheerfully reports a fixpoint. The only thing that
   notices is the I-P2 re-run. *)
let starved_message msg =
  (* Printed on a PASS, deliberately: this is what the instrument says when it fires,
     and the next person to see it will be seeing it for real. *)
  Printf.printf "     (what it says: %s)\n"
    (String.concat " " (String.split_on_char '\n' msg));
  check "starved: the message names the propagator that still had work"
    (contains msg "eq_dom" && contains msg "I-P2")

let test_hole_wake_starved_is_caught () =
  let store, engine = hole_scene ~trigger:(fun _ -> Engine.wake_on_bounds) () in
  Engine.reset_stats ();
  (* Which of the two paths this takes depends on BAGUETTE_DEBUG, and both are the same
     instrument. With it OFF (the default), [propagate] returns a fixpoint it should not
     have and the test re-runs the check by hand -- which is the interesting shape,
     because it can also inspect the damage. With it ON, [propagate] runs the check
     itself and refuses to return at all; the suite has to stay green under
     BAGUETTE_DEBUG=1, so that case is a pass here, not an uncaught exception.

     M2-T10 adds a THIRD path, under BAGUETTE_CONSISTENCY, and it is worth saying what it
     means rather than just accommodating it. This scene starves [eq_dom] -- which
     declares [Domain] -- of the wake it needs, so at the fixpoint [propagate] reports,
     y = 2 has no support and a domain-consistent propagator would have removed it. That
     is a violation of the DECLARED LEVEL, which is a different statement from I-P2's
     "someone still has something to say", reached by a different route: I-P2 re-runs the
     propagator, the oracle enumerates. This lane was not written for M2-T10 and M2-T10
     did not know about it; the consistency oracle simply fires on it, which is the best
     evidence available that it catches a starved propagator it was not built against.
     See [Engine.check_consistency] and test/unit/test_consistency.ml. *)
  match Engine.propagate engine store with
  | exception Oracle.Weaker_than_declared v ->
      let _, _, masked = Engine.stats () in
      check "starved: the mask really did drop a wake" (masked > 0);
      check
        "starved: under BAGUETTE_CONSISTENCY the M2-T10 oracle refuses the \
         fixpoint,          naming the unsupported value"
        (v.Oracle.vi_var_name = "y" && v.Oracle.vi_value = 2
        && v.Oracle.vi_declared = Propagator.Domain)
  | exception Engine.Not_at_fixpoint msg ->
      let _, _, masked = Engine.stats () in
      check "starved: the mask really did drop a wake" (masked > 0);
      check "starved: under BAGUETTE_DEBUG, propagate itself refuses the fixpoint" true;
      starved_message msg
  | Engine.Conflict _ ->
      incr failures;
      Printf.printf "FAIL starved: unexpected conflict\n"
  | Engine.Fixpoint -> (
      let _, _, masked = Engine.stats () in
      check "starved: the mask really did drop a wake" (masked > 0);
      (* The symptom, and the reason a green model suite proves nothing here: the solver
         lost a pruning and said "fixpoint" anyway. *)
      check "starved: propagate reports a fixpoint at which y has NOT lost the value"
        (Domain.mem (Store.get store (var 1)) 2);
      match raises_not_at_fixpoint engine store with
      | None ->
          incr failures;
          Printf.printf
            "FAIL starved: the I-P2 re-run check did NOT catch a starved propagator. \
             That check is this round's only instrument for an unsound wake mask; if it \
             cannot see this, it cannot see anything.\n"
      | Some msg ->
          check "starved: the I-P2 re-run check catches it" true;
          starved_message msg)

(* (c) The mask firing on a REAL propagator, and being safe when it does. [Linear]
   declares [Bounds] and reads only [Domain.lo]/[Domain.hi], so dropping its wake for
   an interior hole must cost nothing -- and the I-P2 re-run is what says "must cost
   nothing" out loud rather than in a comment. *)
let test_bounds_propagator_masked_safely () =
  let store = mk_store [ ("x", 0, 4); ("y", 0, 4) ] in
  let lin = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] 8 in
  let engine =
    Engine.create [ pack_linear 0 lin; pack_punch 1 { Punch.px = var 0; pv = 2 } ]
  in
  Engine.reset_stats ();
  (match Engine.propagate engine store with
  | Engine.Conflict _ ->
      incr failures;
      Printf.printf "FAIL masked-safely: unexpected conflict\n"
  | Engine.Fixpoint -> ());
  let _, _, masked = Engine.stats () in
  check "masked-safely: a Bounds propagator's wake for an interior hole is dropped"
    (masked > 0);
  check "masked-safely: and dropping it leaves a genuine fixpoint (I-P2)"
    (raises_not_at_fixpoint engine store = None);
  check "masked-safely: the hole itself was still punched"
    (not (Domain.mem (Store.get store (var 0)) 2))

(* The derivation itself, spelled out, so that a later edit to
   [trigger_of_consistency] that quietly masks [Domain] or [Value] propagators has to
   change a test that says why that would be wrong. *)
let test_trigger_derivation () =
  let t = Engine.trigger_of_consistency in
  check "trigger: Bounds consistency wakes on bound moves only"
    (t Propagator.Bounds = Engine.wake_on_bounds);
  check "trigger: Domain consistency wakes on everything"
    (t Propagator.Domain = Engine.wake_on_any);
  check "trigger: Value consistency wakes on everything -- int_ne reads Domain.mem"
    (t Propagator.Value = Engine.wake_on_any);
  check "trigger: Checking consistency wakes on everything"
    (t Propagator.Checking = Engine.wake_on_any);
  check "trigger: a bounds-only mask does not drop bound moves"
    (Engine.wakes_on Engine.wake_on_bounds (Domain.Bound { lo = Some 3; hi = None }));
  check "trigger: a bounds-only mask drops interior holes"
    (not (Engine.wakes_on Engine.wake_on_bounds (Domain.Holes [ 2 ])));
  check "trigger: nobody is woken by NoChange"
    (not (Engine.wakes_on Engine.wake_on_any Domain.NoChange))

(* The I-P2 re-run check applied to the plain linear scenes of test 1: it must be quiet
   on a fixpoint that really is one. Without this, "the check catches the starved
   scene" would be consistent with a check that raises on everything. *)
let test_check_fixpoint_is_quiet_on_real_fixpoints () =
  let store = mk_store [ ("x1", 0, 5); ("x2", 3, 5) ] in
  let lin = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] 3 in
  let engine = Engine.create [ pack_linear 0 lin ] in
  (match Engine.propagate engine store with
  | Engine.Conflict _ -> ()
  | Engine.Fixpoint -> ());
  check "I-P2 check: quiet on a linear fixpoint"
    (raises_not_at_fixpoint engine store = None)

(* ===================================================================== *)
(* Shared model builders for the search tests (2, 3, 4).                 *)
(*                                                                       *)
(* SAT model: x1, x2, x3 in [0,1], x1 = x2, x1+x2+x3 = 2. First-fail ties *)
(* on all three at level 0 (all size 2); index order picks x1.           *)
(* indomain_min tries x1=0 first: forces x2=0 (equality), which forces   *)
(* x3=2 -- out of [0,1] -- a conflict on the FIRST branch. Backtracking  *)
(* to x1=1 forces x2=1, x3=0: a real solution. Exactly one decision      *)
(* level, exactly one backtrack, deliberately -- this is the case the    *)
(* task asks be exercised, not a search deep enough to bury the point.   *)
(*                                                                       *)
(* UNSAT model: x1, x2 in [0,1], x1 = x2, x1+x2 = 1 -- two equal 0/1     *)
(* variables cannot sum to an odd number, so both branches of the same   *)
(* single decision fail, and the combined (decision-free) nogood is the  *)
(* proof's contradiction.                                               *)
(* ===================================================================== *)

let sat_domains = [ ("x1", 0, 1); ("x2", 0, 1); ("x3", 0, 1) ]

(* [x = y] and [sum terms = rhs], each as a pair of Linear.t (<=, >=) -- exactly
   docs/DECISIONS.md D-0011's shape, built directly against [Linear] rather than
   through [Lin_eq]/[Int_eq] (lib/core/prop/**, owned by another session actively
   editing it this round) so this test does not depend on files outside this task's
   ownership.

   M1-T31: each half now takes the id of the .opb row it justifies against, because
   [Linear.make]'s [~row_id] is required. The ids are the ones
   [Encoding.add_equality] just handed back and not invented, so the scene builders
   below have to post the encoding first -- which is why they return it. They used to
   build the store and the encoding in two unrelated functions, with the propagator
   instances naming no row at all and falling back on an ambient one that these tests
   asserted was never consulted. *)
let eq_pair store a b ~le_id ~ge_id =
  ( Linear.make ~row_id:le_id store [ (1, a); (-1, b) ] 0,
    Linear.make ~row_id:ge_id store [ (-1, a); (1, b) ] 0 )

let sum_eq_pair store terms rhs ~le_id ~ge_id =
  ( Linear.make ~row_id:le_id store terms rhs,
    Linear.make ~row_id:ge_id store (List.map (fun (c, x) -> (-c, x)) terms) (-rhs) )

(* [Encoding.add_equality] returns [(geq, leq)] -- see [Lin_eq.make]'s header, which
   pairs them the same way round. *)
let sat_scene () =
  let e = Encoding.create () in
  List.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) sat_domains;
  let ge_a, le_a =
    Encoding.add_equality e [ (1, Lit.ge "x1" 1); (-1, Lit.ge "x2" 1) ] 0
  in
  let ge_b, le_b =
    Encoding.add_equality e
      [ (1, Lit.ge "x1" 1); (1, Lit.ge "x2" 1); (1, Lit.ge "x3" 1) ]
      2
  in
  let store = mk_store sat_domains in
  let x1, x2, x3 = (var 0, var 1, var 2) in
  let le1, ge1 = eq_pair store x1 x2 ~le_id:le_a ~ge_id:ge_a in
  let le2, ge2 =
    sum_eq_pair store [ (1, x1); (1, x2); (1, x3) ] 2 ~le_id:le_b ~ge_id:ge_b
  in
  let engine =
    Engine.create
      [ pack_linear 0 le1; pack_linear 1 ge1; pack_linear 2 le2; pack_linear 3 ge2 ]
  in
  (store, engine, e)

let sat_check (assignment : Search.assignment) =
  let v i = List.assoc (var i) assignment in
  v 0 = v 1 && v 0 + v 1 + v 2 = 2

let unsat_domains = [ ("x1", 0, 1); ("x2", 0, 1) ]

let unsat_scene () =
  let e = Encoding.create () in
  List.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) unsat_domains;
  let ge_a, le_a =
    Encoding.add_equality e [ (1, Lit.ge "x1" 1); (-1, Lit.ge "x2" 1) ] 0
  in
  let ge_b, le_b = Encoding.add_equality e [ (1, Lit.ge "x1" 1); (1, Lit.ge "x2" 1) ] 1 in
  let store = mk_store unsat_domains in
  let x1, x2 = (var 0, var 1) in
  let le1, ge1 = eq_pair store x1 x2 ~le_id:le_a ~ge_id:ge_a in
  let le2, ge2 = sum_eq_pair store [ (1, x1); (1, x2) ] 1 ~le_id:le_b ~ge_id:ge_b in
  let engine =
    Engine.create
      [ pack_linear 0 le1; pack_linear 1 ge1; pack_linear 2 le2; pack_linear 3 ge2 ]
  in
  (store, engine, e)

(* M1-T31: a [ctx] has no ambient row any more, so there is no [~model_id] thunk here
   to assert is never consulted. Every explanation names its own row. *)
let mk_ctx writer encoding = Justify.create ~writer ~encoding

(* ===================================================================== *)
(* 2 and 3. Search functional behaviour: SAT with I-S1's independent      *)
(* check, UNSAT with I-S2/I-S3.                                          *)
(* ===================================================================== *)

let scratch_writer () =
  let path = Filename.temp_file "baguette_engine" ".pbp" in
  let oc = open_out path in
  (path, oc)

let test_search_finds_and_verifies_a_solution () =
  let store, engine, encoding = sat_scene () in
  let path, oc = scratch_writer () in
  let writer = Writer.create ~comments:false ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  let entry_level = Store.level store in
  let outcome = Search.solve ~engine ~store ~ctx ~check:sat_check () in
  close_out oc;
  Sys.remove path;
  (match outcome with
  | Search.Unsat ->
      incr failures;
      Printf.printf "FAIL search: expected Sat, got Unsat\n"
  | Search.Sat assignment ->
      check "search: solution independently satisfies every constraint (I-S1)"
        (sat_check assignment));
  check "search: decision level restored on return (I-S3)"
    (Store.level store = entry_level)

let test_search_exhausts_and_reports_unsat () =
  let store, engine, encoding = unsat_scene () in
  let path, oc = scratch_writer () in
  let writer = Writer.create ~comments:false ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  let entry_level = Store.level store in
  let outcome = Search.solve ~engine ~store ~ctx ~check:(fun _ -> true) () in
  close_out oc;
  Sys.remove path;
  check "search: exhausts and reports UNSAT (I-S2)"
    (match outcome with Search.Unsat -> true | Search.Sat _ -> false);
  check "search: decision level restored on return (I-S3)"
    (Store.level store = entry_level)

(* ===================================================================== *)
(* 5. BAGUETTE_PROOF_AUDIT: an empty live set at conclusion (I-X2).       *)
(*                                                                       *)
(* [Writer.create ~audit:true] is used throughout this file rather than  *)
(* relying on the environment variable -- [Writer.audit_enabled] is only *)
(* consulted when the optional argument is *omitted*, so passing the     *)
(* flag explicitly exercises exactly the same audit machinery            *)
(* BAGUETTE_PROOF_AUDIT=1 would, deterministically. Both the SAT and the *)
(* UNSAT proof above already run under it (a raised [Writer.Audit_failed] *)
(* would have shown up as an uncaught exception there); this test makes  *)
(* the "empty live set at conclusion" check explicit and independent of  *)
(* whether [Search.solve] happened to raise. *)
(* ===================================================================== *)

let test_audit_empty_at_conclusion () =
  let run build_scene check =
    let store, engine, encoding = build_scene () in
    let path, oc = scratch_writer () in
    let writer = Writer.create ~comments:false ~audit:true oc in
    Encoding.start_proof encoding writer;
    let ctx = mk_ctx writer encoding in
    let live_before_conclusion = ref (-1) in
    (* [Search.solve] calls [Writer.conclusion] itself, which is also where the audit
       check runs; capture live_count from inside by wrapping conclusion is not
       possible without touching Writer, so instead this reruns the same recipe
       [Search.solve] uses up to (but not including) conclusion is not exposed either.
       What *is* directly observable: [Writer.conclusion] would have raised
       [Writer.Audit_failed] if the live set were non-empty, and it did not -- so
       check that no exception escaped, and separately confirm the writer's live
       count really is zero right after, which is the same thing the audit itself
       asserted internally. *)
    let outcome = Search.solve ~engine ~store ~ctx ~check () in
    live_before_conclusion := Writer.For_tests.live_count writer;
    close_out oc;
    Sys.remove path;
    (outcome, !live_before_conclusion)
  in
  let _, live_sat = run sat_scene sat_check in
  check "audit: SAT proof's live set is empty at conclusion (I-X2)" (live_sat = 0);
  let _, live_unsat = run unsat_scene (fun _ -> true) in
  check "audit: UNSAT proof's live set is empty at conclusion (I-X2)" (live_unsat = 0)

(* ===================================================================== *)
(* 4. veripb accepts the proof of a real search -- SAT and UNSAT, each    *)
(*    with a backtrack. This is the check that matters.                  *)
(* ===================================================================== *)

(* Which checker to run: lib/proof/checker.ml, shared with scripts/checker.sh.
   Every test module open-coded this search, and every copy resolved it differently --
   so a project-wide choice of checker lived in nine places and could silently mean a
   build nobody intended (M1-T18). [None] is a FAILURE at every
   call site below, never a skip. *)
let veripb_path () = Baguette_proof.Checker.find ()

let run_veripb ~name ~build =
  match veripb_path () with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- invariant I-X1 was NOT checked. Install it (see \
         docs/PROOF-FORMAT.md) and re-run; do not treat this as a pass.\n"
        name
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_engine_veripb" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let opb, pbp = build dir in
      let log = Filename.concat dir "log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
      in
      let out =
        let ic = open_in_bin log in
        let s = really_input_string ic (in_channel_length ic) in
        close_in ic;
        s
      in
      if rc = 0 then Printf.printf "ok   %s (I-X1)\n" name
      else (
        incr failures;
        Printf.printf "FAIL %s: veripb rejected the proof (I-X1)\n%s\n" name out;
        Printf.printf "  model: %s\n  proof: %s\n" opb pbp);
      List.iter (fun f -> try Sys.remove f with _ -> ()) [ opb; pbp; log ];
      try Sys.rmdir dir with _ -> ())

let build_search_sat_proof dir =
  let store, engine, encoding = sat_scene () in
  let opb = Filename.concat dir "search_sat.opb" in
  let pbp = Filename.concat dir "search_sat.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x1 = x2; x1 + x2 + x3 = 2" ] encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  (match Search.solve ~engine ~store ~ctx ~check:sat_check () with
  | Search.Sat _ -> ()
  | Search.Unsat -> failwith "build_search_sat_proof: expected Sat");
  close_out oc;
  (opb, pbp)

let build_search_unsat_proof dir =
  let store, engine, encoding = unsat_scene () in
  let opb = Filename.concat dir "search_unsat.opb" in
  let pbp = Filename.concat dir "search_unsat.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x1 = x2; x1 + x2 = 1" ] encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  (match Search.solve ~engine ~store ~ctx ~check:(fun _ -> true) () with
  | Search.Unsat -> ()
  | Search.Sat _ -> failwith "build_search_unsat_proof: expected Unsat");
  close_out oc;
  (opb, pbp)

(* ===================================================================== *)
(* 6. M1-T55. A decision whose push settles past a hole, and the bridge  *)
(*    line that puts the settle on the page.                             *)
(* ===================================================================== *)

(* [hx], [hy] in 0..2 with [hx <> 1], [hx = hy] and [hx <> hy].

   Every part of that is load-bearing, and the shape is the one M1-T44/M2-T11 describe:

     - [hx <> 1] is a disequality with one term, so it prunes at the root and punches a
       hole strictly inside [0, 2]. No bound moves, so lib/core/trace.ml writes no line
       for it -- the exclusion is on the page only as the .opb rows of that disequality.
     - [hx <> hy] has two unfixed terms, so it infers nothing at the root. That is what
       makes the search *have* to branch rather than being handed the answer by
       propagation (the blind spot test/models/guess_wrong_sat.fzn's header records).
     - [hx = hy] beside it makes the model UNSAT, so both branches fail and both nogoods
       are emitted -- including the high side's, which is the one the settle is under.

   So at the root fixpoint [hx] is {0, 2}: [first_fail] picks it (size 2 against [hy]'s
   3), docs/SPEC.md 3.4's indomain_min splits at [lo = 0], and [explore_ge] pushes
   [set_lo hx 1] -- straight onto the hole, which [Domain.settle] walks to 2. The trail
   then records [hx >= 2] while the nogood negates [hx_ge_1].
   [test_hole_split_precondition] asserts that precondition directly instead of trusting
   this paragraph, because an instance that has stopped exhibiting the defect it was
   written for is this project's signature failure (M1-T45, M1-T50). *)
let hole_domains = [ ("hx", 0, 2); ("hy", 0, 2) ]

let hole_scene () =
  let e = Encoding.create () in
  List.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) hole_domains;
  ignore (Encoding.add_int_lin_ne e [ (1, "hx") ] 1 : int * int);
  let le_id = Encoding.add_int_lin_le e [ (1, "hx"); (-1, "hy") ] 0 in
  let ge_id = Encoding.add_int_lin_le e [ (-1, "hx"); (1, "hy") ] 0 in
  ignore (Encoding.add_int_lin_ne e [ (1, "hx"); (-1, "hy") ] 0 : int * int);
  let store = mk_store hole_domains in
  let hx, hy = (var 0, var 1) in
  let le, ge = eq_pair store hx hy ~le_id ~ge_id in
  let ne_hole = Ne.make store [ (1, hx) ] 1 in
  let ne_pair = Ne.make store [ (1, hx); (-1, hy) ] 0 in
  let engine =
    Engine.create
      [ pack_linear 0 le; pack_linear 1 ge; pack_ne 2 ne_hole; pack_ne 3 ne_pair ]
  in
  (store, engine, e)

let test_hole_split_precondition () =
  let store, engine, _ = hole_scene () in
  (match Engine.propagate engine store with
  | Engine.Conflict _ ->
      check "M1-T55: the hole scene reaches a root fixpoint rather than failing there"
        false
  | Engine.Fixpoint -> ());
  let d = Store.get store (var 0) in
  check
    "M1-T55: at the root fixpoint hx is unfixed with lo = 0 and lo + 1 a HOLE -- so \
     spec_order splits at 0 and the high push settles past 1"
    (Domain.size d > 1 && Domain.lo d = 0 && (not (Domain.mem d 1)) && Domain.mem d 2);
  check "M1-T55: hy is the wider domain, so first_fail branches on hx"
    (Domain.size (Store.get store (var 1)) > Domain.size d)

let build_hole_split_proof dir =
  let store, engine, encoding = hole_scene () in
  let opb = Filename.concat dir "hole_split.opb" in
  let pbp = Filename.concat dir "hole_split.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "hx <> 1; hx = hy; hx <> hy" ] encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  (match Search.solve ~engine ~store ~ctx ~check:(fun _ -> true) () with
  | Search.Unsat -> ()
  | Search.Sat _ -> failwith "build_hole_split_proof: expected Unsat");
  close_out oc;
  (opb, pbp)

let read_file path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let contains needle s =
  let n = String.length needle and m = String.length s in
  let rec go i = i + n <= m && (String.sub s i n = needle || go (i + 1)) in
  n = 0 || go 0

let lines_of s = String.split_on_char '\n' s

(* The bridge this scene must produce, as bytes. Deliberately a literal string and not
   something rebuilt out of [Lit]: a fix that computed the right clause and then failed
   to write it would satisfy a check phrased in terms of [Lit], and "the check could not
   see its own subject fail" is the thing this project keeps getting caught by. *)
let hole_bridge_body = "+1 hx_ge_2 +1 ~hx_ge_1 >= 1"

(* Is this line derivable from the model *alone*? A one-rule proof: load the .opb, state
   the line, conclude nothing. VeriPB accepts `conclusion NONE`. The same question
   test/unit/test_trace.ml asks of every trace line, asked here of the bridge -- which is
   the whole claim the bridge makes, since it is decision-free for this scene (the split
   is at the root, so it has no ancestors to carry).

   **What this check cannot see, measured rather than assumed.** It confirms the bridge is
   derivable. It does NOT discriminate a correct bridge from an over-strong one, and the
   reason is structural, not a defect in the wiring:

     - this scene's .opb is unsatisfiable, and every clause over its variables is
       therefore entailed by it -- `rup +1 hx_ge_2 >= 1`, the bridge with its own
       assumption dropped, verifies standalone here too;
     - and that is not cured by moving to a satisfiable scene. [spec_order] is low-side
       first, so it enters the high side of a hole split only when [x = lo] has just
       failed *under the ancestor decisions* -- which is to say the claim literal is
       entailed under those ancestors wherever a bridge exists at all. A scene where it
       is not would need the hole split to sit under a decision path that fails while
       some other path has a solution with [x = lo].

   So the discriminating check here is the byte-exact one above, which reddens under all
   three of "the bridge is not emitted", "its claim is off by one" and "its assumption is
   dropped". This one is the I-X1 statement -- the line veripb is asked to accept really
   is accepted, standing alone, with no search and no other derived constraint in the
   database. Both are worth having and neither is the other. *)
let standalone_verifies ~veripb ~dir ~opb ~n_model rule_line =
  let t s = s ^ " ;" in
  let pbp = Filename.concat dir "standalone.pbp" in
  let oc = open_out pbp in
  output_string oc
    (String.concat "\n"
       [
         "pseudo-Boolean proof version 3.0";
         t (Printf.sprintf "f %d" n_model);
         rule_line;
         t "output NONE";
         t "conclusion NONE";
         t "end pseudo-Boolean proof";
         "";
       ]);
  close_out oc;
  let log = Filename.concat dir "standalone.log" in
  let rc =
    Sys.command
      (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb) (Filename.quote opb)
         (Filename.quote pbp) (Filename.quote log))
  in
  (rc = 0, read_file log)

let test_hole_split_bridge () =
  let name = "M1-T55: the bridge for a decision that settled past a hole" in
  match veripb_path () with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- the bridge was NOT checked. Install it and re-run; \
         do not treat this as a pass.\n"
        name
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_hole_split" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let opb, pbp = build_hole_split_proof dir in
      let proof = read_file pbp in
      (* 1. The line is on the page at all. *)
      let bridge_line =
        List.find_opt
          (fun l -> contains "rup" l && contains hole_bridge_body l)
          (lines_of proof)
      in
      (match bridge_line with
      | None ->
          incr failures;
          Printf.printf
            "FAIL %s: no `rup %s` in the emitted proof. The decision's push settled from \
             hx >= 1 onto hx >= 2 and nothing said so, which is the M1-T55 defect.\n\
            \  proof: %s\n"
            name hole_bridge_body pbp
      | Some l -> Printf.printf "ok   %s is emitted (%s)\n" name (String.trim l));
      (* 2. It is a real consequence of the model, not decoration. *)
      let n_model =
        List.fold_left
          (fun acc l ->
            match String.split_on_char ' ' (String.trim l) with
            | "f" :: n :: _ -> ( try int_of_string n with _ -> acc)
            | _ -> acc)
          0 (lines_of proof)
      in
      (match bridge_line with
      | None -> ()
      | Some l -> (
          match standalone_verifies ~veripb ~dir ~opb ~n_model (String.trim l) with
          | true, _ ->
              Printf.printf
                "ok   %s verifies STANDALONE against the .opb (I-X1, and it is not \
                 decoration)\n"
                name
          | false, log ->
              incr failures;
              Printf.printf
                "FAIL %s: the bridge is NOT derivable from the model alone. %s\n\
                \  model: %s\n"
                name log opb));
      (* 3. And the whole proof still verifies, bridge and all. *)
      let log = Filename.concat dir "whole.log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
      in
      if rc = 0 then
        Printf.printf "ok   %s: the whole hole-split proof verifies (I-X1)\n" name
      else (
        incr failures;
        Printf.printf "FAIL %s: veripb rejected the hole-split proof (I-X1)\n%s\n" name
          (read_file log));
      List.iter
        (fun f -> try Sys.remove f with _ -> ())
        [
          opb;
          pbp;
          log;
          Filename.concat dir "standalone.pbp";
          Filename.concat dir "standalone.log";
        ];
      try Sys.rmdir dir with _ -> ())

(* ===================================================================== *)
(* 7. M1-T36. The node counter, and the fact that it is NOT the level    *)
(*    marker count the benchmark used to report in its place.            *)
(* ===================================================================== *)

(* How many level markers does a proof contain? This is the benchmark's old `lvl` proxy,
   transcribed. The spelling is [Writer.level_marker]'s -- there is no set-level RULE at
   all (D-0024), so [Writer.set_level] leaves the comment `% level l` -- and it is asked
   for here rather than hardcoded, so a test that pins a count cannot silently start
   counting nothing if the spelling moves. *)
let level_markers pbp =
  List.length
    (List.filter
       (fun l ->
         let l = String.trim l in
         let after p =
           String.length l > String.length p
           && String.sub l 0 (String.length p) = p
           &&
           let rest =
             String.sub l (String.length p) (String.length l - String.length p)
           in
           rest <> "" && String.for_all (fun c -> c >= '0' && c <= '9') rest
         in
         after "% level ")
       (lines_of (read_file pbp)))

let check_eq name got want =
  if got = want then Printf.printf "ok   %s (%d)\n" name got
  else (
    incr failures;
    Printf.printf "FAIL %s: got %d, want %d\n" name got want)

(* [unsat_scene] is x1 = x2 and x1 + x2 = 1 over 0..1, and its tree is small enough to
   write down by hand rather than record whatever the counter happens to say -- which is
   the whole point, since a counter checked against its own output checks nothing.

   Root: no bound moves (x1 + x2 = 1 with both in 0..1 tightens nothing), so the root is
   a fixpoint with two unfixed variables. [first_fail] breaks the size tie by index and
   picks x1; [spec_order] splits at [lo = 0]. The low side fixes x1 = 0, which forces
   x2 = 0 and contradicts the sum; the high side fixes x1 = 1, which forces x2 = 1 and
   contradicts it again. So: ONE decision, TWO children, and the root.

   nodes = 3, decisions = 1, max_depth = 1. *)
let unsat_tree = (3, 1, 1)

(* And the marker count that same run's proof carries, pinned as a number rather than
   compared to the nodes. Both numbers are pinned so that a change in either one reddens,
   and one changed: M2-L3 introduces a learned clause at level 0 through
   [Justify.with_level] (D-0045's addendum), which is a marker pair per learned clause on
   top of the branching's own -- a cost D-0045 states and does not hide.

   3 nodes and 7 markers here; 3 nodes and 4 markers on [sat_tree_markers]'s scene. The
   finding is unchanged and is if anything louder than when the two read 3 and 2: the
   proxy is neither the node count nor a multiple of it, and it now moves with the
   DERIVATION shape as well as the tree's -- which is precisely the confusion D-0026's
   claim cannot be tested through. The tree itself did not move: nodes, decisions and
   depth are all still what [unsat_tree] pins, and M2-L3's backjump does not fire on a
   one-decision tree because there is no intervening level to skip. *)
let unsat_markers = 7
let sat_tree_markers = (3, 1, 4)
let node_stats = ref None
let sat_node_stats = ref None

let build_node_count_proof dir =
  let store, engine, encoding = unsat_scene () in
  let opb = Filename.concat dir "nodes.opb" in
  let pbp = Filename.concat dir "nodes.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x1 = x2; x1 + x2 = 1" ] encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  let stats = Search.stats_create () in
  (match Search.solve ~engine ~store ~ctx ~check:(fun _ -> true) ~stats () with
  | Search.Unsat -> ()
  | Search.Sat _ -> failwith "build_node_count_proof: expected Unsat");
  close_out oc;
  node_stats := Some (stats, level_markers pbp);
  (opb, pbp)

(* The counts themselves, read back from the run [run_veripb] just checked. Asserting
   them there rather than in a run of its own is deliberate: the numbers then describe a
   search whose proof a real checker accepted, so "a test that does not check the proof
   is half a test" holds for the counter too. *)
let test_node_counts () =
  match !node_stats with
  | None ->
      incr failures;
      print_endline
        "FAIL M1-T36: the node-count proof was never built, so nothing was counted"
  | Some (st, markers) ->
      let n, d, depth = unsat_tree in
      check_eq "M1-T36: nodes visited on the hand-derived UNSAT tree" st.Search.nodes n;
      check_eq "M1-T36: decisions taken on it" st.Search.decisions d;
      check_eq "M1-T36: tree depth reached" st.Search.max_depth depth;
      check "M1-T36: nodes = 2 * decisions + 1 -- the tree was exhausted"
        (Search.stats_consistent st ~exhausted:true);
      check_eq "M1-T36: level markers in the same proof -- the old `lvl` proxy" markers
        unsat_markers

(* And the other half of the identity: a search that stops at the first solution has
   NOT visited both sides of every decision, so only the inequality may be asserted.
   [sat_scene] is x1 = x2 and x1 + x2 + x3 = 2 over the same widths. *)
let test_node_counts_sat () =
  let store, engine, encoding = sat_scene () in
  let path, oc = scratch_writer () in
  let writer = Writer.create ~comments:false ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  let stats = Search.stats_create () in
  let outcome = Search.solve ~engine ~store ~ctx ~check:sat_check ~stats () in
  close_out oc;
  let markers = level_markers path in
  Sys.remove path;
  check "M1-T36: the SAT scene is still SAT with a stats record threaded through it"
    (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
  check "M1-T36: nodes <= 2 * decisions + 1 on a search stopped at a solution"
    (Search.stats_consistent stats ~exhausted:false);
  check "M1-T36: the root alone is a node, so a search that ran counts at least one"
    (stats.Search.nodes >= 1);
  let n, d, m = sat_tree_markers in
  check_eq "M1-T36: nodes visited before the first solution" stats.Search.nodes n;
  check_eq "M1-T36: decisions taken before it" stats.Search.decisions d;
  check_eq "M1-T36: level markers in the SAT proof" markers m;
  sat_node_stats := Some (stats, markers)

(* THE POINT OF THE ROW, and it can only be made by comparing two trees. The proxy is
   not the node count, and it is not a fixed multiple of it either: the UNSAT scene has
   3 nodes and 3 markers, the SAT scene has 3 nodes and 2 markers. Same node count,
   different marker count -- so a benchmark holding only the markers cannot tell whether
   the tree moved, which is exactly what D-0026's claim needs it to be able to do.
   A change that made this counter read the proof back, or a scaling that pretended one
   number is the other times a constant, reddens here. *)
let test_marker_proxy_is_not_the_node_count () =
  match (!node_stats, !sat_node_stats) with
  | Some (u, um), Some (sa, sm) ->
      check
        "M1-T36: two trees with the SAME node count carry DIFFERENT marker counts -- the \
         proxy is neither the node count nor a multiple of it"
        (u.Search.nodes = sa.Search.nodes && um <> sm)
  | _ ->
      incr failures;
      print_endline
        "FAIL M1-T36: one of the two runs did not record its counts, so the proxy \
         comparison was NOT made"

(* ===================================================================== *)
(* 8. M1-T45. Every branching shape random_order's hole guard refused,   *)
(*    forced deliberately, and the real checker over each proof.          *)
(* ===================================================================== *)

(* The guard's own condition, transcribed: it would take a split at [k] only when both
   [k] and [k + 1] were in the domain. Everything else it refused, and this predicate is
   what says a shape below is one of those -- rather than a comment claiming it is. *)
let guard_refused d k = not (Domain.mem d k && Domain.mem d (k + 1))

(* An order that makes one chosen decision and otherwise defers to the normative one.
   This is how the refused shapes get exercised DELIBERATELY instead of being waited for:
   [random_order] would reach them at 0.4% of its draws, which is a measurement, not a
   test. *)
let forced_order (wanted : (Var.t * int * bool) list) store cands =
  let rec pick = function
    | [] -> Search.spec_order store cands
    | (v, k, hf) :: rest ->
        let d = Store.get store v in
        if Array.exists (fun c -> c = v) cands && k >= Domain.lo d && k < Domain.hi d then
          Search.Split { Search.d_var = v; d_split = k; d_high_first = hf }
        else pick rest
  in
  pick wanted

(* [hx] in 0..4 with a hole punched at each of [holes], [hy] in 0..4, [hx = hy] and
   [hx <> hy]. Built to the same recipe as [hole_scene] above and for the same reasons:
   the disequalities punch interior holes at the root without moving a bound, [hx <> hy]
   has two unfixed terms so it infers nothing and the search must branch, and [hx = hy]
   beside it makes the model UNSAT so BOTH children emit a nogood -- which is where a
   settled decision has to be bridged. Width 5, so the order encoding stays small and
   the declared-width lint has nothing to say. *)
let sweep_domains = [ ("hx", 0, 4); ("hy", 0, 4) ]

let sweep_scene holes =
  let e = Encoding.create () in
  List.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) sweep_domains;
  List.iter
    (fun h -> ignore (Encoding.add_int_lin_ne e [ (1, "hx") ] h : int * int))
    holes;
  let le_id = Encoding.add_int_lin_le e [ (1, "hx"); (-1, "hy") ] 0 in
  let ge_id = Encoding.add_int_lin_le e [ (-1, "hx"); (1, "hy") ] 0 in
  ignore (Encoding.add_int_lin_ne e [ (1, "hx"); (-1, "hy") ] 0 : int * int);
  let store = mk_store sweep_domains in
  let hx, hy = (var 0, var 1) in
  let le, ge = eq_pair store hx hy ~le_id ~ge_id in
  let props =
    pack_linear 0 le :: pack_linear 1 ge
    :: List.mapi (fun i h -> pack_ne (2 + i) (Ne.make store [ (1, hx) ] h)) holes
    @ [ pack_ne (2 + List.length holes) (Ne.make store [ (1, hx); (-1, hy) ] 0) ]
  in
  (store, Engine.create props, e)

(* Three variables in 0..2, each with its middle value punched out, and a disequality
   against every sum they can reach. Three unfixed terms infer nothing, and two still
   infer nothing, so the search must take TWO decisions before propagation can close a
   branch -- which is what puts a settled hole decision in [bridges]' ANCESTORS list
   rather than only in its own conjunct. The depth-1 sweep above cannot reach that. *)
let deep_domains = [ ("dx", 0, 2); ("dy", 0, 2); ("dz", 0, 2) ]

let deep_scene () =
  let e = Encoding.create () in
  List.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) deep_domains;
  List.iter
    (fun n -> ignore (Encoding.add_int_lin_ne e [ (1, n) ] 1 : int * int))
    [ "dx"; "dy"; "dz" ];
  let terms = [ (1, "dx"); (1, "dy"); (1, "dz") ] in
  List.iter
    (fun c -> ignore (Encoding.add_int_lin_ne e terms c : int * int))
    [ 0; 2; 4; 6 ];
  let store = mk_store deep_domains in
  let dx, dy, dz = (var 0, var 1, var 2) in
  let holes =
    List.mapi (fun i v -> pack_ne i (Ne.make store [ (1, v) ] 1)) [ dx; dy; dz ]
  in
  let sums =
    List.mapi
      (fun i c -> pack_ne (3 + i) (Ne.make store [ (1, dx); (1, dy); (1, dz) ] c))
      [ 0; 2; 4; 6 ]
  in
  (store, Engine.create (holes @ sums), e)

(* One shape: build the scene, force the decisions, solve to UNSAT, hand the proof to
   the real checker. Returns [None] on acceptance and [Some complaint] on rejection --
   and a missing checker is a rejection here, never a skip (I-X1). *)
let run_shape ~veripb ~dir ~tag ~scene ~opb_comment ~wanted =
  let store, engine, encoding = scene () in
  let opb = Filename.concat dir (tag ^ ".opb") in
  let pbp = Filename.concat dir (tag ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ opb_comment ] encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  let stats = Search.stats_create () in
  let outcome =
    Search.solve ~engine ~store ~ctx
      ~check:(fun _ -> true)
      ~stats ~order:(forced_order wanted) ()
  in
  close_out oc;
  let verdict =
    match outcome with
    | Search.Sat _ -> Some "the scene was SAT, so no child nogood was emitted"
    | Search.Unsat ->
        let log = Filename.concat dir (tag ^ ".log") in
        let rc =
          Sys.command
            (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
               (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
        in
        let out = read_file log in
        (try Sys.remove log with _ -> ());
        if rc = 0 then None else Some out
  in
  (* Kept only when it is the evidence of a rejection. *)
  if verdict = None then List.iter (fun f -> try Sys.remove f with _ -> ()) [ opb; pbp ];
  (verdict, stats.Search.nodes)

(* The sweep. Every interior hole pattern of a width-5 domain, crossed with every split
   position and both child orders; the ones the guard would have refused are forced and
   checked, and the ones it would have allowed are counted separately so that the
   "refused" figure is a proportion of something and not a bare number.

   THE ROW'S BAR, BOTH WAYS ROUND. M1-T45 asked for "an instance showing what it
   catches" before the shapes could be taken back. A rejection here IS that instance and
   would put the guard back; no rejection over the whole enumeration, with the count
   printed, is the other answer -- and the count is printed precisely so that "no
   instance found" comes with the size of the search that failed to find one. *)
let test_hole_split_sweep () =
  match veripb_path () with
  | None ->
      incr failures;
      print_endline
        "FAIL M1-T45: veripb not found -- NOT ONE hole-split shape was checked. This is \
         not a pass; install it (docs/PROOF-FORMAT.md) and re-run."
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_holesweep" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let refused = ref 0 and allowed = ref 0 and rejected = ref 0 in
      let patterns =
        [ []; [ 1 ]; [ 2 ]; [ 3 ]; [ 1; 2 ]; [ 1; 3 ]; [ 2; 3 ]; [ 1; 2; 3 ] ]
      in
      List.iter
        (fun holes ->
          (* The root fixpoint's domain is what the guard would have inspected, so read
             it from a propagated store rather than computing it from [holes]. *)
          let probe, probe_engine, _ = sweep_scene holes in
          (match Engine.propagate probe_engine probe with
          | Engine.Conflict _ ->
              incr failures;
              Printf.printf
                "FAIL M1-T45: the sweep scene with holes %s failed at the root, so it \
                 branches at nothing\n"
                (String.concat "," (List.map string_of_int holes))
          | Engine.Fixpoint -> ());
          let d = Store.get probe (var 0) in
          for k = Domain.lo d to Domain.hi d - 1 do
            if not (guard_refused d k) then incr allowed
            else
              List.iter
                (fun hf ->
                  incr refused;
                  let tag =
                    Printf.sprintf "h%s_k%d_%s"
                      (String.concat "" (List.map string_of_int holes))
                      k
                      (if hf then "hi" else "lo")
                  in
                  match
                    run_shape ~veripb ~dir ~tag
                      ~scene:(fun () -> sweep_scene holes)
                      ~opb_comment:"hx has interior holes; hx = hy; hx <> hy"
                      ~wanted:[ (var 0, k, hf) ]
                  with
                  | None, _ -> ()
                  | Some why, _ ->
                      incr rejected;
                      Printf.printf
                        "FAIL M1-T45: veripb REJECTED the hole split holes=[%s] k=%d \
                         high_first=%b -- THIS is the instance the guard catches, and it \
                         belongs back\n\
                         %s\n"
                        (String.concat "," (List.map string_of_int holes))
                        k hf why)
                [ false; true ]
          done)
        patterns;
      check
        "M1-T45: the sweep really did reach shapes the guard refused (a sweep that \
         reached none would pass vacuously)"
        (!refused > 0);
      check
        "M1-T45: and shapes it allowed too, so `refused` is a proportion and not a bare \
         count"
        (!allowed > 0);
      (* Pinned, not compared to itself. The enumeration over eight interior hole
         patterns x four split positions x two child orders yields exactly these two
         counts; a change that quietly stopped enumerating -- a pattern dropped, a loop
         bound slipped -- would otherwise still print a confident "0 rejected". *)
      check_eq "M1-T45: hole-split shapes the guard used to refuse, forced and checked"
        !refused 40;
      check_eq "M1-T45: and shapes it would have allowed, in the same enumeration"
        !allowed 12;
      if !rejected = 0 then
        Printf.printf
          "ok   M1-T45: %d previously-refused hole-split shapes forced (against %d the \
           guard allowed), 0 rejected by veripb\n"
          !refused !allowed
      else (
        incr failures;
        Printf.printf "FAIL M1-T45: %d of %d refused shapes were rejected\n" !rejected
          !refused);
      try Sys.rmdir dir with _ -> ())

(* And the depth-2 case, which the sweep above structurally cannot reach: a settled hole
   decision sitting in [bridges]' ancestor list, not just in its own conjunct. *)
let test_hole_split_with_settled_ancestor () =
  match veripb_path () with
  | None ->
      incr failures;
      print_endline
        "FAIL M1-T45: veripb not found -- the ancestor case was NOT checked. Not a pass."
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_holedeep" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      (* The precondition, asserted rather than asserted-in-a-comment: at the root every
         one of the three variables is {0, 2}, so a split at 1 is refused on each, and
         propagation infers nothing -- so the search has to take two of them. *)
      let probe, probe_engine, _ = deep_scene () in
      (match Engine.propagate probe_engine probe with
      | Engine.Conflict _ ->
          incr failures;
          print_endline "FAIL M1-T45: the depth-2 scene failed at the root"
      | Engine.Fixpoint -> ());
      let ok_hole v =
        let d = Store.get probe v in
        Domain.lo d = 0 && Domain.hi d = 2 && (not (Domain.mem d 1)) && guard_refused d 1
      in
      check
        "M1-T45: in the depth-2 scene every variable is {0, 2} at the root, so a split \
         at 1 is one the guard refused"
        (ok_hole (var 0) && ok_hole (var 1) && ok_hole (var 2));
      List.iter
        (fun hf ->
          match
            run_shape ~veripb ~dir
              ~tag:(Printf.sprintf "deep_%s" (if hf then "hi" else "lo"))
              ~scene:deep_scene
              ~opb_comment:"dx, dy, dz in {0, 2}; dx + dy + dz <> 0, 2, 4, 6"
              ~wanted:[ (var 0, 1, hf); (var 1, 1, hf); (var 2, 1, hf) ]
          with
          | None, nodes ->
              check
                (Printf.sprintf
                   "M1-T45: a hole split under a SETTLED hole ancestor verifies \
                    (high_first=%b, %d nodes)"
                   hf nodes)
                (nodes > 3)
          | Some why, _ ->
              incr failures;
              Printf.printf
                "FAIL M1-T45: veripb REJECTED a hole split under a settled hole ancestor \
                 (high_first=%b) -- the guard belongs back\n\
                 %s\n"
                hf why)
        [ false; true ];
      try Sys.rmdir dir with _ -> ())

(* ===================================================================== *)
(* M2-T6: the per-engine propagation counters GCS prints under -s.        *)
(* ===================================================================== *)

(* Two propagators on disjoint variables: [x <= 2] over x in 0..4 prunes on its first
   run (EFFECTFUL), [y <= 9] over y in 0..4 never prunes. The queue is seeded with both,
   so the first pass is one effectful run and one empty one. Before M2-T6's veto,
   [x <= 2]'s own pruning of x then woke it once more, for a third, empty run; Linear's
   idempotence claim is honoured now (no aliased variable), so that wake is VETOED and
   counted as such, and the count is 2. *)
let counters_expected_runs = 2

let test_counters_effectful_and_not () =
  let store = mk_store [ ("x", 0, 4); ("y", 0, 4) ] in
  let lx = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0) ] 2 in
  let ly = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 1) ] 9 in
  let engine = Engine.create [ pack_linear 0 lx; pack_linear 1 ly ] in
  let c = Engine.counters engine in
  check "counters: a fresh engine starts at zero (per engine, not process-global)"
    (c.Engine.c_runs = 0 && c.Engine.c_effectful = 0 && c.Engine.c_contra = 0);
  (match Engine.propagate engine store with
  | Engine.Conflict _ ->
      incr failures;
      Printf.printf "FAIL counters: unexpected conflict\n"
  | Engine.Fixpoint -> ());
  check "counters: x <= 2 did prune" (Domain.hi (Store.get store (var 0)) = 2);
  check
    (Printf.sprintf "counters: runs = %d (got %d)" counters_expected_runs c.Engine.c_runs)
    (c.Engine.c_runs = counters_expected_runs);
  check
    (Printf.sprintf "counters: exactly one run was effectful (got %d)"
       c.Engine.c_effectful)
    (c.Engine.c_effectful = 1);
  check "counters: no run contradicted" (c.Engine.c_contra = 0);
  check
    (Printf.sprintf "counters: exactly one self-wake was vetoed (got %d)"
       c.Engine.c_vetoed)
    (c.Engine.c_vetoed = 1);
  (* The audit does not count: re-running every propagator for I-P2 is not a run of the
     fixpoint loop, and a BAGUETTE_DEBUG run must report the same figures. *)
  Engine.check_fixpoint engine store;
  check "counters: the I-P2 re-checker's runs are not counted"
    (c.Engine.c_runs = counters_expected_runs)

let test_counters_contradicting () =
  let store = mk_store [ ("x", 0, 4); ("y", 0, 4) ] in
  let l = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] (-1) in
  let engine = Engine.create [ pack_linear 0 l ] in
  (match Engine.propagate engine store with
  | Engine.Conflict _ -> ()
  | Engine.Fixpoint ->
      incr failures;
      Printf.printf "FAIL counters: x + y <= -1 over 0..4 did not conflict\n");
  let c = Engine.counters engine in
  check "counters: the failing run is one run, contradicting, not effectful"
    (c.Engine.c_runs = 1 && c.Engine.c_contra = 1 && c.Engine.c_effectful = 0)

(* ===================================================================== *)
(* M2-T6 deliverable 2: the self-wake veto, the aliased-scope rule and    *)
(* the claim re-checker.                                                  *)
(* ===================================================================== *)

(* One variable in two terms of opposite sign: 2x - x <= 2 over x in 0..4, i.e. x <= 2.
   One Linear pass gets only to x <= 3 (the -x term's minimum moves when x's upper
   bound does), a second to x <= 2. Linear claims idempotence by family; the engine must
   REFUSE the claim here, re-wake the instance off its own pruning, and reach x <= 2. *)
let test_aliased_scope_refuses_the_claim () =
  let store = mk_store [ ("x", 0, 4) ] in
  let lin = Linear.make ~row_id:(unrendered_row ()) store [ (2, var 0); (-1, var 0) ] 2 in
  let inst = pack_linear 0 lin in
  check "alias: Linear's family claims idempotence" inst.Propagator.inst_idempotent;
  check "alias: and the engine refuses a claim over an aliased scope"
    (not (Engine.honours_claim inst));
  let engine = Engine.create [ inst ] in
  check "alias: so the instance is not vetoed" (not (Engine.vetoes_self engine 0));
  (match Engine.propagate engine store with
  | Engine.Conflict _ ->
      incr failures;
      Printf.printf "FAIL alias: unexpected conflict\n"
  | Engine.Fixpoint -> ());
  check
    (Printf.sprintf "alias: the re-wakes reach x <= 2 (hi = %d)"
       (Domain.hi (Store.get store (var 0))))
    (Domain.hi (Store.get store (var 0)) = 2);
  check "alias: and that is a genuine fixpoint (I-P2)"
    (raises_not_at_fixpoint engine store = None);
  (* The control: the SAME scene with the alias rule defeated by hand, by reporting a
     de-aliased scope ([inst_vars] = [x] once) so that the claim is honoured. The second
     pass is skipped and the pruning to x <= 2 is lost -- the failure the rule exists to
     prevent, and one only the I-P2 re-run (or, under BAGUETTE_DEBUG, the claim
     re-checker) can see. *)
  let store' = mk_store [ ("x", 0, 4) ] in
  let lin' =
    Linear.make ~row_id:(unrendered_row ()) store' [ (2, var 0); (-1, var 0) ] 2
  in
  let forced = { (pack_linear 0 lin') with Propagator.inst_vars = [ var 0 ] } in
  let engine' = Engine.create [ forced ] in
  check "alias control: a de-aliased scope IS vetoed" (Engine.vetoes_self engine' 0);
  match Engine.propagate engine' store' with
  | exception Engine.Not_at_fixpoint msg ->
      check "alias control: under BAGUETTE_DEBUG the claim re-checker refuses it"
        (contains "M2-T6" msg && contains "int_lin_le" msg)
  | Engine.Conflict _ ->
      incr failures;
      Printf.printf "FAIL alias control: unexpected conflict\n"
  | Engine.Fixpoint ->
      check "alias control: without the rule, the pruning to x <= 2 is LOST"
        (Domain.hi (Store.get store' (var 0)) = 3);
      check "alias control: and the I-P2 re-run sees it"
        (raises_not_at_fixpoint engine' store' <> None)

(* A deliberately WRONG claim: [Step_down] moves hi(x) down by one per call towards 1,
   so it needs several calls, and is packed claiming it needs one. GCS #889 is this
   shape. The claim re-checker must name it; the plain engine must visibly stop short. *)
module Step_down = struct
  type t = Var.t

  let name = "step_down"
  let consistency = Propagator.Bounds
  let vars x = [ x ]

  let propagate x store =
    let d = Store.get store x in
    if Domain.hi d <= 1 then Propagator.Fixpoint
    else
      match Store.set_hi store x (Domain.hi d - 1) no_facts_placeholder with
      | Store.Conflict e -> Propagator.Conflict e
      | Store.Changed | Store.Unchanged -> Propagator.Fixpoint
end

let test_wrong_claim_is_caught () =
  let store = mk_store [ ("x", 0, 4) ] in
  let inst =
    Propagator.pack ~idempotent:true ~id:0
      (module Step_down : Propagator.S with type t = Step_down.t)
      (var 0)
  in
  let engine = Engine.create [ inst ] in
  check "wrong claim: an unaliased claim is honoured" (Engine.vetoes_self engine 0);
  match Engine.propagate engine store with
  | exception Engine.Not_at_fixpoint msg ->
      check "wrong claim: under BAGUETTE_DEBUG, propagate refuses at the claim itself"
        (contains "M2-T6" msg && contains "step_down" msg)
  | Engine.Conflict _ ->
      incr failures;
      Printf.printf "FAIL wrong claim: unexpected conflict\n"
  | Engine.Fixpoint ->
      check "wrong claim: the vetoed engine stops after one step (hi = 3)"
        (Domain.hi (Store.get store (var 0)) = 3);
      (match Engine.check_claim inst store with
      | () ->
          incr failures;
          Printf.printf "FAIL wrong claim: Engine.check_claim did not fire\n"
      | exception Engine.Not_at_fixpoint msg ->
          check "wrong claim: Engine.check_claim names the instance"
            (contains "M2-T6" msg && contains "step_down" msg));
      ();
      (* The same propagator WITHOUT the claim is simply re-woken until it settles. *)
      let store' = mk_store [ ("x", 0, 4) ] in
      let honest =
        Propagator.pack ~id:0
          (module Step_down : Propagator.S with type t = Step_down.t)
          (var 0)
      in
      let engine' = Engine.create [ honest ] in
      (match Engine.propagate engine' store' with
      | Engine.Conflict _ ->
          incr failures;
          Printf.printf "FAIL wrong claim control: unexpected conflict\n"
      | Engine.Fixpoint -> ());
      check "wrong claim control: unclaimed, it is re-woken down to hi = 1"
        (Domain.hi (Store.get store' (var 0)) = 1);
      let c = Engine.counters engine' in
      check "wrong claim control: and nothing was vetoed" (c.Engine.c_vetoed = 0)

(* ===================================================================== *)
(* M6-T18: the incremental seed.                                          *)
(* ===================================================================== *)

(* A propagator that prunes nothing and counts its runs: which instances a [propagate]
   call actually runs is then read straight off the counts. *)
module Probe = struct
  type t = { pv : Var.t; mutable count : int }

  let name = "probe"
  let consistency = Propagator.Bounds
  let vars p = [ p.pv ]

  let propagate p _store =
    p.count <- p.count + 1;
    Propagator.Fixpoint
end

let pack_probe id p =
  Propagator.pack ~id (module Probe : Propagator.S with type t = Probe.t) p

let decide store v k =
  Store.new_level store;
  ignore (Store.set_hi store v k no_facts_placeholder)

let test_seed_runs_what_changed () =
  let store = mk_store [ ("x", 0, 9); ("y", 0, 9); ("z", 0, 9) ] in
  let probes = Array.init 3 (fun i -> { Probe.pv = var i; count = 0 }) in
  let engine = Engine.create (Array.to_list (Array.mapi pack_probe probes)) in
  let all = ref (Array.to_list probes) in
  let counts () = List.map (fun p -> p.Probe.count) !all in
  let reset () = List.iter (fun p -> p.Probe.count <- 0) !all in
  let last_seeded = ref 0 in
  let step what expect =
    reset ();
    (match Engine.propagate engine store with
    | Engine.Fixpoint -> ()
    | Engine.Conflict _ -> failwith "seed: unexpected conflict");
    (* Under BAGUETTE_DEBUG the re-checkers run every instance too (uncounted by the
       engine, counted by a probe), so there the engine's own [c_seeded] is compared. *)
    let seeded = (Engine.counters engine).Engine.c_seeded in
    let ran = seeded - !last_seeded in
    last_seeded := seeded;
    let got = counts () in
    if Baguette_core.Debug.enabled then
      check
        (Printf.sprintf "seed: %s seeds %d" what ran)
        (ran = List.fold_left ( + ) 0 expect)
    else
      check
        (Printf.sprintf "seed: %s runs [%s]" what
           (String.concat ";" (List.map string_of_int got)))
        (got = expect)
  in
  step "the first call seeds everything" [ 1; 1; 1 ];
  let c = Engine.counters engine in
  check "seed: three seeded, none skipped"
    (c.Engine.c_seeded = 3 && c.Engine.c_skipped = 0);
  step "a call with nothing changed" [ 0; 0; 0 ];
  check "seed: and skips all three slots" (c.Engine.c_skipped = 3);
  decide store (var 0) 5;
  step "a decision on x runs only x's watcher" [ 1; 0; 0 ];
  decide store (var 1) 5;
  step "a decision on y below it runs only y's watcher" [ 0; 1; 0 ];
  Store.backtrack store;
  step "a backtrack RESTORES, so the parent's fixpoint stands and nothing runs"
    [ 0; 0; 0 ];
  Store.For_tests.backtrack_to store 0;
  decide store (var 2) 4;
  step "after a pop to the root, a decision on z runs only z's watcher" [ 0; 0; 1 ];
  (* A pop and a push back to the SAME length: [trail_length] alone cannot see it. *)
  Store.backtrack store;
  decide store (var 0) 4;
  step "pop-then-push to the same length is seen by the low-water mark" [ 1; 0; 0 ];
  (* [Engine.add]: a new instance has never run, so it runs although nothing moved. *)
  let late = { Probe.pv = var 1; count = 0 } in
  Engine.add engine (pack_probe (Engine.next_id engine) late);
  all := !all @ [ late ];
  step "after Engine.add, only the new instance runs" [ 0; 0; 0; 1 ];
  step "the added instance is now born, so a quiet call runs nothing" [ 0; 0; 0; 0 ];
  (* A backjump to a fixpoint OLDER than the one it was born at: it never ran there. *)
  Store.For_tests.backtrack_to store 0;
  step "a backjump below its birth re-seeds the added instance" [ 0; 0; 0; 1 ];
  step "and once born again it is quiet" [ 0; 0; 0; 0 ];
  (* The control: the full seed, as before M6-T18. *)
  Engine.set_incremental engine false;
  step "with the incremental seed off, every instance runs" [ 1; 1; 1; 1 ]

(* The regression D-0098 records: a call whose own runs PUSH entries must still leave the
   next call an incremental seed. With the low-water mark read only at the start of a
   call, it stood below the fixpoint that call recorded, and every call after a pruning
   one fell back to the full seed -- invisible to every test above, whose root calls
   prune nothing. *)
let test_seed_after_a_pruning_call () =
  let store = mk_store [ ("x", 0, 9); ("y", 0, 9); ("z", 0, 9) ] in
  let lin = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] 5 in
  let probe = { Probe.pv = var 2; count = 0 } in
  let engine = Engine.create [ pack_linear 0 lin; pack_probe 1 probe ] in
  ignore (Engine.propagate engine store);
  check "seed after pruning: the root call pruned" (Store.trail_length store = 2);
  let c = Engine.counters engine in
  let seeded0 = c.Engine.c_seeded in
  decide store (var 2) 4;
  ignore (Engine.propagate engine store);
  check
    (Printf.sprintf "seed after pruning: a decision on z seeds one slot (%d)"
       (c.Engine.c_seeded - seeded0))
    (c.Engine.c_seeded - seeded0 = 1);
  Store.backtrack store;
  decide store (var 2) 3;
  let seeded1 = c.Engine.c_seeded in
  ignore (Engine.propagate engine store);
  check
    (Printf.sprintf "seed after pruning: and again after a backtrack (%d)"
       (c.Engine.c_seeded - seeded1))
    (c.Engine.c_seeded - seeded1 = 1)

(* Prunes [py] to 0 once hi(px) <= 3, but WATCHES only [py]: a propagator that reads a
   variable it does not watch, which D-0034 says must not exist. The incremental seed
   skips it after a decision on x, and the safety net must say so. *)
module Peek = struct
  type t = { px : Var.t; py : Var.t }

  let name = "peek"
  let consistency = Propagator.Bounds
  let vars p = [ p.py ]

  let propagate p store =
    if Domain.hi (Store.get store p.px) <= 3 then
      match Store.set_hi store p.py 0 no_facts_placeholder with
      | Store.Conflict e -> Propagator.Conflict e
      | Store.Changed | Store.Unchanged -> Propagator.Fixpoint
    else Propagator.Fixpoint
end

let test_seed_starved_reader_is_caught () =
  let scene () =
    let store = mk_store [ ("x", 0, 9); ("y", 0, 9) ] in
    let engine =
      Engine.create
        [
          Propagator.pack ~id:0
            (module Peek : Propagator.S with type t = Peek.t)
            { Peek.px = var 0; py = var 1 };
        ]
    in
    ignore (Engine.propagate engine store);
    decide store (var 0) 3;
    (store, engine)
  in
  let store, engine = scene () in
  (match Engine.propagate engine store with
  | exception Engine.Not_at_fixpoint msg ->
      check "starved reader: under BAGUETTE_DEBUG the skip check names it"
        (contains "M6-T18" msg && contains "peek" msg)
  | Engine.Conflict _ -> check "starved reader: unexpected conflict" false
  | Engine.Fixpoint ->
      check "starved reader: without the flag, the pruning is lost (y stays 9)"
        (Domain.hi (Store.get store (var 1)) = 9);
      check "starved reader: and the I-P2 re-run sees it"
        (raises_not_at_fixpoint engine store <> None));
  let store, engine = scene () in
  Engine.set_incremental engine false;
  match Engine.propagate engine store with
  | Engine.Fixpoint ->
      check "starved reader control: the full seed prunes y to 0"
        (Domain.hi (Store.get store (var 1)) = 0)
  | _ -> check "starved reader control: unexpected outcome" false

(* EXACTNESS: the incremental seed is the full seed with its no-op runs removed, so over
   the same decisions and backtracks the two engines push the same trail -- same
   entries, same order, same credited instance -- and report the same outcome. *)
let test_seed_is_exact () =
  let build () =
    let store = mk_store [ ("x", 0, 9); ("y", 0, 9); ("z", 0, 9); ("w", 0, 9) ] in
    let row terms rhs = Linear.make ~row_id:(unrendered_row ()) store terms rhs in
    let rows =
      [
        row [ (1, var 0); (1, var 1) ] 10;
        row [ (1, var 1); (1, var 2) ] 8;
        row [ (1, var 0); (-1, var 2) ] 2;
        row [ (-1, var 1); (-1, var 3) ] (-9);
        row [ (1, var 2); (1, var 3) ] 12;
        row [ (-1, var 0); (-1, var 3) ] (-7);
      ]
    in
    (store, Engine.create (List.mapi pack_linear rows))
  in
  let s_inc, e_inc = build () in
  let s_full, e_full = build () in
  Engine.set_incremental e_full false;
  let dump store =
    List.init (Store.trail_length store) (fun i ->
        let e : Store.entry = Store.trail_entry store i in
        Printf.sprintf "%d:%s:%d" (Var.to_int e.Store.var)
          (Domain.to_string e.Store.now)
          e.Store.prop)
  in
  let same = ref true in
  let both f =
    f s_inc;
    f s_full;
    let o1 = Engine.propagate e_inc s_inc and o2 = Engine.propagate e_full s_full in
    let kind = function Engine.Fixpoint -> "fix" | Engine.Conflict _ -> "conflict" in
    if kind o1 <> kind o2 || dump s_inc <> dump s_full then same := false
  in
  let lo v k s =
    Store.new_level s;
    ignore (Store.set_lo s (var v) k no_facts_placeholder)
  in
  let hi v k s =
    Store.new_level s;
    ignore (Store.set_hi s (var v) k no_facts_placeholder)
  in
  let back n s = Store.For_tests.backtrack_to s (Store.level s - n) in
  both (fun _ -> ());
  both (hi 0 6);
  both (lo 1 3);
  both (hi 2 4);
  both (back 2);
  both (lo 3 6);
  both (hi 1 4);
  both (back 3);
  both (lo 2 3);
  both (hi 3 5);
  both (back 1);
  both (lo 0 4);
  check "seed exactness: incremental and full seeds push identical trails" !same;
  let ci = Engine.counters e_inc and cf = Engine.counters e_full in
  check
    (Printf.sprintf
       "seed exactness: same effectful runs (%d vs %d), fewer runs (%d vs %d)"
       ci.Engine.c_effectful cf.Engine.c_effectful ci.Engine.c_runs cf.Engine.c_runs)
    (ci.Engine.c_effectful = cf.Engine.c_effectful && ci.Engine.c_runs < cf.Engine.c_runs)

(* ---------------------------------------------------------------------------
   M11-complexity-T3 (D-0142 section 1): a declined ask on a PENDING instance is not a
   lost wake

   The BAGUETTE_DEBUG check of I-P7 used to run an instance at the very ask its advisor
   declined. I-P7's premise is that every change since the instance's last run was
   declined; a learned clause that an earlier change of the same walk had already woken
   does not meet it, and its run there is simply the run it is queued for. On integer
   variables that happens at every other unit propagation: the change that makes the
   clause unit is on one watch's variable, and a change of the OTHER watch's variable
   that leaves that watch open comes in the same walk.

   The scene is the smallest one: the learned clause `x >= 3 \/ y <= 1` over 0..4,
   watching both literals, and one level that moves y to 2..4 (the clause goes unit) and
   x to 1..4 (its watch `x >= 3` stays open). The seed asks the clause on both entries:
   yes on y, no on x. Before D-0142 the check, run at the no, saw the unit propagation and
   raised [Not_at_fixpoint] under BAGUETTE_DEBUG; now it waits for the end of the seed and
   skips the clause, which is dirty, and the clause's own run makes the propagation.

   The CONTROL is the check's teeth, kept: the same clause behind an advisor that declines
   EVERYTHING is a real lost wake, it is not pending, and under BAGUETTE_DEBUG the
   deferred check still refuses it (without BAGUETTE_DEBUG the pruning is simply lost,
   which is what makes the check worth having). This test means something only under
   BAGUETTE_DEBUG=1, and that is how the batch lane runs it. *)
let test_declined_while_pending () =
  let module Clause = Baguette_core.Clause in
  let module LC = Clause.Learned_clause in
  let bounds = [ ("x", 0, 4); ("y", 0, 4) ] in
  let decl name =
    List.find_map (fun (n, lo, hi) -> if n = name then Some (lo, hi) else None) bounds
  in
  let scene advise_of =
    let store = mk_store bounds in
    let p = Option.get (Clause.of_lits store ~decl [ Lit.ge "x" 3; Lit.le "y" 1 ]) in
    let lc = LC.make p in
    let inst =
      Propagator.pack ~id:0 ~advise:(advise_of lc)
        (module LC : Propagator.S with type t = LC.t)
        lc
    in
    let engine = Engine.create [ inst ] in
    (match Engine.propagate engine store with
    | Engine.Fixpoint -> ()
    | Engine.Conflict _ -> failwith "pending: unexpected conflict at the root");
    Store.new_level store;
    ignore (Store.set_lo store (var 1) 2 no_facts_placeholder);
    ignore (Store.set_lo store (var 0) 1 no_facts_placeholder);
    let r =
      match Engine.propagate engine store with
      | Engine.Fixpoint -> Ok ()
      | Engine.Conflict _ -> Error "conflict"
      | exception Engine.Not_at_fixpoint m -> Error m
    in
    (r, Domain.lo (Store.get store (var 0)))
  in
  let r, x_lo = scene LC.advise in
  check
    (Printf.sprintf
       "pending: the ask declined on x while the clause is already woken is not a lost \
        wake%s"
       (match r with Ok () -> "" | Error m -> " -- got: " ^ m))
    (r = Ok ());
  check "pending: and the clause's own run makes the unit propagation x >= 3" (x_lo = 3);
  let deaf _ =
    { Propagator.ask = (fun _ _ -> false); watched = None; watch_set = None }
  in
  let r, x_lo = scene deaf in
  if Baguette_core.Debug.enabled then
    check "pending CONTROL: an advisor that declines everything is still refused"
      (match r with
      | Error m -> String.length m > 4 && String.sub m 0 4 = "I-P7"
      | Ok () -> false)
  else
    check "pending CONTROL: without BAGUETTE_DEBUG that lost wake is simply lost"
      (r = Ok () && x_lo = 1)

(* ---------------------------------------------------------------------------
   M11-complexity-T3 (D-0142 section 1): the wake index's positions stay exact when an
   instance with BOTH watches on one variable is moved by another's removal

   [wp1]/[wp2] are where an instance's entries sit in [dyn_ids]; with both watches on one
   variable there is one entry, and [sync_watched] sets both positions to it. The O(1)
   swap-remove of another instance's entry used to update only [wp1] of the instance it
   moved, so [wp2] went stale. The index itself never read that stale [wp2] (with both
   watches on one variable only [wp1] is used), but BAGUETTE_DEBUG's check of the
   positions does, and it raised `the wake index lost propagator #N learned_clause's
   watch entries` on 15 of the lane's instances once D-0142's first fix let the debug
   pass run past the I-P7 alarm. An integer clause such as `x >= 5 \/ x <= 2` watches
   one variable twice; a Boolean clause almost never does, which is why D-0138's debug
   runs on QR48 and QR72 never met it.

   The scene: B = `x >= 7 \/ y >= 3 \/ z >= 1` (watching x and y) is indexed on x before
   A = `x >= 5 \/ x <= 2` (both watches on x). Bringing x below 7 falsifies B's watch, B
   moves it to z, and the removal of B's entry from x's slice moves A's entry. The test
   reads the index directly: every self-watching instance's two positions must hold its
   id. *)
let test_index_positions () =
  let module Clause = Baguette_core.Clause in
  let module LC = Clause.Learned_clause in
  let bounds = [ ("x", 0, 9); ("y", 0, 9); ("z", 0, 1) ] in
  let decl name =
    List.find_map (fun (n, lo, hi) -> if n = name then Some (lo, hi) else None) bounds
  in
  let store = mk_store bounds in
  let pack id ls =
    let lc = LC.make (Option.get (Clause.of_lits store ~decl ls)) in
    Propagator.pack ~id ~advise:(LC.advise lc)
      (module LC : Propagator.S with type t = LC.t)
      lc
  in
  let b = pack 0 [ Lit.ge "x" 7; Lit.ge "y" 3; Lit.ge "z" 1 ] in
  let a = pack 1 [ Lit.ge "x" 5; Lit.le "x" 2 ] in
  let engine = Engine.create [ b; a ] in
  let consistent () =
    List.for_all
      (fun id ->
        let at sl p =
          sl >= 0 && p >= 0
          && p < engine.Engine.dyn_len.(sl)
          && engine.Engine.dyn_ids.(sl).(p) = id
        in
        at engine.Engine.wv1.(id) engine.Engine.wp1.(id)
        && at engine.Engine.wv2.(id) engine.Engine.wp2.(id))
      [ 0; 1 ]
  in
  let r =
    try Ok (Engine.propagate engine store) with e -> Error (Printexc.to_string e)
  in
  check "index: after the first call both instances' positions hold their ids"
    (r = Ok Engine.Fixpoint && consistent ());
  Store.new_level store;
  ignore (Store.set_hi store (var 0) 6 no_facts_placeholder);
  let r =
    try Ok (Engine.propagate engine store) with e -> Error (Printexc.to_string e)
  in
  check
    (Printf.sprintf "index: B's watch move leaves A's two positions exact%s"
       (match r with Ok _ -> "" | Error m -> " -- got: " ^ m))
    (r = Ok Engine.Fixpoint && consistent ());
  check "index: ...and B did move off x (the removal the scene is about happened)"
    (engine.Engine.wv1.(0) <> engine.Engine.wv1.(1)
    && engine.Engine.wv2.(0) <> engine.Engine.wv1.(1))

(* ---------------------------------------------------------------------------
   M11-complexity-T3 (D-0142, E1): the wake index by direction wakes what the variable
   index woke

   Two engines over the same learned clauses, from the same store: one as packed
   ([Clause.Learned_clause.advise], every watch in the slot of the bound move that can
   falsify it), one whose advisor reports every watch as [Propagator.watch_any] -- the
   M6-T22 index, which asked every watcher of a variable on every change of it. A random
   search drives both (decide a bound, propagate, backtrack on a conflict or at random)
   and after every [propagate] the two must agree on the outcome and on the WHOLE trail,
   entry by entry (variable, new box, reason). The trail is the order of the prunings, so
   equal trails are equal wake orders wherever a wake order could show. The directional
   engine must also ask strictly less ([c_wakes]), or the test proves nothing.

   Clauses over four Booleans and two variables on 0..3, both bound directions, each
   passed through [Learn.minimise]
   as every registered learned clause is: one literal per (variable, polarity), which is
   the two-watched-literal precondition [Clause.Learned_clause] states (two rungs of one
   variable in one direction can propagate with both watched, see its [make]). Under
   BAGUETTE_DEBUG the declined and the unasked instances are run by [check_declined] as
   well. *)
let test_direction_index () =
  let module Clause = Baguette_core.Clause in
  let module LC = Clause.Learned_clause in
  let bounds =
    [ ("a", 0, 1); ("b", 0, 1); ("c", 0, 1); ("d", 0, 1); ("x", 0, 3); ("y", 0, 3) ]
  in
  let nv = List.length bounds in
  let decl name =
    List.find_map (fun (n, lo, hi) -> if n = name then Some (lo, hi) else None) bounds
  in
  let rng = Random.State.make [| 0x0142; 1 |] in
  let lit () =
    let nm, lo, hi = List.nth bounds (Random.State.int rng nv) in
    let k = lo + 1 + Random.State.int rng (hi - lo) in
    if Random.State.bool rng then Lit.ge nm k else Lit.le nm (k - 1)
  in
  let any_of (adv : Propagator.advisor) =
    let to_any w = Propagator.watch_any (Propagator.watch_var w) in
    {
      adv with
      Propagator.watched =
        Option.map
          (fun w () ->
            let a, b = w () in
            (to_any a, to_any b))
          adv.Propagator.watched;
    }
  in
  let trail store =
    List.init (Store.trail_length store) (fun i ->
        let e = Store.trail_entry store i in
        ( Var.to_int e.Store.var,
          Domain.lo e.Store.now,
          Domain.hi e.Store.now,
          Reason.to_string e.Store.reason ))
  in
  let scenes = 500 and agree = ref 0 and steps = ref 0 and conflicts = ref 0 in
  let w_dir = ref 0 and w_any = ref 0 in
  for _ = 1 to scenes do
    let clauses =
      List.init
        (8 + Random.State.int rng 9)
        (fun _ ->
          Baguette_core.Learn.minimise
            (List.init (2 + Random.State.int rng 2) (fun _ -> lit ())))
      |> List.filter (fun ls -> List.length ls >= 2)
    in
    let build wrap =
      let store = mk_store bounds in
      let insts =
        List.filter_map (fun ls -> Clause.of_lits store ~decl ls) clauses
        |> List.mapi (fun id p ->
               let lc = LC.make p in
               Propagator.pack ~id
                 ~advise:(wrap (LC.advise lc))
                 (module LC : Propagator.S with type t = LC.t)
                 lc)
      in
      (store, Engine.create insts)
    in
    let s1, e1 = build Fun.id and s2, e2 = build any_of in
    let ok = ref true in
    let step () =
      let r1 =
        try Ok (Engine.propagate e1 s1) with ex -> Error (Printexc.to_string ex)
      in
      let r2 =
        try Ok (Engine.propagate e2 s2) with ex -> Error (Printexc.to_string ex)
      in
      incr steps;
      let kind = function
        | Ok Engine.Fixpoint -> "fix"
        | Ok (Engine.Conflict _) -> "conflict"
        | Error m -> m
      in
      if kind r1 <> kind r2 || trail s1 <> trail s2 then ok := false;
      kind r1
    in
    let rec go depth =
      if depth < 6 && !ok then
        match step () with
        | "fix" ->
            let v = Random.State.int rng nv in
            let d = Store.get s1 (var v) in
            if Domain.lo d < Domain.hi d then (
              let k = Domain.lo d + Random.State.int rng (Domain.hi d - Domain.lo d) in
              let up = Random.State.bool rng in
              List.iter
                (fun s ->
                  Store.new_level s;
                  ignore
                    (if up then Store.set_lo s (var v) (k + 1) no_facts_placeholder
                     else Store.set_hi s (var v) k no_facts_placeholder))
                [ s1; s2 ];
              go (depth + 1);
              if Random.State.int rng 3 = 0 then (
                List.iter Store.backtrack [ s1; s2 ];
                go depth))
            else go (depth + 1)
        | "conflict" -> incr conflicts
        | _ -> ok := false
    in
    go 0;
    if !ok then incr agree;
    w_dir := !w_dir + (Engine.counters e1).Engine.c_wakes;
    w_any := !w_any + (Engine.counters e2).Engine.c_wakes
  done;
  check
    (Printf.sprintf
       "E1: %d random searches (%d propagate calls, %d conflicts), the direction index \
        and the variable index give the same outcomes and the same trails"
       scenes !steps !conflicts)
    (!agree = scenes);
  check
    (Printf.sprintf "E1: ...and the direction index asks less (%d wakes against %d)"
       !w_dir !w_any)
    (!w_dir < !w_any);
  check
    (Printf.sprintf "E1: ...over enough conflicts to matter (%d > 100)" !conflicts)
    (!conflicts > 100)

(* ---------------------------------------------------------------------------
   M11-complexity-T17 (D-0173): a SATISFIED learned clause rests, and a backtrack releases it

   [Clause.Learned_clause.make ~rest_satisfied:true] gives the clause the resting rule: a run
   that finds one of its two watched literals TRUE leaves both watches where they are and
   reports [(w, Propagator.rests)], and the engine then indexes it under the true literal
   alone and files it under the level of the bound holding that literal up
   ([Engine.rest_on]). The scene, over three Booleans and `a >= 1 \/ b >= 1 \/ c >= 1`:

     level 1  a = 1                the clause is satisfied; nothing falsified a watch
     level 2  b = 0                watch b falsified: one run, which finds a true and RESTS
     pop 2, level 2 again, c = 0   resting on a (level 1, not popped): NOT ASKED at all
     pop to 0, level 1, b = 0      a's support popped: RELEASED, run, back on two watches
     level 2  c = 0                the clause is unit and propagates a >= 1

   The CONTROL is the same scene without the rule: the same prunings, and the clause, whose
   run at b = 0 moved that watch to c, asked (and run for nothing) at c = 0. *)
let test_resting_scene () =
  let module Clause = Baguette_core.Clause in
  let module LC = Clause.Learned_clause in
  let bounds = [ ("a", 0, 1); ("b", 0, 1); ("c", 0, 1) ] in
  let decl name =
    List.find_map (fun (n, lo, hi) -> if n = name then Some (lo, hi) else None) bounds
  in
  let scene rest_satisfied =
    let store = mk_store bounds in
    let p =
      Option.get (Clause.of_lits store ~decl [ Lit.ge "a" 1; Lit.ge "b" 1; Lit.ge "c" 1 ])
    in
    let lc = LC.make ~rest_satisfied p in
    let inst =
      Propagator.pack ~id:0 ~advise:(LC.advise lc)
        (module LC : Propagator.S with type t = LC.t)
        lc
    in
    let engine = Engine.create [ inst ] in
    let prop () =
      match Engine.propagate engine store with
      | Engine.Fixpoint -> ()
      | Engine.Conflict _ -> failwith "resting: unexpected conflict"
    in
    let decide v f =
      Store.new_level store;
      ignore (f store (var v) no_facts_placeholder);
      prop ()
    in
    (* The decisions are seeded, so the asks they make are not [c_wakes]; the run is
       what a satisfied clause cost before this row, and is counted. *)
    let asks () = (Engine.counters engine).Engine.c_runs in
    prop ();
    decide 0 (fun s v j -> Store.set_lo s v 1 j);
    decide 1 (fun s v j -> Store.set_hi s v 0 j);
    let rested =
      Engine.Flags.get engine.Engine.resting 0
      && engine.Engine.wv1.(0) = engine.Engine.wv2.(0)
    in
    Store.backtrack store;
    let before = asks () in
    decide 2 (fun s v j -> Store.set_hi s v 0 j);
    let asked_again = asks () > before in
    Store.For_tests.backtrack_to store 0;
    decide 1 (fun s v j -> Store.set_hi s v 0 j);
    let released = not (Engine.Flags.get engine.Engine.resting 0) in
    decide 2 (fun s v j -> Store.set_hi s v 0 j);
    (rested, asked_again, released, Domain.lo (Store.get store (var 0)))
  in
  let rested, asked_again, released, a_lo = scene true in
  check "resting: the satisfied clause rests on its true watch, filed by the engine"
    rested;
  check "resting: ...and is not run when its other literals are falsified"
    (not asked_again);
  check "resting: popping the true literal's support releases it" released;
  check "resting: ...and the released clause, unit, propagates a >= 1" (a_lo = 1);
  let rested, asked_again, _, a_lo = scene false in
  check "resting CONTROL: without the rule the clause never rests" (not rested);
  check "resting CONTROL: ...it is run at c = 0, a satisfied clause woken" asked_again;
  check "resting CONTROL: ...and makes the same propagation" (a_lo = 1)

(* M11-complexity-T17 (D-0173): the resting rule loses no pruning. Two engines over the same
   learned clauses, one with the rule and one without, driven by the same random search (as
   [test_direction_index]: decide a bound, propagate, backtrack on a conflict or at random);
   after every [propagate] they must agree on the outcome and on every DOMAIN. Every learned
   clause propagates every literal it ever could, so the fixpoints are equal. The trails are
   compared too and reported, not required: resting keeps a satisfied clause's two watches
   where they were instead of moving one, so after a backtrack it can be woken at another
   entry, and its pruning can land at another place in the order (D-0173, section 3). *)
let test_resting_same_fixpoints () =
  let module Clause = Baguette_core.Clause in
  let module LC = Clause.Learned_clause in
  let bounds =
    [ ("a", 0, 1); ("b", 0, 1); ("c", 0, 1); ("d", 0, 1); ("x", 0, 3); ("y", 0, 3) ]
  in
  let nv = List.length bounds in
  let decl name =
    List.find_map (fun (n, lo, hi) -> if n = name then Some (lo, hi) else None) bounds
  in
  let rng = Random.State.make [| 0x0173; 1 |] in
  let lit () =
    let nm, lo, hi = List.nth bounds (Random.State.int rng nv) in
    let k = lo + 1 + Random.State.int rng (hi - lo) in
    if Random.State.bool rng then Lit.ge nm k else Lit.le nm (k - 1)
  in
  let domains store =
    List.init nv (fun v -> Domain.to_string (Store.get store (var v)))
  in
  let trail store =
    List.init (Store.trail_length store) (fun i ->
        let e = Store.trail_entry store i in
        (Var.to_int e.Store.var, Domain.lo e.Store.now, Domain.hi e.Store.now))
  in
  let scenes = 500 and agree = ref 0 and steps = ref 0 and conflicts = ref 0 in
  let same_trail = ref 0 and rests = ref 0 and w_on = ref 0 and w_off = ref 0 in
  for _ = 1 to scenes do
    let clauses =
      List.init
        (8 + Random.State.int rng 9)
        (fun _ ->
          Baguette_core.Learn.minimise
            (List.init (2 + Random.State.int rng 3) (fun _ -> lit ())))
      |> List.filter (fun ls -> List.length ls >= 2)
    in
    let build rest_satisfied =
      let store = mk_store bounds in
      let insts =
        List.filter_map (fun ls -> Clause.of_lits store ~decl ls) clauses
        |> List.mapi (fun id p ->
               let lc = LC.make ~rest_satisfied p in
               Propagator.pack ~id ~advise:(LC.advise lc)
                 (module LC : Propagator.S with type t = LC.t)
                 lc)
      in
      (store, Engine.create insts)
    in
    let s1, e1 = build false and s2, e2 = build true in
    let ok = ref true and trails = ref true in
    let step () =
      let r1 =
        try Ok (Engine.propagate e1 s1) with ex -> Error (Printexc.to_string ex)
      in
      let r2 =
        try Ok (Engine.propagate e2 s2) with ex -> Error (Printexc.to_string ex)
      in
      incr steps;
      Bytes.iteri
        (fun id r -> if id < Engine.n_instances e2 && r <> '\000' then incr rests)
        e2.Engine.resting;
      let kind = function
        | Ok Engine.Fixpoint -> "fix"
        | Ok (Engine.Conflict _) -> "conflict"
        | Error m -> m
      in
      if kind r1 <> kind r2 || (kind r1 = "fix" && domains s1 <> domains s2) then
        ok := false;
      if trail s1 <> trail s2 then trails := false;
      kind r1
    in
    let rec go depth =
      if depth < 7 && !ok then
        match step () with
        | "fix" ->
            let v = Random.State.int rng nv in
            let d = Store.get s1 (var v) in
            if Domain.lo d < Domain.hi d then (
              let k = Domain.lo d + Random.State.int rng (Domain.hi d - Domain.lo d) in
              let up = Random.State.bool rng in
              List.iter
                (fun s ->
                  Store.new_level s;
                  ignore
                    (if up then Store.set_lo s (var v) (k + 1) no_facts_placeholder
                     else Store.set_hi s (var v) k no_facts_placeholder))
                [ s1; s2 ];
              go (depth + 1);
              if Random.State.int rng 3 > 0 then (
                List.iter Store.backtrack [ s1; s2 ];
                go depth))
            else go (depth + 1)
        | "conflict" -> incr conflicts
        | _ -> ok := false
    in
    go 0;
    if !ok then incr agree;
    if !trails then incr same_trail;
    w_off := !w_off + (Engine.counters e1).Engine.c_wakes;
    w_on := !w_on + (Engine.counters e2).Engine.c_wakes
  done;
  check
    (Printf.sprintf
       "resting: %d random searches (%d propagate calls, %d conflicts), with and without \
        the rule, give the same outcomes and the same domains at every fixpoint"
       scenes !steps !conflicts)
    (!agree = scenes);
  check
    (Printf.sprintf
       "resting: ...over clauses that really rest (%d resting at the end of a call), and \
        enough conflicts (%d > 100); the trails were also equal in %d of %d searches"
       !rests !conflicts !same_trail scenes)
    (!rests > 100 && !conflicts > 100);
  check
    (Printf.sprintf "resting: ...and the resting engine asks less (%d wakes against %d)"
       !w_on !w_off)
    (!w_on < !w_off)

(* ---------------------------------------------------------------------------
   M11-complexity-T3 (D-0142, E1): one walk that moves BOTH bounds of one variable

   The case D-0138 section 5 named as the reason the direction index was not exact on
   integers. One run moves [lo x] (the older entry) and then [hi x] (the newer one). The
   variable index asked every watcher of [x] at the OLDER entry against the final store,
   so a clause whose watch only the upper move falsified was placed there, before the
   clauses of the newer entry. An index that asked each entry only its own direction would
   place it at the newer entry instead and reorder the queue. The walk therefore asks an
   entry the directions of every NEWER entry of the walk on the same variable too
   ([t.moved]). Clause 0 watches `x >= 6` (upper move), clause 1 watches `x <= 1` (lower
   move); after `lo x := 2`, `hi x := 5` the woken order must be 0 then 1, as the variable
   index gives it. *)
let test_direction_walk_order () =
  let module Clause = Baguette_core.Clause in
  let module LC = Clause.Learned_clause in
  let bounds = [ ("x", 0, 9); ("y", 0, 9); ("z", 0, 9) ] in
  let decl name =
    List.find_map (fun (n, lo, hi) -> if n = name then Some (lo, hi) else None) bounds
  in
  let any_of (adv : Propagator.advisor) =
    let to_any w = Propagator.watch_any (Propagator.watch_var w) in
    {
      adv with
      Propagator.watched =
        Option.map
          (fun w () ->
            let a, b = w () in
            (to_any a, to_any b))
          adv.Propagator.watched;
    }
  in
  let woken wrap =
    let store = mk_store bounds in
    let insts =
      List.mapi
        (fun id ls ->
          let lc = LC.make (Option.get (Clause.of_lits store ~decl ls)) in
          Propagator.pack ~id
            ~advise:(wrap (LC.advise lc))
            (module LC : Propagator.S with type t = LC.t)
            lc)
        [ [ Lit.ge "x" 6; Lit.ge "y" 1 ]; [ Lit.le "x" 1; Lit.ge "z" 1 ] ]
    in
    let engine = Engine.create insts in
    ignore (Engine.propagate engine store);
    Store.new_level store;
    let since = Store.trail_length store in
    ignore (Store.set_lo store (var 0) 2 no_facts_placeholder);
    ignore (Store.set_hi store (var 0) 5 no_facts_placeholder);
    let first_occurrences l =
      List.rev
        (List.fold_left (fun acc id -> if List.mem id acc then acc else id :: acc) [] l)
    in
    first_occurrences (Engine.watchers_of_new_entries engine store ~since)
  in
  let by_direction = woken Fun.id and by_variable = woken any_of in
  check
    (Printf.sprintf
       "E1 walk: lo then hi of x in one walk wakes [%s] by direction, [%s] by variable"
       (String.concat ";" (List.map string_of_int by_direction))
       (String.concat ";" (List.map string_of_int by_variable)))
    (by_direction = by_variable && by_variable = [ 0; 1 ])

(* ---------------------------------------------------------------------------
   M11-complexity-T3 (D-0142, D-0143's request): [Engine.create] tests only the head of a
   variable's watcher list where it ran a [List.mem] over the whole list (ids are distinct,
   so the instance being registered can only be at the head). The old loop is kept here as
   the specification and must build the same list, in the same order, for every variable,
   on random scopes that repeat variables (the aliased case [List.mem] was there for). *)
module Scope = struct
  type t = Var.t list

  let name = "scope"
  let consistency = Propagator.Bounds
  let vars p = p
  let propagate _ _ = Propagator.Fixpoint
end

let test_create_watchers () =
  let rng = Random.State.make [| 0x0142; 9 |] in
  let same = ref true in
  for _ = 1 to 200 do
    let insts =
      List.init
        (1 + Random.State.int rng 30)
        (fun id ->
          let scope =
            List.init (1 + Random.State.int rng 6) (fun _ -> var (Random.State.int rng 6))
          in
          Propagator.pack ~id (module Scope : Propagator.S with type t = Scope.t) scope)
    in
    let old = Hashtbl.create 16 in
    List.iter
      (fun (inst : Propagator.instance) ->
        List.iter
          (fun v ->
            let cur = try Hashtbl.find old v with Not_found -> [] in
            if not (List.mem inst.Propagator.id cur) then
              Hashtbl.replace old v (inst.Propagator.id :: cur))
          inst.Propagator.inst_vars)
      insts;
    let engine = Engine.create insts in
    for x = 0 to 5 do
      if
        Engine.watchers_of engine (var x)
        <> Option.value ~default:[] (Hashtbl.find_opt old (var x))
      then same := false
    done
  done;
  check "D-0143 request: Engine.create builds every watcher list the List.mem loop built"
    !same

(* ---------------------------------------------------------------------------
   M20-pernode-T4 (D-0243): the wake index over flat arrays, and the attribution memo.

   (1) [wake_static] is an int array per variable since D-0243, appended to by [add] and
   filtered in place by [purge]; it was a newest-first list. The specification is what
   the list gave for one entry: the live ids that read the variable, ASCENDING, minus
   those the trigger mask drops (a hole wakes only the [Domain] readers here). Random
   scopes, removals and additions past the first array's capacity, probed after every
   purge with one bound move and one hole on each variable. *)
module Scope_dom = struct
  include Scope

  let name = "scope_dom"
  let consistency = Propagator.Domain
end

let test_d0243_static_lists_after_purge () =
  let rng = Random.State.make [| 0x0243; 1 |] in
  let ok = ref true and probes = ref 0 in
  let nv = 5 in
  for _round = 1 to 30 do
    let store = mk_store (List.init nv (fun i -> (Printf.sprintf "v%d" i, 0, 9))) in
    let live = Hashtbl.create 16 in
    let mk id =
      let scope =
        List.init (1 + Random.State.int rng 3) (fun _ -> var (Random.State.int rng nv))
      in
      let dom = Random.State.bool rng in
      let inst =
        if dom then
          Propagator.pack ~id
            (module Scope_dom : Propagator.S with type t = Scope.t)
            scope
        else Propagator.pack ~id (module Scope : Propagator.S with type t = Scope.t) scope
      in
      Hashtbl.replace live id (scope, dom);
      inst
    in
    let engine = Engine.create (List.init 12 mk) in
    ignore (Engine.propagate engine store);
    for _step = 1 to 4 do
      Hashtbl.iter
        (fun id _ -> if Random.State.int rng 3 = 0 then Engine.remove engine id)
        (Hashtbl.copy live);
      Hashtbl.filter_map_inplace
        (fun id v -> if Engine.removed engine id then None else Some v)
        live;
      for _ = 1 to 1 + Random.State.int rng 8 do
        Engine.add engine (mk (Engine.next_id engine))
      done;
      ignore (Engine.propagate engine store);
      for x = 0 to nv - 1 do
        let expect ~hole =
          List.sort compare
            (Hashtbl.fold
               (fun id (scope, dom) acc ->
                 if List.mem (var x) scope && ((not hole) || dom) then id :: acc else acc)
               live [])
        in
        let probe ~hole =
          Store.new_level store;
          let since = Store.trail_length store in
          ignore
            (if hole then Store.remove store (var x) 5 no_facts_placeholder
             else Store.set_lo store (var x) 1 no_facts_placeholder);
          let got = Engine.watchers_of_new_entries engine store ~since in
          incr probes;
          if got <> expect ~hole then ok := false;
          Store.backtrack store
        in
        probe ~hole:false;
        probe ~hole:true
      done
    done
  done;
  check
    (Printf.sprintf
       "D-0243: the array wake index wakes the live readers in ascending id order, \
        through removals, purges and growth (%d probes)"
       !probes)
    !ok

(* (2) [check_attribution]'s memo of a positive answer ([attr_ok]) must never accept
   what the binary search would refuse: not another instance on a memoised variable, and
   not the memoised instance itself once [purge] has emptied its scope. The memo is read
   back directly, so that the second check cannot pass for want of a memo. *)
let test_d0243_attribution_memo () =
  let store = mk_store [ ("x1", 0, 5); ("x2", 1, 1); ("y", 0, 5) ] in
  let p =
    pack_linear 0
      (Linear.make ~row_id:(unrendered_row ()) store [ (1, var 0); (1, var 1) ] 3)
  in
  let q =
    pack_linear 1 (Linear.make ~row_id:(unrendered_row ()) store [ (1, var 2) ] 5)
  in
  let engine = Engine.create [ p; q ] in
  ignore (Engine.propagate engine store);
  check "D-0243 memo: p pruned x1, and the check of it is memoised"
    (Store.trail_length store = 1 && engine.Engine.attr_ok.(0) = 0);
  let credited id hi =
    Store.new_level store;
    let since = Store.trail_length store in
    ignore
      (Store.with_running store id (fun () ->
           Store.set_hi store (var 0) hi no_facts_placeholder));
    since
  in
  let refused inst since =
    match Engine.check_attribution engine inst store ~since ~conflict:None with
    | () -> false
    | exception Engine.Mis_attributed _ -> true
  in
  let since = credited 1 1 in
  check
    "D-0243 memo: q, which does not watch x1, is refused on x1 while p's check is \
     memoised"
    (refused q since);
  Store.backtrack store;
  let since = credited 0 1 in
  check "D-0243 memo: p is still accepted on x1" (not (refused p since));
  Store.backtrack store;
  Engine.remove engine 0;
  ignore (Engine.propagate engine store);
  check "D-0243 memo: purging p resets the memo of its variables"
    (engine.Engine.attr_ok.(0) = -1);
  let since = credited 0 1 in
  check "D-0243 memo: once p's scope is emptied, p credited with x1 is refused"
    (refused p since);
  Store.backtrack store

(* ===================================================================== *)
(* M19-config-T9 (D-0246): the cost-class queue under                    *)
(* BAGUETTE_PRIORITY=classes. Each scene is run twice, the switch off and *)
(* on, through [Engine.set_priority], so the test does not depend on the  *)
(* environment it is run in.                                             *)
(* ===================================================================== *)

(* A propagator that only records that it ran. Its family name is unknown to
   [Propagator.cost_of_family], so its class comes from the rule's two generic parts: the
   arity, and the consistency fallback. [log] is per scene. *)
let prio_log = ref []

module Rec_dom = struct
  type t = { rid : int; rvars : Var.t list }

  let name = "rec_dom"
  let consistency = Propagator.Domain
  let vars p = p.rvars

  let propagate p _ =
    prio_log := p.rid :: !prio_log;
    Propagator.Fixpoint
end

module Rec_bounds = struct
  type t = Rec_dom.t

  let name = "rec_bounds"
  let consistency = Propagator.Bounds
  let vars = Rec_dom.vars
  let propagate = Rec_dom.propagate
end

(* Lowers [a]'s upper bound to 3 once, then is quiet: the change that wakes the others.
   Packed with the idempotence claim, so its own pruning does not re-wake it. *)
module Kick = struct
  type t = { kid : int; ka : Var.t }

  let name = "kick"
  let consistency = Propagator.Bounds
  let vars k = [ k.ka ]

  let propagate k store =
    prio_log := k.kid :: !prio_log;
    match Store.set_hi store k.ka 3 no_facts_placeholder with
    | Store.Conflict e -> Propagator.Conflict e
    | Store.Changed | Store.Unchanged -> Propagator.Fixpoint
end

let test_d0246_cost_classes () =
  let a = var 0 and b = var 1 and c = var 2 in
  let rank inst ~arity = Propagator.cost_rank (Propagator.cost_class inst ~arity) in
  let rd id vs =
    Propagator.pack ~id
      (module Rec_dom : Propagator.S with type t = Rec_dom.t)
      { Rec_dom.rid = id; rvars = vs }
  in
  let rb id vs =
    Propagator.pack ~id
      (module Rec_bounds : Propagator.S with type t = Rec_dom.t)
      { Rec_dom.rid = id; rvars = vs }
  in
  check "D-0246: an unnamed Domain family over three variables is Global"
    (rank (rd 0 [ a; b; c ]) ~arity:3 = Propagator.cost_rank Propagator.Global);
  check "D-0246: an unnamed Bounds family over three variables is Row"
    (rank (rb 0 [ a; b; c ]) ~arity:3 = Propagator.cost_rank Propagator.Row);
  check "D-0246: any family over two variables is Cheap"
    (rank (rd 0 [ a; b ]) ~arity:2 = Propagator.cost_rank Propagator.Cheap);
  check "D-0246: the table names the families (all_different, learned_pb, int_lin_le)"
    (Propagator.cost_of_family ~name:"all_different_int" Propagator.Domain
     = Propagator.Global
    && Propagator.cost_of_family ~name:"learned_pb" Propagator.Bounds
       = Propagator.Learned_row
    && Propagator.cost_of_family ~name:"int_lin_le" Propagator.Bounds = Propagator.Row
    && Propagator.cost_of_family ~name:"learned_clause" Propagator.Bounds
       = Propagator.Cheap);
  (* The engine's own record, the scope counting DISTINCT variables: [a; a; b] is two. *)
  let store = mk_store [ ("a", 0, 4); ("b", 0, 4); ("c", 0, 4) ] in
  let e = Engine.create [ rd 0 [ a; b; c ]; rb 1 [ a; b; c ]; rd 2 [ a; a; b ] ] in
  check "D-0246: the engine files each instance in its class"
    (Engine.cost_class_of e 0 = 3
    && Engine.cost_class_of e 1 = 1
    && Engine.cost_class_of e 2 = 0);
  ignore store

(* D-0374: the recorders log every run, and under BAGUETTE_DEBUG the engine runs instances
   again to check what it relies on, runs a recorder cannot tell from its own:
   [Engine.check_claim] runs an instance again at once after a pruning its idempotence claim
   kept from re-waking it, [check_skip] runs each clean slot a call passes, in slot order,
   and [check_fixpoint] (I-P2) runs every instance in id order when the call returns at a
   fixpoint. [with_reruns] is the log of the engine's runs [runs] as the recorders see it:
   [runs] itself without BAGUETTE_DEBUG, and under it those runs where the engine makes them
   ([claims]: the instances whose first run prunes under the claim and no later one does;
   [skipped]: the clean slots passed before any run; [n]: the instances). Measured on the
   scene below: [2; 3; 3; 2; 1; 0; 0; 1; 2; 3] under classes, [0; 1; 2; 3; 0; 1; 2; 3] for
   the quiet second call. The engine's own count of runs ([c_runs]) has none of them. *)
let with_reruns ?(claims = []) ?(skipped = 0) ~n runs =
  if not Baguette_core.Debug.enabled then runs
  else
    let rec ins seen = function
      | [] -> []
      | i :: rest when List.mem i claims && not (List.mem i seen) ->
          i :: i :: ins (i :: seen) rest
      | i :: rest -> i :: ins seen rest
    in
    List.init skipped Fun.id @ ins [] runs @ List.init n Fun.id

(* Instance 0 is Global, 1 is Row, 2 and 3 are Cheap; 3 lowers [a] on its first run, which
   wakes 0, 1 and 2. Off: the seed in id order, then the FIFO. Classes: cheapest first. *)
let prio_scene ?(two = false) priority =
  let a = var 0 and b = var 1 and c = var 2 in
  let store = mk_store [ ("a", 0, 4); ("b", 0, 4); ("c", 0, 4) ] in
  let insts =
    [
      Propagator.pack ~id:0
        (module Rec_dom : Propagator.S with type t = Rec_dom.t)
        { Rec_dom.rid = 0; rvars = [ a; b; c ] };
      Propagator.pack ~id:1
        (module Rec_bounds : Propagator.S with type t = Rec_dom.t)
        { Rec_dom.rid = 1; rvars = [ a; b; c ] };
      Propagator.pack ~id:2
        (module Rec_bounds : Propagator.S with type t = Rec_dom.t)
        { Rec_dom.rid = 2; rvars = [ a; b ] };
      Propagator.pack ~id:3 ~idempotent:true
        (module Kick : Propagator.S with type t = Kick.t)
        { Kick.kid = 3; ka = a };
    ]
  in
  let e = Engine.create insts in
  Engine.set_priority e priority;
  if two then Engine.set_two e true;
  prio_log := [];
  let r = Engine.propagate e store in
  (r, List.rev !prio_log, Domain.hi (Store.get store a), e, store)

let test_d0246_classes_order () =
  let r_off, log_off, hi_off, _, _ = prio_scene false in
  let r_on, log_on, hi_on, e, store = prio_scene true in
  check "D-0246: off runs the seed in id order first"
    (match log_off with 0 :: 1 :: 2 :: 3 :: _ -> true | _ -> false);
  check "D-0246: classes runs cheapest first, a woken Cheap before a seeded Row"
    (log_on = with_reruns ~claims:[ 3 ] ~n:4 [ 2; 3; 2; 1; 0 ]);
  check "D-0246: both reach a fixpoint with the same domain"
    (r_off = Engine.Fixpoint && r_on = Engine.Fixpoint && hi_off = 3 && hi_on = 3);
  check "D-0246: classes counts each seeded run once (four slots seeded)"
    ((Engine.counters e).Engine.c_seeded = 4 && (Engine.counters e).Engine.c_runs = 5);
  (* A second call with nothing changed runs nothing: the queues and the seed marks were
     left empty by the first. *)
  prio_log := [];
  let runs = (Engine.counters e).Engine.c_runs in
  ignore (Engine.propagate e store);
  check "D-0246: classes leaves no mark behind (a quiet second call runs nothing)"
    (List.rev !prio_log = with_reruns ~skipped:4 ~n:4 []
    && (Engine.counters e).Engine.c_runs = runs)

(* D-0287, BAGUETTE_PRIORITY=two on the same scene: the seed in id order as under off but
   the Global instance 0 deferred; the FIFO of the others as under off (1, 2, 3, then the
   wakes 1 and 2); the deferred 0 last, once (its wake was deduplicated). *)
let test_d0287_two_order () =
  let r_two, log_two, hi_two, e, store = prio_scene ~two:true true in
  check
    "D-0287: two runs every non-deferred instance in the FIFO's order, the global last"
    (log_two = with_reruns ~claims:[ 3 ] ~n:4 [ 1; 2; 3; 1; 2; 0 ]);
  check "D-0287: two reaches the fixpoint with the same domain"
    (r_two = Engine.Fixpoint && hi_two = 3);
  check "D-0287: two counts each seeded run once (four slots seeded)"
    ((Engine.counters e).Engine.c_seeded = 4 && (Engine.counters e).Engine.c_runs = 6);
  prio_log := [];
  let runs = (Engine.counters e).Engine.c_runs in
  ignore (Engine.propagate e store);
  check "D-0287: two leaves no mark behind (a quiet second call runs nothing)"
    (List.rev !prio_log = with_reruns ~skipped:4 ~n:4 []
    && (Engine.counters e).Engine.c_runs = runs);
  let _, log_off, _, _, _ = prio_scene false in
  check "D-0287: with the deferred instance removed from both logs, two's order is off's"
    (List.filter (fun i -> i <> 0) log_two = List.filter (fun i -> i <> 0) log_off)

(* The same fixpoint on a real propagator scene: two linear rows, off and on. *)
let test_d0246_same_fixpoint_linear () =
  let go priority =
    let store =
      mk_store [ ("x1", 0, 5); ("x2", 3, 5); ("x3", 0, 5); ("y1", 0, 5); ("y2", 1, 5) ]
    in
    let l1 =
      Linear.make ~row_id:(unrendered_row ()) store
        [ (1, var 0); (1, var 1); (1, var 2) ]
        6
    in
    let l2 = Linear.make ~row_id:(unrendered_row ()) store [ (1, var 3); (1, var 4) ] 3 in
    let l3 =
      Linear.make ~row_id:(unrendered_row ()) store [ (1, var 4); (-1, var 0) ] 0
    in
    let e = Engine.create [ pack_linear 0 l1; pack_linear 1 l2; pack_linear 2 l3 ] in
    Engine.set_priority e priority;
    let r = Engine.propagate e store in
    ( r,
      List.init 5 (fun i ->
          let d = Store.get store (var i) in
          (Domain.lo d, Domain.hi d)) )
  in
  let r0, d0 = go false and r1, d1 = go true in
  check "D-0246: off and classes reach the same domains on three linear rows"
    (r0 = Engine.Fixpoint && r1 = Engine.Fixpoint && d0 = d1)

(* ---------------------------------------------------------------------------
   D-0342: THE KEYED WATCH SET. The same learned PB rows, packed as the group watch twice:
   with its watch set alone (the engine asks the advisor, [dyn_ids]) and with its keys too
   ([Propagator.inst_watch_keys], the engine answers from the row's own arrays, [kd_ids]).
   Random searches over ladders of both polarities, levels of one or two pushes, backtracks,
   and now and then a row removed from both engines between two calls ([Engine.remove], the
   database's eviction): both engines must give the same outcomes and the same trails, and
   the same work counters (wakes, declined asks, runs), the keyed engine having answered
   every ask the advisor would have. *)
let test_d0342_keyed_same_as_watch () =
  let module Pb = Baguette_core.Pb in
  let bounds = [ ("x", 0, 7); ("y", 0, 7); ("z", 0, 3); ("u", 0, 1) ] in
  let nv = List.length bounds in
  let decl name =
    List.find_map (fun (n, lo, hi) -> if n = name then Some (lo, hi) else None) bounds
  in
  let keys_before = !Pb.keys_on in
  Pb.keys_on := true;
  let rng = Random.State.make [| 0x0342 |] in
  let lit () =
    let nm, lo, hi = List.nth bounds (Random.State.int rng nv) in
    let k = lo + 1 + Random.State.int rng (hi - lo) in
    if Random.State.bool rng then Lit.ge nm k else Lit.le nm (k - 1)
  in
  let trail store =
    List.init (Store.trail_length store) (fun i ->
        let e = Store.trail_entry store i in
        (Var.to_int e.Store.var, Domain.lo e.Store.now, Domain.hi e.Store.now))
  in
  let scenes = 400 and agree = ref 0 and steps = ref 0 and conflicts = ref 0 in
  let removed = ref 0 and declined = ref 0 and same_ctr = ref true in
  for _ = 1 to scenes do
    let rows =
      List.init
        (4 + Random.State.int rng 8)
        (fun _ ->
          let raw =
            List.init
              (2 + Random.State.int rng 10)
              (fun _ -> (1 + Random.State.int rng 4, lit ()))
          in
          let total = List.fold_left (fun a (c, _) -> a + c) 0 raw in
          (1 + Random.State.int rng (Int.max 1 (total / 2)), raw))
    in
    let build keyed =
      let store = mk_store bounds in
      let insts =
        List.filter_map (fun (degree, raw) -> Pb.of_terms store ~decl ~degree raw) rows
        |> List.mapi (fun id p ->
               let s = Pb.watch_of p in
               let watch_keys = if keyed then Some (Pb.watch_keys s) else None in
               Propagator.pack ~id ~advise:(Pb.watch_advisor s) ?watch_keys
                 (module Pb.Learned_pb_watch : Propagator.S with type t = Pb.wstate)
                 s)
      in
      (store, Engine.create insts, List.length insts)
    in
    let s1, e1, n = build false and s2, e2, _ = build true in
    let live = Array.make n true in
    let ok = ref true in
    let step () =
      let r1 =
        try Ok (Engine.propagate e1 s1) with ex -> Error (Printexc.to_string ex)
      in
      let r2 =
        try Ok (Engine.propagate e2 s2) with ex -> Error (Printexc.to_string ex)
      in
      incr steps;
      let kind = function
        | Ok Engine.Fixpoint -> "fix"
        | Ok (Engine.Conflict _) -> "conflict"
        | Error m -> m
      in
      if kind r1 <> kind r2 || trail s1 <> trail s2 then ok := false;
      kind r1
    in
    let rec go depth =
      if depth < 8 && !ok then
        match step () with
        | "fix" ->
            (if n > 0 && Random.State.int rng 10 = 0 then
               let id = Random.State.int rng n in
               if live.(id) then (
                 live.(id) <- false;
                 incr removed;
                 Engine.remove e1 id;
                 Engine.remove e2 id));
            let v = Random.State.int rng nv in
            let d = Store.get s1 (var v) in
            if Domain.lo d < Domain.hi d then (
              let k = Domain.lo d + Random.State.int rng (Domain.hi d - Domain.lo d) in
              let up = Random.State.bool rng in
              List.iter
                (fun s ->
                  Store.new_level s;
                  ignore
                    (if up then Store.set_lo s (var v) (k + 1) no_facts_placeholder
                     else Store.set_hi s (var v) k no_facts_placeholder))
                [ s1; s2 ];
              go (depth + 1);
              if Random.State.int rng 3 = 0 then (
                List.iter Store.backtrack [ s1; s2 ];
                go depth))
            else go (depth + 1)
        | "conflict" -> incr conflicts
        | _ -> ok := false
    in
    go 0;
    if !ok then incr agree;
    let c1 = Engine.counters e1 and c2 = Engine.counters e2 in
    declined := !declined + c2.Engine.c_advised;
    if
      c1.Engine.c_wakes <> c2.Engine.c_wakes
      || c1.Engine.c_advised <> c2.Engine.c_advised
      || c1.Engine.c_runs <> c2.Engine.c_runs
    then same_ctr := false
  done;
  Pb.keys_on := keys_before;
  check
    (Printf.sprintf
       "D-0342: %d random searches (%d propagate calls, %d conflicts, %d rows removed), \
        the keyed watch set and the watch set give the same outcomes and trails"
       scenes !steps !conflicts !removed)
    (!agree = scenes);
  check "D-0342: ...and the same wakes, declined asks and runs" !same_ctr;
  check
    (Printf.sprintf "D-0342: ...over enough conflicts, declines and removals (%d, %d, %d)"
       !conflicts !declined !removed)
    (!conflicts > 100 && !declined > 100 && !removed > 20)

(* D-0375: [Engine.sort_desc_uniq] (insertion up to 16 cells, the heap sort above) gives,
   as a prefix, the list [List.sort_uniq] in descending order gives, on random slices of every length up to 400 over narrow and wide ranges (many
   duplicates, few), already sorted ones, reversed ones and constant ones; the cells past
   the slice are untouched. *)
let test_d0375_sort_desc_uniq () =
  let rng = Random.State.make [| 0x0375; 1 |] in
  let ok = ref true in
  let one (l : int list) =
    let len = List.length l in
    let a = Array.of_list (l @ [ -7; -7 ]) in
    let m = Engine.sort_desc_uniq a len in
    let want = List.sort_uniq (fun x y -> Int.compare y x) l in
    if Array.to_list (Array.sub a 0 m) <> want || a.(len) <> -7 || a.(len + 1) <> -7 then
      ok := false
  in
  for len = 0 to 400 do
    List.iter
      (fun range ->
        let l = List.init len (fun _ -> Random.State.int rng range) in
        one l;
        one (List.sort compare l);
        one (List.sort (fun x y -> compare y x) l))
      [ 1; 3; 50; 1_000_000 ];
    one (List.init len (fun i -> i));
    one (List.init len (fun i -> len - i))
  done;
  check "D-0375: sort_desc_uniq is List.sort_uniq descending, at every length to 400" !ok

(* D-0375: [Engine.Ring] pops in push order, across wraps and growths, as [Queue] does. *)
let test_d0375_ring () =
  let rng = Random.State.make [| 0x0375; 2 |] in
  let r = Engine.Ring.create () and q = Queue.create () in
  let ok = ref true in
  for _ = 1 to 20_000 do
    if Random.State.int rng 3 > 0 || Queue.is_empty q then (
      let x = Random.State.int rng 1000 in
      Engine.Ring.push x r;
      Queue.push x q)
    else if Engine.Ring.pop r <> Queue.pop q then ok := false;
    if Engine.Ring.is_empty r <> Queue.is_empty q then ok := false
  done;
  let rest = ref [] in
  Engine.Ring.iter (fun x -> rest := x :: !rest) r;
  if List.rev !rest <> List.of_seq (Queue.to_seq q) then ok := false;
  Engine.Ring.clear r;
  (match Engine.Ring.pop r with _ -> ok := false | exception Queue.Empty -> ());
  check "D-0375: Ring pops in push order, wraps and grows, and refuses an empty pop" !ok

let () =
  test_fixpoint_tightens_and_settles ();
  test_conflict_carries_explanation ();
  test_attribution_names_the_right_instance ();
  test_conflict_names_its_propagator ();
  test_stolen_credit_is_refused ();
  test_undeclared_variable_is_refused ();
  test_independent_constraints_reach_fixpoint ();
  test_wake_order_is_unchanged ();
  test_trigger_derivation ();
  test_hole_wake_delivered ();
  test_hole_wake_starved_is_caught ();
  test_bounds_propagator_masked_safely ();
  test_check_fixpoint_is_quiet_on_real_fixpoints ();
  test_counters_effectful_and_not ();
  test_counters_contradicting ();
  test_aliased_scope_refuses_the_claim ();
  test_wrong_claim_is_caught ();
  test_seed_runs_what_changed ();
  test_seed_after_a_pruning_call ();
  test_seed_starved_reader_is_caught ();
  test_seed_is_exact ();
  test_search_finds_and_verifies_a_solution ();
  test_search_exhausts_and_reports_unsat ();
  test_audit_empty_at_conclusion ();
  run_veripb ~name:"search: a real SAT search with a backtrack, checked end to end"
    ~build:build_search_sat_proof;
  run_veripb ~name:"search: a real UNSAT search with a backtrack, checked end to end"
    ~build:build_search_unsat_proof;
  test_hole_split_precondition ();
  test_hole_split_bridge ();
  run_veripb ~name:"M1-T36: the node-counted UNSAT search, checked end to end"
    ~build:build_node_count_proof;
  test_node_counts ();
  test_node_counts_sat ();
  test_marker_proxy_is_not_the_node_count ();
  test_hole_split_sweep ();
  test_hole_split_with_settled_ancestor ();
  test_declined_while_pending ();
  test_index_positions ();
  test_direction_index ();
  test_resting_scene ();
  test_resting_same_fixpoints ();
  test_direction_walk_order ();
  test_create_watchers ();
  test_d0243_static_lists_after_purge ();
  test_d0243_attribution_memo ();
  test_d0246_cost_classes ();
  test_d0246_classes_order ();
  test_d0246_same_fixpoint_linear ();
  test_d0287_two_order ();
  test_d0342_keyed_same_as_watch ();
  test_d0375_sort_desc_uniq ();
  test_d0375_ring ();
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "\nengine/search unit tests passed"
