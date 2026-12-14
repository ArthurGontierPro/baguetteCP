(* Unit tests for Justify: Explanation.t rendered into VeriPB proof rules.

   Follows test_proof.ml's shape: cheap unit checks against captured proof text, plus
   real invocations of veripb for the cases that matter for I-X1 ("every emitted rule
   is accepted by VeriPB"). A test that only inspects the text we wrote and never runs
   the checker is half a test (CLAUDE.md) -- tests 1 and 2 below run veripb for real. *)

module Lit = Baguette_proof.Lit
module Opb = Baguette_proof.Opb
module Writer = Baguette_proof.Writer
module Pol = Baguette_proof.Writer.Pol
module Encoding = Baguette_proof.Encoding
module Explanation = Baguette_core.Explanation
module Counters = Baguette_core.Counters
module Reason = Baguette_core.Reason
module Justify = Baguette_core.Justify
module Var = Baguette_core.Var
module Domain = Baguette_core.Domain
module Store = Baguette_core.Store
module Propagator = Baguette_core.Propagator
module Linear = Baguette_core.Linear
module Lin_eq = Baguette_core.Lin_eq
module Learned = Baguette_core.Learned
module Reduce = Baguette_core.Reduce

(* M1-T53: the inner heap guard. test_prop.exe is the binary that reached 14.9 GB RSS on
   2026-09-16 and had to be killed by hand, so a guard that covered only test_output and
   test_compile would have missed the one incident it exists to prevent. `ulimit -v` stays
   the outer backstop -- see mem_guard.ml's header for what this cannot see. *)
let () = Mem_guard.install ()
let failures = ref 0

let check name cond =
  if cond then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n" name)

let check_eq name ~expected ~got =
  if String.equal expected got then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n       expected: %s\n            got: %s\n" name expected got)

let expect_ok name = function
  | Ok () -> check name true
  | Error e ->
      incr failures;
      Printf.printf "FAIL %s (raised %s)\n" name (Printexc.to_string e)

(* ------------------------------------------------------------------ *)
(* Harness: capture what a writer session wrote, like test_proof.ml's [emitted]. *)
(* ------------------------------------------------------------------ *)

(* M11-complexity-T13 (D-0168): how many times writing a thunk runs its closure -- once,
   and once more when the release checks it under BAGUETTE_DEBUG. Since
   M11-complexity-T15 nothing else forces it again: no table holds the tree's nodes, so
   nothing has to tell built nodes from captured ones. *)
let release_runs = function
  | Explanation.Deferred _ -> if Baguette_core.Debug.enabled then 2 else 1
  | _ -> 1

(* M11-complexity-T15 (D-0172): run [f] with hash-consing on or off, and restore. The
   tests of the identity memo (D-0145, D-0166, D-0168) build structurally equal copies on
   purpose and assert that each is its own line, which is the OFF mode
   (BAGUETTE_HASHCONS=0); hash-consing has its own tests ([test_hashcons_m11t15]). *)
let with_hashcons on f =
  let saved = !Explanation.hashcons in
  Explanation.set_hashcons on;
  Fun.protect ~finally:(fun () -> Explanation.set_hashcons saved) f

let emitted ?(comments = false) ?(audit = true) f =
  let path = Filename.temp_file "baguette_justify" ".pbp" in
  let oc = open_out path in
  let w = Writer.create ~comments ~audit oc in
  let r = try Ok (f w) with e -> Error e in
  (try close_out oc with _ -> ());
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  Sys.remove path;
  (s, r)

let text f = fst (emitted f)

(* One int variable [x], one model constraint [x >= 2], a ctx pointed at it. Used by
   every test that only needs a single model constraint to justify against. *)
let build_ctx w =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:3;
  let c = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 2) ] 1) in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  (e, ctx, c)

(* Two int variables [x], [y], two model constraints [x >= 2] and [y >= 1]. Used by
   the Cut tests. Until M1-T31 this returned two [Justify.for_constraint] views of one
   ctx, each with its own ambient [model_id]; there is only one ctx now, because a row
   is named by the explanation ([Model_row]) and never by the renderer. *)
let build_two_ctx w =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:3;
  Encoding.declare_int e "y" ~lo:0 ~hi:3;
  let cx = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 2) ] 1) in
  let cy = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "y" 1) ] 1) in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  (e, ctx, cx, cy)

(* ------------------------------------------------------------------ *)
(* 5. Model_row: returns the model constraint id, emits nothing --     *)
(*    and a Decision, which has no id at all, is refused.              *)
(* ------------------------------------------------------------------ *)

let test_model_row () =
  let _, r =
    emitted (fun w ->
        let _, ctx, c = build_ctx w in
        let last0 = Writer.last_id w in
        let live0 = Writer.For_tests.live_count w in
        let id = Justify.emit ctx (Explanation.model_row c) in
        check "model_row: returns the model constraint's own id" (id = c);
        check "model_row: mints no new id" (Writer.last_id w = last0);
        check "model_row: adds no live entry" (Writer.For_tests.live_count w = live0))
  in
  expect_ok "model_row: no exception" r

(* M1-T31/M1-T50. [Explanation.Trivial] used to stand here and resolve to
   [ctx.model_id ()] -- the ambient row, which is how a *decision* on the trail came
   out of [linear.ml] as `pol <own row> <own row> +`. The field is gone, so there is
   no ambient row to fall back on, and the one reason with no constraint id says so
   rather than guessing. *)
let test_decision_has_no_id () =
  let _, r =
    emitted (fun w ->
        let _, ctx, _ = build_ctx w in
        let raised =
          match Justify.emit ctx (Explanation.decision (Lit.ge "x" 2)) with
          | _ -> false
          | exception Invalid_argument _ -> true
        in
        check "decision: emit refuses it -- a decision has no constraint id" raised)
  in
  expect_ok "decision: no unexpected exception" r

(* Round 2: the defect that slipped through round 1 was that [emit_linear] discarded
   [terms] and [rhs] entirely and emitted [pol <model_id>] -- veripb happily accepts a
   restatement of the model row, so this test's absence, not any propagator's, was what
   let it through. Assert the actual emitted line, not just that veripb liked *something*. *)
let test_linear_states_its_own_terms () =
  let s =
    text (fun w ->
        let _, ctx, _ = build_ctx w in
        ignore (Justify.emit ctx (Explanation.For_tests.linear [ (1, Lit.ge "x" 2) ] 1)))
  in
  let lines = List.map Writer.For_tests.strip_label (String.split_on_char '\n' s) in
  check "linear: emits a rup of exactly its own terms and rhs, not a pol"
    (List.exists (String.equal "rup +1 x_ge_2 >= 1 ;") lines)

(* ------------------------------------------------------------------ *)
(* 4. Memoisation: emitting the same value twice is free the second time. *)
(* ------------------------------------------------------------------ *)

let test_memoisation () =
  let _, r =
    emitted (fun w ->
        let _, ctx, _ = build_ctx w in
        let expl = Explanation.For_tests.linear [ (1, Lit.ge "x" 2) ] 1 in
        let id1 = Justify.emit ctx expl in
        let last1 = Writer.last_id w in
        let live1 = Writer.For_tests.live_count w in
        let id2 = Justify.emit ctx expl in
        check "memo: the same id comes back" (id1 = id2);
        check "memo: no new id minted on repeat" (Writer.last_id w = last1);
        check "memo: no new live entry on repeat" (Writer.For_tests.live_count w = live1);
        Writer.delete w id1)
  in
  expect_ok "memoisation: no exception" r

(* ------------------------------------------------------------------ *)
(* 3. Deferred: same emitted output as the un-deferred version, thunk runs once. *)
(* ------------------------------------------------------------------ *)

let test_deferred_linear () =
  let direct_text =
    text (fun w ->
        let _, ctx, _ = build_ctx w in
        ignore (Justify.emit ctx (Explanation.For_tests.linear [ (1, Lit.ge "x" 2) ] 1)))
  in
  let calls = ref 0 and expected = ref 0 in
  let deferred_text =
    text (fun w ->
        let _, ctx, _ = build_ctx w in
        let expl =
          Explanation.deferred (fun () ->
              incr calls;
              Explanation.For_tests.linear [ (1, Lit.ge "x" 2) ] 1)
        in
        let id1 = Justify.emit ctx expl in
        let id2 = Justify.emit ctx expl in
        check "deferred linear: same id on repeat" (id1 = id2);
        expected := release_runs expl)
  in
  check_eq "deferred linear: identical proof text to the direct explanation"
    ~expected:direct_text ~got:deferred_text;
  (* M11-complexity-T13 (D-0168): once to be written (and once more if the release checks
     it); the repeat runs it not at all. *)
  check "deferred linear: the thunk ran to be written (and checked), not on the repeat"
    (!calls = !expected)

let test_deferred_cut () =
  let direct_text =
    text (fun w ->
        let _, ctx, _, _ = build_two_ctx w in
        let ex = Explanation.For_tests.linear [ (1, Lit.ge "x" 2) ] 1 in
        let ey = Explanation.For_tests.linear [ (1, Lit.ge "y" 1) ] 1 in
        ignore (Justify.emit ctx ex);
        ignore (Justify.emit ctx ey);
        ignore (Justify.emit ctx (Explanation.For_tests.cut ex ey 1 1)))
  in
  let calls = ref 0 and expected = ref 0 in
  let deferred_text =
    text (fun w ->
        let _, ctx, _, _ = build_two_ctx w in
        let ex = Explanation.For_tests.linear [ (1, Lit.ge "x" 2) ] 1 in
        let ey = Explanation.For_tests.linear [ (1, Lit.ge "y" 1) ] 1 in
        ignore (Justify.emit ctx ex);
        ignore (Justify.emit ctx ey);
        let d =
          Explanation.deferred (fun () ->
              incr calls;
              Explanation.For_tests.cut ex ey 1 1)
        in
        let id1 = Justify.emit ctx d in
        let id2 = Justify.emit ctx d in
        check "deferred cut: same id on repeat" (id1 = id2);
        expected := release_runs d)
  in
  check_eq "deferred cut: identical proof text to the direct cut" ~expected:direct_text
    ~got:deferred_text;
  (* M11-complexity-T15: the operands were built outside the thunk (captured), which
     until T15 cost a second forcing at the release; no table holds them now, so the
     thunk runs once (twice under BAGUETTE_DEBUG, which checks I-X6), not on the repeat *)
  check
    "deferred cut: the thunk ran once when written (and once more under BAGUETTE_DEBUG), \
     not on the repeat"
    (!calls = !expected)

(* ------------------------------------------------------------------ *)
(* 6. Wipe: drops the right memo entries, and nothing below the wiped level. *)
(* ------------------------------------------------------------------ *)

let test_wipe () =
  let _, r =
    emitted (fun w ->
        let e = Encoding.create () in
        Encoding.declare_int e "x" ~lo:0 ~hi:3;
        ignore (Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 1) ] 1));
        ignore (Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 2) ] 1));
        Encoding.start_proof e w;
        let ctx0 = Justify.create ~writer:w ~encoding:e in
        let expl0 = Explanation.For_tests.linear [ (1, Lit.ge "x" 1) ] 1 in
        let id0 = Justify.emit ctx0 expl0 in
        (* id0 is tagged at level 0. Everything from here on is tagged at level 2. *)
        Writer.set_level w 2;
        (* One ctx, not a [for_constraint] view of it: M1-T31 removed the ambient row
           a view could differ in, and the memo -- which is what this test is about --
           was always shared anyway. *)
        let ctx2 = ctx0 in
        let expl2 = Explanation.For_tests.linear [ (1, Lit.ge "x" 2) ] 1 in
        let id2a = Justify.emit ctx2 expl2 in
        check "wipe: the level-2 id is live before the wipe" (Writer.is_live w id2a);
        Justify.wipe_level ctx2 2;
        check "wipe: the level-2 id is gone after the wipe" (not (Writer.is_live w id2a));
        (* expl0's memo entry is at level 0, strictly below the wiped level: it must
           survive, and asking for it again must mint nothing new. *)
        let last_before = Writer.last_id w in
        let id0_again = Justify.emit ctx0 expl0 in
        check "wipe: a level-0 memo entry survives a wipe of level 2"
          (id0_again = id0 && Writer.is_live w id0);
        check "wipe: re-asking for the surviving entry mints nothing new"
          (Writer.last_id w = last_before);
        (* expl2's memo entry was dropped: asking again must re-derive, minting a
           fresh id rather than resurrecting the wiped one. *)
        let id2b = Justify.emit ctx2 expl2 in
        check "wipe: a wiped memo entry is re-derived, not resurrected" (id2b <> id2a);
        check "wipe: the fresh id is live" (Writer.is_live w id2b);
        Writer.delete_many w [ id0; id2b ])
  in
  expect_ok "wipe: no exception" r

(* ------------------------------------------------------------------ *)
(* 1 and 2: the ones that matter -- veripb actually accepts the proof (I-X1). *)
(* ------------------------------------------------------------------ *)

(* Which checker to run: lib/proof/checker.ml, shared with scripts/checker.sh.
   Every test module open-coded this search, and every copy looked at
   ~/.local/bin/veripb first -- so a project-wide choice of checker lived in nine
   places and could silently mean a build nobody intended (M1-T18). [None] is a FAILURE
   at every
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
      let dir = Filename.temp_file "baguette_justify_veripb" "" in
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

(* Model: x in [0,3], model constraint [x >= 2]. A [Linear] explanation restating that
   exact constraint, emitted through Justify, then deleted (it is an owned id); the
   proof concludes SAT with x = 2. *)
let build_linear_proof dir =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:3;
  let c_x2 = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 2) ] 1) in
  let opb = Filename.concat dir "linear.opb" in
  let pbp = Filename.concat dir "linear.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x >= 2" ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  ignore c_x2;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let expl = Explanation.For_tests.linear [ (1, Lit.ge "x" 2) ] 1 in
  let derived = Justify.emit ctx expl in
  Writer.delete w derived;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x", 2) ]));
  close_out oc;
  (opb, pbp)

(* Model: x, y in [0,3], model constraints [x >= 2] and [y >= 1]. A [Cut] of the two
   matching [Linear] explanations, coefficients 1 and 1. Each child used to be
   pre-emitted through its own [for_constraint] view, so that the Cut's shared ctx
   never had to resolve either leaf through an ambient row. M1-T31 removed the ambient
   row and with it the need for the views: one ctx renders both children, and a [Cut]
   that did have to resolve a leaf would resolve it from the leaf's own value. *)
let build_cut_proof dir =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:3;
  Encoding.declare_int e "y" ~lo:0 ~hi:3;
  let c_x2 = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 2) ] 1) in
  let c_y1 = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "y" 1) ] 1) in
  let opb = Filename.concat dir "cut.opb" in
  let pbp = Filename.concat dir "cut.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x >= 2; y >= 1" ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  ignore (c_x2, c_y1);
  let ctx = Justify.create ~writer:w ~encoding:e in
  let ex = Explanation.For_tests.linear [ (1, Lit.ge "x" 2) ] 1 in
  let ey = Explanation.For_tests.linear [ (1, Lit.ge "y" 1) ] 1 in
  let id_x = Justify.emit ctx ex in
  let id_y = Justify.emit ctx ey in
  let id_cut = Justify.emit ctx (Explanation.For_tests.cut ex ey 1 1) in
  Writer.delete_many w [ id_x; id_y; id_cut ];
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x", 2); ("y", 1) ]));
  close_out oc;
  (opb, pbp)

(* ------------------------------------------------------------------ *)
(* Round 2: agent-core's actual int_lin_le shape, end to end.          *)
(*                                                                     *)
(* D-0009 (docs/DECISIONS.md) already flags that full validation of an *)
(* int_lin_le justification is blocked on M1-T10 (search logging       *)
(* decisions as constraints) -- a level-0 test has no bound facts in   *)
(* the database. What follows is the closest honest approximation of  *)
(* that without it: stand in for "search logged a decision" with a     *)
(* genuine second model constraint that establishes the bound fact     *)
(* int_lin_le's explanation is going to cite, then run the real        *)
(* [Linear.propagate] to get a real [Explanation.t] rather than one I  *)
(* hand-wrote (see lib/core/prop/linear.ml's header for the shape).    *)
(* ------------------------------------------------------------------ *)

(* The order-encoding telescoping of an integer term [a * x] over a variable declared
   [0, width]: sum_{v=1}^{width} a * [x >= v]. Standing in for the general "expand a
   linear term into order-encoding literals" machinery that docs/DECISIONS.md D-0009
   notes does not exist yet (M1-T7c) -- written out by hand here because this test
   controls its own tiny model and does not need the general case. *)
let telescope a name width = List.init width (fun i -> (a, Lit.ge name (i + 1)))

(* Build the model and store for [x1 + x2 <= rhs], x1 in [0,5], x2 in [0,5] modelled,
   but with the store's *runtime* domain for x2 starting at [x2_lo, 5] -- standing in
   for "x2 >= x2_lo was already established", backed by a genuine extra model
   constraint so the fact int_lin_le's explanation cites is real, not orphaned. Runs
   the real propagator and returns everything a caller needs to Justify.emit the
   explanation for x1's pruning and check it end to end. *)
let setup_int_lin_le ~x2_lo ~rhs dir tag =
  let e = Encoding.create () in
  Encoding.declare_int e "x1" ~lo:0 ~hi:5;
  Encoding.declare_int e "x2" ~lo:0 ~hi:5;
  let c_bound = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x2" x2_lo) ] 1) in
  let model_row =
    Encoding.add_constraint e (Opb.le (telescope 1 "x1" 5 @ telescope 1 "x2" 5) rhs)
  in
  let opb = Filename.concat dir (tag ^ ".opb") in
  let pbp = Filename.concat dir (tag ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ Printf.sprintf "x1 + x2 <= %d; x2 >= %d" rhs x2_lo ] e oc;
  close_out oc;
  (* D-0010: the store's declared domains must agree with the encoding's, because the
     model row's constant comes from one and the explanation's chain offset from the
     other. So x2 is *declared* [0, 5] here, matching [declare_int] above, and the fact
     "x2 >= x2_lo" is applied below as a pruning -- after [make] has frozen the declared
     bounds -- rather than smuggled in as a narrower initial domain. *)
  let store =
    Store.create ~names:[| "x1"; "x2" |] ~domains:[| Domain.make 0 5; Domain.make 0 5 |]
  in
  let lin =
    Linear.make store [ (1, Var.of_int 0); (1, Var.of_int 1) ] rhs ~row_id:model_row
  in
  (match
     Store.set_lo store (Var.of_int 1) x2_lo
       (Reason.because ~concludes:None Reason.none (Explanation.model_row c_bound))
   with
  | Store.Conflict _ -> failwith "setup_int_lin_le: x2 >= x2_lo conflicts"
  | Store.Unchanged | Store.Changed -> ());
  (match Linear.propagate lin store with
  | Propagator.Conflict _ ->
      failwith "setup_int_lin_le: expected a Fixpoint, got Conflict"
  | Propagator.Fixpoint -> ());
  let entry =
    match
      List.find_opt
        (fun (en : Store.entry) -> Var.equal en.var (Var.of_int 0))
        (Store.For_tests.trail_entries store)
    with
    | Some en -> en
    | None -> failwith "setup_int_lin_le: x1's bound was never pushed"
  in
  let expl = Explanation.force (Store.explanation store entry) in
  (e, c_bound, model_row, opb, pbp, expl)

(* x2_lo = 1: the excluded bound fact is [x2 >= 1], one step above x2's declared lo of
   0 -- the case D-0010 shows is the one a green suite can miss (it happens to be the
   value where a wrong, one-literal shape would also have verified). Under D-0013 this
   is a [Combine]: [Model_row model_row]'s base, weakening x1 away entirely (x1 is
   still fully declared), cite x2's established bound ([c_bound]) scaled by [abs
   coeff = 1], divided by 1 (x1's own coefficient). *)
let build_int_lin_le_ok dir =
  let e, _c_bound, _model_row, opb, pbp, expl =
    setup_int_lin_le ~x2_lo:1 ~rhs:2 dir "intlinle_ok"
  in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  (* [expl]'s base is [Model_row model_row]. This used to install a [~model_id] thunk
     that failed if consulted, to prove the base was not [Trivial]; M1-T31 deleted
     both, so there is nothing left that could be consulted. *)
  let ctx = Justify.create ~writer:w ~encoding:e in
  let id = Justify.emit ctx expl in
  Writer.delete w id;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x1", 0); ("x2", 1) ]));
  close_out oc;
  (opb, pbp)

(* x2_lo = 2: the excluded bound fact is [x2 >= 2], *two* steps above x2's declared lo
   of 0. This is the case that caught D-0010: int_lin_le used to state it as the single
   literal [(1, x2_ge_2)] at rhs 2, which no proof state can satisfy since one 0/1
   literal at coefficient 1 reaches at most 1. Under D-0013 the fact does not need
   restating at all -- [c_bound] (the constraint that already established [x2 >= 2])
   is cited directly, by id, scaled by [abs coeff]; the gap D-0010 found is simply not
   expressible any more, since there is no chain length left to get wrong. Counted,
   not a probe: it guards the fix. *)
let build_int_lin_le_gap dir =
  let e, _c_bound, _model_row, opb, pbp, expl =
    setup_int_lin_le ~x2_lo:2 ~rhs:3 dir "intlinle_gap"
  in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:false oc in
  Encoding.start_proof e w;
  (* Same as [build_int_lin_le_ok]: [expl]'s base is a [Model_row], and since M1-T31
     there is no ambient row it could have been instead. *)
  let ctx = Justify.create ~writer:w ~encoding:e in
  let id = Justify.emit ctx expl in
  Writer.delete w id;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x1", 0); ("x2", 2) ]));
  close_out oc;
  (opb, pbp)

(* ------------------------------------------------------------------ *)
(* D-0013, checked end to end: the worked example itself.              *)
(*                                                                     *)
(* 2*x1 + 4*x2 = 7, x1/x2 in [0,3] -- refuted at the root, no search   *)
(* at all. int_lin_eq posts as two int_lin_le instances (D-0011); run  *)
(* to a joint fixpoint the way engine.ml will, one of the two hits the *)
(* cross-instance conflict D-0013's own worked example ends on. This   *)
(* is the derivation docs/DECISIONS.md D-0013 records as accepted by   *)
(* the checker in full; this test is what checks the *solver*          *)
(* actually produces it, not just that the hand-written proof does.    *)
(* ------------------------------------------------------------------ *)

let propagate_pair (le, ge) store =
  let rec loop () =
    let snap = Store.For_tests.snapshot store in
    match Linear.propagate le store with
    | Propagator.Conflict _ as c -> c
    | Propagator.Fixpoint -> (
        match Linear.propagate ge store with
        | Propagator.Conflict _ as c -> c
        | Propagator.Fixpoint ->
            if Store.For_tests.same_domains store snap then Propagator.Fixpoint
            else loop ())
  in
  loop ()

let setup_d0013 () =
  let e = Encoding.create () in
  Encoding.declare_int e "x1" ~lo:0 ~hi:3;
  Encoding.declare_int e "x2" ~lo:0 ~hi:3;
  let opb_terms, const = Encoding.linear_terms_int_lin_le e [ (2, "x1"); (4, "x2") ] in
  let geq_id, leq_id = Encoding.add_equality e opb_terms (7 - const) in
  let store =
    Store.create ~names:[| "x1"; "x2" |] ~domains:[| Domain.make 0 3; Domain.make 0 3 |]
  in
  let le, ge =
    Lin_eq.make store
      [ (2, Var.of_int 0); (4, Var.of_int 1) ]
      7 ~le_id:leq_id ~ge_id:geq_id
  in
  let outcome = propagate_pair (le, ge) store in
  (e, opb_terms, geq_id, leq_id, outcome)

let build_d0013_conflict dir =
  let e, opb_terms, _geq_id, _leq_id, outcome = setup_d0013 () in
  let expl =
    match outcome with
    | Propagator.Conflict c -> Explanation.force c.Store.c_why
    | Propagator.Fixpoint -> failwith "build_d0013_conflict: expected a Conflict"
  in
  let opb = Filename.concat dir "d0013.opb" in
  let pbp = Filename.concat dir "d0013.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "2*x1 + 4*x2 = 7, x1/x2 in [0,3]" ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:false oc in
  Encoding.start_proof e w;
  (* Every base in this derivation is a [Model_row]; M1-T31 leaves no ambient row for
     one of them to have been instead. *)
  let ctx = Justify.create ~writer:w ~encoding:e in
  let id = Justify.emit ctx expl in
  Writer.conclusion w (Writer.Unsat (Some id));
  close_out oc;
  ignore opb_terms;
  (opb, pbp)

let test_d0013_conflict () =
  (* Solved shape: propagation alone (no search) must already find the conflict. *)
  let _, _, _, _, outcome = setup_d0013 () in
  check "D-0013: 2x1+4x2=7 in [0,3]^2 is refuted by propagation alone, no search"
    (match outcome with Propagator.Conflict _ -> true | Propagator.Fixpoint -> false);
  (* The divisor text D-0013's own worked example calls out explicitly (task
     instructions: "assert that a division emits the divisor you expect"). Both
     int_lin_le instances divide by their own coefficient magnitude: 4 for x2's
     pruning, 2 for x1's. *)
  let s =
    text (fun w ->
        let _, _, _, _, outcome = setup_d0013 () in
        let expl =
          match outcome with
          | Propagator.Conflict c -> Explanation.force c.Store.c_why
          | Propagator.Fixpoint -> failwith "test_d0013_conflict: expected a Conflict"
        in
        let e = Encoding.create () in
        Encoding.declare_int e "x1" ~lo:0 ~hi:3;
        Encoding.declare_int e "x2" ~lo:0 ~hi:3;
        let opb_terms, const =
          Encoding.linear_terms_int_lin_le e [ (2, "x1"); (4, "x2") ]
        in
        let _geq_id, _leq_id = Encoding.add_equality e opb_terms (7 - const) in
        Encoding.start_proof e w;
        let ctx = Justify.create ~writer:w ~encoding:e in
        ignore (Justify.emit ctx expl))
  in
  let ends_with suffix s =
    let ls = String.length s and lsuf = String.length suffix in
    ls >= lsuf && String.sub s (ls - lsuf) lsuf = suffix
  in
  (* [rule_body], not [strip_label]: under 3.0 a `pol` is introduced as `@cN pol ...`
     AND terminated with `;`, and the claim pinned here -- that some step divides by
     this coefficient -- is about the derivation, not about its name or punctuation. *)
  let lines = List.map Writer.For_tests.rule_body (String.split_on_char '\n' s) in
  check "D-0013: some step divides by 4 (x2's own coefficient)"
    (List.exists
       (fun l -> String.length l > 0 && l.[0] = 'p' && ends_with " 4 d" l)
       lines);
  check "D-0013: some step divides by 2 (x1's own coefficient)"
    (List.exists
       (fun l -> String.length l > 0 && l.[0] = 'p' && ends_with " 2 d" l)
       lines);
  run_veripb ~name:"D-0013: 2x1+4x2=7 in [0,3]^2, root conflict, checked end to end"
    ~build:build_d0013_conflict

(* ------------------------------------------------------------------ *)
(* M1-T13 / D-0018: [emit_rup_clause], the door [Trace] writes through. *)
(* ------------------------------------------------------------------ *)

(* Three things are worth pinning here, all of which [Trace]'s own tests would only see
   indirectly: the exact text (a clause, in Opb's `+1 l ... >= 1 ;` form), that it is
   NOT memoised (two structurally identical trace lines are two different prunings and
   must be two different ids -- memoising on structure would silently merge them, and
   memoising on identity would never fire anyway), and that a literal about a variable
   the encoding never declared is refused here rather than several lines later inside
   veripb. *)
let test_emit_rup_clause () =
  let s =
    text (fun w ->
        let _, ctx, _ = build_ctx w in
        ignore
          (Justify.For_tests.emit_rup_clause ctx ~origin:"trace"
             [ Lit.ge "x" 2; Lit.negate (Lit.ge "x" 3) ]))
  in
  check_eq "emit_rup_clause: writes the clause verbatim"
    ~expected:"rup +1 x_ge_2 +1 ~x_ge_3 >= 1 ;"
    ~got:(Writer.For_tests.strip_label (List.nth (String.split_on_char '\n' s) 2));
  let _, r =
    emitted (fun w ->
        let _, ctx, _ = build_ctx w in
        let a = Justify.For_tests.emit_rup_clause ctx ~origin:"trace" [ Lit.ge "x" 2 ] in
        let b = Justify.For_tests.emit_rup_clause ctx ~origin:"trace" [ Lit.ge "x" 2 ] in
        check "emit_rup_clause: not memoised -- one id per line, not per clause value"
          (a <> b);
        (* Both are this test's to retire: an id you receive is an id you delete. *)
        Writer.delete_many w [ a; b ])
  in
  expect_ok "emit_rup_clause: no exception" r;
  let _, r =
    emitted (fun w ->
        let _, ctx, _ = build_ctx w in
        ignore
          (Justify.For_tests.emit_rup_clause ctx ~origin:"trace" [ Lit.ge "nosuchvar" 1 ]))
  in
  check "emit_rup_clause: an undeclared variable is refused here, not by veripb"
    (match r with Error (Invalid_argument _) -> true | _ -> false)

(* ------------------------------------------------------------------ *)
(* M2-T9. The claim index: clause -> the line that states it.          *)
(* ------------------------------------------------------------------ *)

(* An index is a new thing, so it can be wrong in new ways, and none of them is visible
   from "the proof still verifies": a reused id that names the wrong line is a valid
   [pol] over the wrong constraint (D-0020's lesson -- "veripb accepts" is not evidence
   that a derivation is load-bearing), and an index that never fires at all leaves the
   old duplicate lines and passes every pre-existing check. So each way it can be wrong
   gets its own check, and the first of them is the one that catches the break the
   handover asked for: point the index at a line that does not state the clause.

     * it fires at all, and the reuse is against the RIGHT line -- checked by reading
       the emitted text back and matching the reused id's own line against the clause;
     * it is keyed structurally, not on rendered OPB names, which [Lit.sanitize]
       makes non-injective;
     * it is order-insensitive, because a clause is a set;
     * it does not survive its level (the stale-after-a-backtrack case), and
     * it does not reach *up* a level, which is I-S4 as a precondition and what keeps
       [Search]'s nogood out of its way;
     * the outermost line wins when two lines state the same clause;
     * [defining_lit] answers only for a unit line, because only a unit line
       establishes a literal (D-0009). *)

(* The body of the line labelled [@c<id>] in [text], label stripped, or "" if no line
   carries that label. *)
let line_labelled text id =
  let want = Printf.sprintf "@c%d " id in
  let n = String.length want in
  let rec go = function
    | [] -> ""
    | l :: rest ->
        if String.length l >= n && String.sub l 0 n = want then
          Writer.For_tests.strip_label l
        else go rest
  in
  go (String.split_on_char '\n' text)

(* ---- resolving an id to its line WITHOUT a label (M2-T14) -------------------

   The check below wants to know that the id the index handed back names the line that
   states the clause. It used to ask that of [line_labelled], i.e. by reading a label.
   Format 2.0 had no labels, so there the question could not be asked at all and the lane
   asserted [false] on purpose rather than pass vacuously -- honest, but it left that run
   permanently one check red, and a run that is always red is a run people stop reading.

   D-0046 has since removed 2.0, so that particular bind is gone. The content-based
   resolution below is kept anyway, and deliberately: it does not depend on labelling at
   all, so it is the stronger check of the two and it cannot rot the way the label-based
   one did. VeriPB numbers constraints itself -- the `f <n>` header loads n model rows as
   ids 1..n, and every rule that mints an id takes the next one, in file order -- so
   walking the file with that counter reproduces the checker's own numbering. *)

(* The model-row count off the proof's own `f <n>` header. 3.0 terminates it with ` ;`,
   which splitting on spaces discards. *)
let model_row_count text =
  let rec go = function
    | [] -> 0
    | l :: rest -> (
        match String.split_on_char ' ' (String.trim (Writer.For_tests.strip_label l)) with
        | "f" :: n :: _ -> ( try int_of_string (String.trim n) with _ -> go rest)
        | _ -> go rest)
  in
  go (String.split_on_char '\n' text)

(* Which rules mint an id: exactly the emitters in writer.ml that call [fresh]. `#`,
   `w`, `del`, `*`, `output`, `conclusion` and the level markers mint nothing, so they
   must not advance the counter. *)
let mints_id line =
  let body = Writer.For_tests.strip_label line in
  List.exists
    (fun p ->
      String.length body >= String.length p && String.sub body 0 (String.length p) = p)
    [ "pol "; "rup "; "ia "; "red "; "solx "; "soli "; "obju " ]

(* The body of the line that mints constraint id [id], 3.0 label stripped, or "" if no
   line mints it. Works in both formats. *)
let line_minting_id text id =
  let n = ref (model_row_count text) in
  let rec go = function
    | [] -> ""
    | l :: rest ->
        if mints_id l then (
          incr n;
          if !n = id then Writer.For_tests.strip_label l else go rest)
        else go rest
  in
  go (String.split_on_char '\n' text)

let test_index_reuses_the_right_line () =
  let clause = [ Lit.ge "x" 2; Lit.negate (Lit.ge "x" 3) ] in
  let s, r =
    emitted (fun w ->
        let _, ctx, _ = build_ctx w in
        let trace_id = Justify.For_tests.emit_rup_clause ctx ~origin:"trace" clause in
        let last = Writer.last_id w in
        let reused = Justify.emit ctx (Explanation.clause clause) in
        check "index: an Explanation.Clause reuses the trace line's id" (reused = trace_id);
        check "index: and mints no new line for it" (Writer.last_id w = last);
        (* The one check that would catch an index pointing at the WRONG line. An id is
           just an integer, so [reused = trace_id] only says the two agree; this says
           the line that id labels really does state the clause. *)
        Writer.delete w trace_id;
        reused)
  in
  let reused = match r with Ok id -> id | Error _ -> -1 in
  (* [reused = trace_id] above only says two integers agree. THIS is the check that
     would catch an index pointing at the wrong line: the line that mints that id
     really does state the clause. Asked by CONTENT, which is what M2-T14 changed here
     and is a keeper: the ` ;` in the expectation belongs to [Opb.constr_to_string], not
     to the rule terminator. *)
  let expected = "rup +1 x_ge_2 +1 ~x_ge_3 >= 1 ;" in
  check_eq "index: the reused id names the line that states the clause" ~expected
    ~got:(line_minting_id s reused);
  (* The same line must also carry `@c<reused>` as its label. That was the whole of this
     lane before M2-T14; it is kept, so nothing is checked less, and it doubles as a
     cross-check that the content-based numbering above agrees with what the writer
     labelled. *)
  check_eq "index: and the line's @c label agrees with that numbering" ~expected
    ~got:(line_labelled s reused);
  expect_ok "index: no exception" (Result.map ignore r)

let test_index_is_structural () =
  (* [Lit.sanitize] maps every non-alphanumeric to '_', so these two distinct variables
     render to the same OPB name. An index keyed on [Lit.to_string] would hand back the
     first one's line for the second one's clause -- a valid line about the wrong
     variable, which is exactly the class of defect D-0009 and D-0020 record. *)
  let _, r =
    emitted (fun w ->
        let e = Encoding.create () in
        Encoding.declare_int e "a-b" ~lo:0 ~hi:3;
        Encoding.declare_int e "a_b" ~lo:0 ~hi:3;
        Encoding.start_proof e w;
        let ctx = Justify.create ~writer:w ~encoding:e in
        check "index: the two variables really do render to one OPB name"
          (String.equal (Lit.to_string (Lit.ge "a-b" 2)) (Lit.to_string (Lit.ge "a_b" 2)));
        let first =
          Justify.For_tests.emit_rup_clause ctx ~origin:"trace" [ Lit.ge "a-b" 2 ]
        in
        let last = Writer.last_id w in
        let second = Justify.emit ctx (Explanation.clause [ Lit.ge "a_b" 2 ]) in
        check "index: a different variable with the same OPB name is NOT reused"
          (second <> first);
        check "index: so it mints its own line" (Writer.last_id w > last);
        Writer.delete_many w [ first; second ])
  in
  expect_ok "index: structural key, no exception" r

let test_index_ignores_clause_order () =
  let _, r =
    emitted (fun w ->
        let _, ctx, _ = build_ctx w in
        let a = Lit.ge "x" 2 and b = Lit.negate (Lit.ge "x" 3) in
        let first = Justify.For_tests.emit_rup_clause ctx ~origin:"trace" [ a; b ] in
        let last = Writer.last_id w in
        let reused = Justify.emit ctx (Explanation.clause [ b; a ]) in
        check "index: a clause is a set -- literal order does not matter"
          (reused = first && Writer.last_id w = last);
        Writer.delete w first)
  in
  expect_ok "index: clause order, no exception" r

(* M6-T17: per-level bookkeeping. Stated clauses at levels 1, 2, 3; wipe 2 drops 2 and 3
   only; mint again at 2; wipe 1 drops everything. *)
let test_wipe_levels_scene () =
  let _, r =
    emitted (fun w ->
        let _, ctx, _ = build_ctx w in
        Writer.set_level w 1;
        let l1 = Justify.For_tests.emit_rup_clause ctx ~origin:"t" [ Lit.ge "x" 1 ] in
        Writer.set_level w 2;
        let l2 = Justify.For_tests.emit_rup_clause ctx ~origin:"t" [ Lit.ge "x" 2 ] in
        Writer.set_level w 3;
        let l3 = Justify.For_tests.emit_rup_clause ctx ~origin:"t" [ Lit.ge "x" 3 ] in
        Justify.wipe_level ctx 2;
        check "scene: level 1 survives a wipe of 2"
          (Writer.is_live w l1 && (not (Writer.is_live w l2)) && not (Writer.is_live w l3));
        Writer.set_level w 2;
        let again = Justify.emit ctx (Explanation.clause [ Lit.ge "x" 2 ]) in
        check "scene: a wiped clause is re-derived" (again <> l2 && Writer.is_live w again);
        let kept = Justify.emit ctx (Explanation.clause [ Lit.ge "x" 1 ]) in
        check "scene: the surviving level-1 line is handed back" (kept = l1);
        Justify.wipe_level ctx 1;
        check "scene: wipe 1 retires the rest"
          ((not (Writer.is_live w l1)) && not (Writer.is_live w again)))
  in
  expect_ok "scene" r

let test_index_levels () =
  let _, r =
    emitted (fun w ->
        let _, ctx, _ = build_ctx w in
        let clause = [ Lit.ge "x" 2 ] in
        (* (a) Reaching UP a level is refused: a line at level 2 must not be handed to a
           caller writing at level 1, because `w 2` would retire the cited line and
           leave the citing one. This is I-S4 as a precondition, and it is what keeps
           [Search]'s nogood -- emitted at the parent level -- from ever being answered
           with a trace line from inside the branch it closes. *)
        Writer.set_level w 2;
        let deep = Justify.For_tests.emit_rup_clause ctx ~origin:"trace" clause in
        Writer.set_level w 1;
        let shallow = Justify.emit ctx (Explanation.clause clause) in
        check "index: a line at a deeper level is not reused by a shallower one"
          (shallow <> deep);
        (* (b) Stale after a backtrack: wiping level 2 must take the index entry with
           it, so nothing later cites an id the proof no longer contains. Asked at
           level 1, where (a) would refuse it anyway, and then at level 2 again, where
           only the wipe can be the reason. *)
        Writer.set_level w 2;
        let deep2 =
          Justify.For_tests.emit_rup_clause ctx ~origin:"trace" [ Lit.ge "x" 3 ]
        in
        check "index: the level-2 line is live before the wipe" (Writer.is_live w deep2);
        Justify.wipe_level ctx 2;
        check "index: and gone after it" (not (Writer.is_live w deep2));
        Writer.set_level w 2;
        let after = Justify.emit ctx (Explanation.clause [ Lit.ge "x" 3 ]) in
        check "index: a wiped line is not reused at the same level afterwards"
          (after <> deep2);
        (* (c) The outermost line wins when two lines state the same clause. Both are
           written -- [emit_rup_clause] never consults the index -- and the one a later
           caller may cite is the one that survives the most backtracking. *)
        Writer.set_level w 0;
        let outer =
          Justify.For_tests.emit_rup_clause ctx ~origin:"trace" [ Lit.ge "x" 1 ]
        in
        Writer.set_level w 3;
        let inner =
          Justify.For_tests.emit_rup_clause ctx ~origin:"trace" [ Lit.ge "x" 1 ]
        in
        check "index: two lines can state one clause -- Trace always writes its own"
          (inner <> outer);
        let got = Justify.emit ctx (Explanation.clause [ Lit.ge "x" 1 ]) in
        check "index: and the outermost of the two is the one handed back" (got = outer);
        Justify.wipe_level ctx 1;
        Writer.set_level w 0;
        Writer.delete_many w [ shallow; outer ])
  in
  expect_ok "index: levels, no exception" r

let test_defining_lit () =
  let _, r =
    emitted (fun w ->
        let _, ctx, _ = build_ctx w in
        let unit_id =
          Justify.For_tests.emit_rup_clause ctx ~origin:"trace" [ Lit.ge "x" 2 ]
        in
        let pair =
          Justify.For_tests.emit_rup_clause ctx ~origin:"trace"
            [ Lit.ge "x" 3; Lit.negate (Lit.ge "x" 1) ]
        in
        check "defining_lit: a unit line establishes its literal"
          (Justify.For_tests.defining_lit ctx (Lit.ge "x" 2) = Some unit_id);
        (* D-0009: a multi-literal clause establishes nothing about any one of its
           literals, so the index must not answer for its members. *)
        check "defining_lit: a member of a two-literal clause is NOT established"
          (Justify.For_tests.defining_lit ctx (Lit.ge "x" 3) = None);
        check "defining_lit: a literal no line has stated is None"
          (Justify.For_tests.defining_lit ctx (Lit.negate (Lit.ge "x" 2)) = None);
        check "defining_lit: the two-literal clause itself IS found"
          (Justify.For_tests.defining_line ctx [ Lit.negate (Lit.ge "x" 1); Lit.ge "x" 3 ]
          = Some pair);
        (* The empty clause is deliberately not indexed: it is the root nogood's own
           claim, whose id [conclusion UNSAT] cites and [Search.solve] must not find
           answered by someone else's line. *)
        check "defining_lit: the empty clause is never indexed"
          (Justify.For_tests.defining_line ctx [] = None);
        Writer.delete_many w [ unit_id; pair ])
  in
  expect_ok "defining_lit: no exception" r

(* ------------------------------------------------------------------ *)
(* M4-T7 / D-0009: [Explanation.Defining], the summand that ASKS for   *)
(*   a constraint id instead of naming one.                            *)
(* ------------------------------------------------------------------ *)

(* Until M4-T7 [defining_lit] above had no caller, because nothing in an
   [Explanation.t] value could request an id. [Defining (c, l)] is that request. These
   lanes pin the three things the constructor promises, and the fourth -- that citing a
   bound the model does not imply is REFUSED, not quietly accepted -- is the veripb lane
   further down, because only the checker can say it. *)
let test_defining_summand () =
  let s, r =
    emitted (fun w ->
        let _, ctx, row = build_ctx w in
        let ids = ref (0, 0, 0) in
        (* The line that establishes [x >= 2], written the way [Trace] writes it. *)
        let unit_id =
          Justify.For_tests.emit_rup_clause ctx ~origin:"trace" [ Lit.ge "x" 2 ]
        in
        let before = Writer.last_id w in
        let cited =
          Justify.emit ctx
            (Explanation.combine
               [
                 Explanation.term 1 (Explanation.model_row row);
                 Explanation.defining 2 (Lit.ge "x" 2);
               ]
               1)
        in
        (* One line for the [Combine] itself and NOT ONE MORE: the [Defining] resolved
           through the claim index and minted nothing, which is the difference between
           citing a fact and restating it. *)
        check "Defining: a summand whose literal is already stated mints no extra line"
          (cited = before + 1);
        (* No line states [x >= 3], so this one has to be written. It is still a UNIT,
           which is the property [Search.rests_on_a_clause] read off this constructor until
           D-0131 retired it with the root arm it served. *)
        let before = Writer.last_id w in
        let minted =
          Justify.emit ctx
            (Explanation.combine
               [
                 Explanation.term 1 (Explanation.model_row row);
                 Explanation.defining 1 (Lit.ge "x" 3);
               ]
               1)
        in
        check "Defining: with nothing stating the literal it states it, as a unit"
          (minted = before + 2);
        (* The [Defining] that had nothing to cite minted its own unit line one id
           ahead of the [pol]; it is this test's to retire (I-X2). *)
        Writer.delete_many w [ unit_id; cited; minted - 1; minted ];
        ids := (row, unit_id, cited);
        !ids)
  in
  expect_ok "Defining: no exception" (Result.map ignore r);
  (match r with
  | Ok (row, unit_id, cited) ->
      (* And it is the RIGHT id, asked by content rather than by two integers agreeing --
         the same question [test_index_reuses_the_right_line] asks of the index. *)
      check_eq "Defining: the pol cites the line that ESTABLISHES the literal"
        ~expected:(Printf.sprintf "pol @c%d @c%d 2 * + ;" row unit_id)
        ~got:(line_labelled s cited)
  | Error _ -> ());
  check "Defining: the line it had to mint is a one-literal rup"
    (let want = "rup +1 x_ge_3 >= 1 ;" in
     List.exists
       (fun l -> Writer.For_tests.strip_label l = want)
       (String.split_on_char '\n' s))

let test_defining_is_data () =
  let e =
    Explanation.combine
      [ Explanation.weaken [ (1, Lit.ge "y" 1) ]; Explanation.defining 3 (Lit.ge "x" 2) ]
      1
  in
  (* D-0035: a cited bound fact is a fact the derivation RESTS on, so it has to show up
     in the reason set exactly as a weakened one does -- a derivation that named nothing
     for it would write a trace line over too short a tail (I-P5). *)
  check "Defining: the cited literal is in [Explanation.For_tests.lits]"
    (List.mem (Lit.ge "x" 2) (Explanation.For_tests.lits e));
  check "Defining: and its owner is in [owners]" (List.mem "x" (Explanation.owners e));
  (* [top_weaken_owners] is what [Store.apply] compares against the reason (D-0026). A
     cited variable owes the same account as a weakened one, and more of it. *)
  check
    "Defining: and in [top_weaken_owners], which is what Store checks the reason against"
    (List.mem "x" (Explanation.For_tests.top_weaken_owners e));
  check "Defining: to_string names it as a citation, not as an axiom"
    (Explanation.summand_to_string (Explanation.defining 3 (Lit.ge "x" 2))
    = "3*defining(x_ge_2)");
  (match Explanation.defining 0 (Lit.ge "x" 2) with
  | exception Invalid_argument _ ->
      check "Defining: a coefficient below 1 is refused" true
  | _ -> check "Defining: a coefficient below 1 is refused" false);
  let _, r =
    emitted (fun w ->
        let _, ctx, row = build_ctx w in
        Justify.emit ctx
          (Explanation.combine
             [
               Explanation.term 1 (Explanation.model_row row);
               Explanation.defining 1 (Lit.ge "nosuchvar" 1);
             ]
             1))
  in
  check "Defining: a literal about an undeclared variable is refused HERE, not by veripb"
    (match r with Error (Invalid_argument _) -> true | _ -> false)

(* Like [run_veripb], but the proof MUST be rejected AND the rejection must be the
   judgement this lane names, in the checker's own words. An exit status cannot tell a
   judgement from a parse error (M2-T14). *)
let run_veripb_rejects_saying ~name ~saying ~build =
  match veripb_path () with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- the rejection was NOT checked. Install it and \
         re-run; do not treat this as a pass.\n"
        name
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_justify_neg" "" in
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
      let contains needle hay =
        let n = String.length needle and h = String.length hay in
        let rec go i = i + n <= h && (String.sub hay i n = needle || go (i + 1)) in
        n = 0 || go 0
      in
      check (name ^ " (veripb rejects it)") (rc <> 0);
      check
        (name ^ " (and the rejection is that judgement, in the checker's words)")
        (contains saying out);
      if not (contains saying out) then
        Printf.printf "       checker said: %s\n" (String.trim out);
      List.iter (fun f -> try Sys.remove f with _ -> ()) [ opb; pbp; log ];
      try Sys.rmdir dir with _ -> ())

(* Model: x in [0,3] with the single row [x >= 2]. [~lit] is the bound the derivation
   cites as established. At [x >= 2] that is true of the model and the line the
   [Defining] states is sound; at [x >= 3] it is NOT a consequence -- x = 2 satisfies
   the model -- which is exactly what a caller citing a DECISION-established bound would
   be writing, and it is the whole reason lib/core/prop/alldiff.ml tests the level the
   bound was established at rather than the level it is standing on. *)
let build_defining_proof ~lit dir =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:3;
  let row = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 2) ] 1) in
  let opb = Filename.concat dir "defining.opb" in
  let pbp = Filename.concat dir "defining.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x >= 2" ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let before = Writer.last_id w in
  let derived =
    Justify.emit ctx
      (Explanation.combine
         [ Explanation.term 1 (Explanation.model_row row); Explanation.defining 1 lit ]
         1)
  in
  (* Everything this scene minted is this scene's to retire (I-X2): the [pol], and the
     unit line the [Defining] had to state because nothing else had. *)
  for id = before + 1 to derived do
    Writer.delete w id
  done;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x", 2) ]));
  close_out oc;
  (opb, pbp)

(* ------------------------------------------------------------------ *)
(* M2-L0 / D-0043, test (a): the conclusion is what makes the CHECKER  *)
(*   reject a `pol` that derives less than the pruning claimed.        *)
(* ------------------------------------------------------------------ *)

(* M1-T51 measured this break at the [Writer] level, with the claim handed to
   [Writer.pol_concluding] by the test itself (test_proof.ml,
   [test_pol_states_its_conclusion]). The gap it left is the one D-0043 closes: nothing
   in [lib/] had a claim to hand it, because [Explanation.Combine] records how a bound was
   derived and not what. This test is the same break one layer up, with the claim coming
   from where it now lives -- [Reason.justified]'s [concludes] -- through
   [Justify.For_tests.emit_concluding].

   M8-bits-encoding-T5 (D-0131) changed what that door writes. A conclusion that is one
   literal no longer goes out as `pol` + `ia` + `del`: it is `rup <literal> >= 1 ;`, one
   line, checked by the checker's unit propagation against the page rather than
   syntactically against a derivation it never sees. Two consequences for these lanes:

     - the "truncated derivation" corruption has no site on the stated path (no `pol`
       is written there), so the control is the corruption a `rup` CAN carry: a
       conclusion one rung STRONGER than the derivation supports, refused at the line;
     - a `rup` over a CONTRADICTORY database is accepted whatever it claims (CLAUDE.md,
       D-0066), so the stated lanes run over the SATISFIABLE half of the model (c1 and
       c2 alone, x = 1 satisfies both) and conclude nothing. The bare lanes keep the
       UNSAT model and the `pol` they always had.

   Four lanes, and the first two exist so the last two mean something:

     1. the honest derivation, bare               -- `pol`, must be ACCEPTED
     2. the honest derivation, stating its bound  -- `rup +1 x_ge_1 >= 1`, ACCEPTED,
        and the proof holds that line and no `ia` and no `pol` for the pruning
     3. the derivation truncated to its leftmost operand, bare -- derives a clause
        strictly weaker than the bound the pruning claimed and is ACCEPTED. This lane
        asserts the ACCEPTANCE: if it ever starts failing, a bare [pol] has grown a
        conclusion check and this test's premise wants re-measuring, not deleting.
     4. the honest derivation stating a bound it does NOT support (x >= 2 where
        c1 + c2 give x >= 1) -- REJECTED, in the checker's RUP words.

   On the UNSAT half the contradiction is derived under its own origin, so the mutation
   knob cannot reach it: what differs between lanes is the pruning's line and nothing
   else. *)
let conclusion_break_opb dir name ~unsat =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:3;
  Encoding.declare_int e "y" ~lo:0 ~hi:3;
  let v = Lit.ge "x" 1 and u = Lit.ge "y" 2 in
  (* c1 + c2, halved, is `x >= 1`; c3 says the opposite, so the model is UNSAT and the
     proof can conclude. c1 alone is what the truncation leaves behind. *)
  let c1 = Encoding.add_constraint e (Opb.ge [ (1, v); (1, u) ] 1) in
  let c2 = Encoding.add_constraint e (Opb.ge [ (1, v); (1, Lit.negate u) ] 1) in
  let c3 =
    if unsat then Some (Encoding.add_constraint e (Opb.ge [ (1, Lit.negate v) ] 1))
    else None
  in
  let opb = Filename.concat dir (name ^ ".opb") in
  let oc = open_out opb in
  (* The .opb and the .pbp are one artefact in two files and they must agree about
     labelling, or the checker stops at the GRAMMAR and never judges the derivation --
     found by M2-L5, when this pair disagreed and the lane asserting REJECTED **passed on
     the parse error**. That is D-0020/D-0030's rule exactly. Labelling is now
     unconditional on both sides (D-0046), so they cannot disagree; the note stays
     because the failure it records is what a future knob here would reintroduce. *)
  Encoding.write_opb e oc;
  close_out oc;
  (e, opb, c1, c2, c3)

let test_conclusion_rejects_a_weakened_pol () =
  match veripb_path () with
  | None ->
      incr failures;
      print_endline
        ("FAIL M2-L0/D-0043 (a): " ^ Baguette_proof.Checker.not_found_message
       ^ " -- the whole point of this test is that the CHECKER rejects the weakened \
          derivation, so with no checker there is nothing here. This is not a pass.")
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_concl" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let log = Filename.concat dir "log" in
      let site = "combine(2 summand(s), / 2)" in
      let contains needle hay =
        let n = String.length needle and h = String.length hay in
        let rec go i = i + n <= h && (String.sub hay i n = needle || go (i + 1)) in
        n = 0 || go 0
      in
      let slurp path =
        let ic = open_in_bin path in
        let s = really_input_string ic (in_channel_length ic) in
        close_in ic;
        s
      in
      (* [stated]: does the pruning go out through [emit_concluding] with the
         [Reason.fact] it concluded (x >= [value]), or through plain [emit]?
         [truncated]: is the `pol` corrupted to its leftmost operand? Returns [true] iff
         veripb ACCEPTED, and the proof's text, so a lane can assert the SHAPE of the
         line as well as the verdict. *)
      let run ~name ~stated ~truncated ~value =
        let unsat = not stated in
        let e, opb, c1, c2, c3 = conclusion_break_opb dir name ~unsat in
        let pbp = Filename.concat dir (name ^ ".pbp") in
        let oc = open_out pbp in
        let mutation = Mutation.make ~site Mutation.Truncate_derivation in
        let w =
          if truncated then
            Mutation.create_mutated ~comments:false ~audit:true ~mutation oc
          else Writer.create ~comments:false ~audit:true oc
        in
        Encoding.start_proof e w;
        let ctx = Justify.create ~writer:w ~encoding:e in
        (* The pruning as a propagator builds it: one [Combine] over the two rows,
           divided by 2, and the bound it concluded. [x >= 1] with [x] declared from 0,
           so the fact materialises to the literal the line claims. *)
        let expl =
          Explanation.combine
            [
              Explanation.term 1 (Explanation.model_row c1);
              Explanation.term 1 (Explanation.model_row c2);
            ]
            2
        in
        let concludes = Some (Reason.at_least ~name:"x" ~decl:0 value) in
        let id =
          if stated then Justify.For_tests.emit_concluding ctx ~concludes expl
          else Justify.emit ctx expl
        in
        if truncated && Mutation.note w = None then (
          incr failures;
          Printf.printf
            "FAIL M2-L0 %s: the Truncate_derivation knob never fired at site %S, so this \
             lane corrupted nothing and its verdict means nothing.\n"
            name site);
        Writer.delete w id;
        (match c3 with
        | Some c3 ->
            let bottom =
              Writer.pol w ~origin:"the contradiction"
                Pol.(add (div (add (id c1) (id c2)) 2) (id c3))
            in
            Writer.conclusion w (Writer.Unsat (Some bottom))
        | None -> Writer.conclusion w Writer.No_conclusion);
        close_out oc;
        let ok =
          Sys.command
            (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
               (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
          = 0
        in
        (ok, slurp pbp)
      in
      check "D-0043 (a) baseline: an honest Combine, emitted bare, is accepted"
        (fst (run ~name:"honest_bare" ~stated:false ~truncated:false ~value:1));
      let ok, text = run ~name:"honest_stated" ~stated:true ~truncated:false ~value:1 in
      check
        "D-0043 (a) baseline: the same Combine through emit_concluding is accepted -- \
         stating the bound costs nothing when the derivation is honest"
        ok;
      check
        "D-0131: the stated conclusion is ONE `rup` of the literal, with no `ia` and no \
         `pol` for the pruning"
        (contains "rup +1 x_ge_1 >= 1 ;" text
        && (not (contains " ia " text))
        && not (contains " pol " text));
      check
        "D-0043 (a) THE GAP: a Combine truncated to derive strictly LESS than the bound \
         the pruning claimed is still ACCEPTED when nothing states the claim"
        (fst (run ~name:"weak_bare" ~stated:false ~truncated:true ~value:1));
      check
        "D-0043 (a) THE CONTROL, in D-0131's form: a conclusion the derivation does NOT \
         support (x >= 2 where the rows give x >= 1), stated as the `rup` it now is, is \
         REJECTED at the line"
        (not (fst (run ~name:"over_stated" ~stated:true ~truncated:false ~value:2)));
      (* And it is the RUP check that rejects it, not a parse error or a dangling
         label. Asserted at full strength: an exit status cannot tell a JUDGEMENT from a
         refusal to parse, which is how four lanes came to be green (M2-T14). The model
         is satisfiable, so the database is not contradictory and this refusal is a
         judgement about the claim (CLAUDE.md on `rup`'s vacuity). *)
      check "D-0043 (a): the rejection is the RUP check, in the checker's words"
        (contains
           "The constraint is not implied by reverse unit propagation (RUP) from core \
            and derived database."
           (slurp log));
      Sys.readdir dir
      |> Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ());
      try Sys.rmdir dir with _ -> ())

(* ------------------------------------------------------------------ *)
(* M2-L5 / D-0044: REDUCTION as a named, swappable component.          *)
(*   (a) hand-built rows, pinned against RoundingSat's definition;     *)
(*   (b) the conflicting invariant is preserved;                       *)
(*   (c) the checker-level control -- a TRUNCATED reduction is         *)
(*       rejected once M2-L0's conclusion is stated, and accepted      *)
(*       bare.                                                         *)
(* ------------------------------------------------------------------ *)

(* The literals every M2-L5 test is built from. Three order literals on three
   single-digit domains -- D-0028 makes the encoding width-proportional and nothing here
   needs width. *)
let rv = Lit.ge "x" 1
let ru = Lit.ge "y" 2
let rw = Lit.ge "z" 1

(* [falsified] as a set membership, which is all [Reduce.view] is ever shown: no store,
   no live state (reduce.ml's header, and analysis.ml's [view] for the same reason). *)
let falsified_in set l = List.exists (Lit.equal l) set
let view row ~pivot ~falsified = { Reduce.row; pivot; falsified = falsified_in falsified }

(* ------------------------------------------------------------- (a) *)

(* The worked case of reduce.ml's header and of D-0044's table:

     C = 3v + 3u + 1w >= 5,  pivot v (d = 3),  u and w NOT falsified

   [division] weakens every non-falsified literal but the pivot, so u and w both go and
   the row collapses to the pivot alone. [roundToOne] weakens only what the division
   would round -- w, whose coefficient 1 is not a multiple of 3 -- and keeps u, whose 3
   is. [v + u >= 2] is strictly stronger than [v >= 1] over 0-1 variables, which is the
   dominance D-0044 cites and the whole reason both names exist. *)
let test_reduce_pins_both_rules () =
  let row = Learned.make [ (3, rv); (3, ru); (1, rw) ] 5 in
  check_eq "M2-L5 (a): the hand-built reason row itself"
    ~expected:"+3 x_ge_1 +3 y_ge_2 +1 z_ge_1 >= 5" ~got:(Learned.to_string row);
  let v = view row ~pivot:rv ~falsified:[] in
  check "M2-L5 (a): the row propagates its pivot, so it is a legitimate reason"
    (Reduce.propagates row ~pivot:rv ~falsified:(falsified_in []));
  (match Reduce.division.reduce v with
  | None -> check "M2-L5 (a): division applies" false
  | Some o ->
      check_eq "M2-L5 (a) division: 3v+3u+w >= 5, pivot v -> v >= 1"
        ~expected:"+1 x_ge_1 >= 1" ~got:(Learned.to_string o.reduced);
      check "M2-L5 (a) division: divides by the pivot's coefficient" (o.divisor = 3);
      check_eq "M2-L5 (a) division: the literal axioms it adds are ~u and ~w, scaled"
        ~expected:"3*~y_ge_2 1*~z_ge_1"
        ~got:
          (String.concat " "
             (List.map
                (fun (c, l) -> Printf.sprintf "%d*%s" c (Lit.to_string l))
                o.weakened));
      check "M2-L5 (a) division: its own postcondition holds"
        (Reduce.postcondition_holds Reduce.division v o));
  match Reduce.round_to_one.reduce v with
  | None -> check "M2-L5 (a): roundToOne applies" false
  | Some o ->
      check_eq "M2-L5 (a) roundToOne: the same row -> v + u >= 2, strictly stronger"
        ~expected:"+1 x_ge_1 +1 y_ge_2 >= 2" ~got:(Learned.to_string o.reduced);
      check_eq "M2-L5 (a) roundToOne: it weakens ONLY w, whose 1 is not a multiple of 3"
        ~expected:"1*~z_ge_1"
        ~got:
          (String.concat " "
             (List.map
                (fun (c, l) -> Printf.sprintf "%d*%s" c (Lit.to_string l))
                o.weakened));
      check "M2-L5 (a) roundToOne: its own postcondition holds"
        (Reduce.postcondition_holds Reduce.round_to_one v o);
      (* D-0044's "divide so the reduced reason has slack zero", asserted rather than
         quoted. *)
      check "M2-L5 (a) roundToOne: the reduced reason has slack exactly zero"
        (Reduce.slack o.reduced ~falsified:(falsified_in []) = 0);
      (* And the dominance is the wrong way round for the other rule's postcondition:
         roundToOne's output keeps a non-falsified literal, which is exactly what
         [division]'s own clause forbids. A standing proof that the postconditions are
         each rule's and not the type's (analysis.ml's [conflict_side] does this job for
         the cut criterion). *)
      check
        "M2-L5 (a): division's postcondition is DIVISION's -- roundToOne's output fails \
         it"
        (not (Reduce.postcondition_holds Reduce.division v o))

(* A falsified literal is never weakened: dropping it would take its coefficient out of
   the degree but not out of the slack sum, which is exactly how a reduction loses the
   conflict (reduce.ml's header). Both rules must leave it alone, so here they agree. *)
let test_reduce_never_weakens_a_falsified_literal () =
  let row = Learned.make [ (3, rv); (2, ru) ] 3 in
  let v = view row ~pivot:rv ~falsified:[ ru ] in
  let expect name (r : Reduce.t) =
    match r.reduce v with
    | None -> check (name ^ ": applies") false
    | Some o ->
        check_eq
          (name ^ ": 3v+2u >= 3 with u falsified -> v + u >= 1")
          ~expected:"+1 x_ge_1 +1 y_ge_2 >= 1" ~got:(Learned.to_string o.reduced);
        check (name ^ ": nothing was weakened away") (o.weakened = []);
        check (name ^ ": its own postcondition holds") (Reduce.postcondition_holds r v o)
  in
  expect "M2-L5 (a) division, falsified u" Reduce.division;
  expect "M2-L5 (a) roundToOne, falsified u" Reduce.round_to_one

(* Pivot coefficient 1: the divisor is 1, roundToOne finds every coefficient a multiple
   of it, weakens nothing and returns the row unchanged -- and its [derive] is the
   IDENTITY, so no `pol` line is written for a step that does nothing. Division still
   weakens, because its rule does not consult the divisor at all. *)
let test_reduce_is_a_no_op_at_divisor_one () =
  let row = Learned.make [ (1, rv); (2, ru) ] 3 in
  let v = view row ~pivot:rv ~falsified:[] in
  (match Reduce.round_to_one.reduce v with
  | None -> check "M2-L5 (a) roundToOne at d=1: applies" false
  | Some o ->
      check_eq "M2-L5 (a) roundToOne at d=1: the row is returned unchanged"
        ~expected:(Learned.to_string row) ~got:(Learned.to_string o.reduced);
      check "M2-L5 (a) roundToOne at d=1: divisor is 1 and nothing is weakened"
        (o.divisor = 1 && o.weakened = []);
      let base = Explanation.model_row 7 in
      check "M2-L5 (a) roundToOne at d=1: [derive] is the identity -- no pol line at all"
        (o.derive base == base);
      check "M2-L5 (a) roundToOne at d=1: its own postcondition still holds"
        (Reduce.postcondition_holds Reduce.round_to_one v o));
  match Reduce.division.reduce v with
  | None -> check "M2-L5 (a) division at d=1: applies" false
  | Some o ->
      check_eq "M2-L5 (a) division at d=1: u is weakened away anyway"
        ~expected:"+1 x_ge_1 >= 1" ~got:(Learned.to_string o.reduced);
      check "M2-L5 (a) division at d=1: it does emit a step, but no division"
        (o.divisor = 1 && o.weakened <> []
        && not (o.derive (Explanation.model_row 7) == Explanation.model_row 7))

(* [reduce] answers [None], rather than something, when the rule does not apply. *)
let test_reduce_declines () =
  let row = Learned.make [ (3, rv); (3, ru) ] 4 in
  check "M2-L5 (a): a pivot that is not a literal of the row is declined"
    (Reduce.round_to_one.reduce (view row ~pivot:rw ~falsified:[]) = None);
  check "M2-L5 (a): a falsified pivot is declined -- there is nothing to resolve on"
    (Reduce.round_to_one.reduce (view row ~pivot:rv ~falsified:[ rv ]) = None)

(* ------------------------------------------------------------- (b) *)

(* THE PROPERTY M2-L5's row asks for: the reduced reason still propagates the same
   literal, and still has negative slack once that literal is falsified -- the
   conflicting invariant, which is the only reason reduction exists.

   Those two halves are one fact (see [Reduce.propagates]), and both are asserted
   separately anyway so that a future change that breaks the identity is caught by the
   test rather than hidden by it.

   Rows are pseudo-random from a FIXED seed: the determinism gate
   (scripts/check_determinism.sh) is a commit gate here, so a test that samples has to
   sample the same way twice. Coefficients stay in the single digits -- nothing about
   this property needs magnitude, and Checked's cap is not what is under test. *)
let test_reduce_preserves_the_conflicting_invariant () =
  let st = Random.State.make [| 20260918 |] in
  let pool = [| rv; ru; rw; Lit.ge "x" 2; Lit.ge "y" 1; Lit.ge "z" 3 |] in
  let bad_lanes = ref 0 and rounds = 400 in
  for _ = 1 to rounds do
    let pivot = pool.(Random.State.int st (Array.length pool)) in
    let d = 1 + Random.State.int st 6 in
    (* Two to four other literals, each falsified or not. *)
    let others =
      List.filter_map
        (fun l ->
          if Lit.equal l pivot then None
          else if Random.State.bool st then
            Some (1 + Random.State.int st 8, l, Random.State.bool st)
          else None)
        (Array.to_list pool)
    in
    let fals = List.filter_map (fun (_, l, f) -> if f then Some l else None) others in
    let free_sum =
      List.fold_left (fun acc (c, _, f) -> if f then acc else acc + c) d others
    in
    (* Degree chosen so the row PROPAGATES the pivot: slack in [0, d). *)
    let degree = free_sum - Random.State.int st d in
    if degree >= 1 then
      let row =
        Learned.make
          (List.map (fun (c, l, _) -> (c, l)) ((d, pivot, false) :: others))
          degree
      in
      let v = view row ~pivot ~falsified:fals in
      if Reduce.propagates row ~pivot ~falsified:(falsified_in fals) then
        List.iter
          (fun (r : Reduce.t) ->
            match r.reduce v with
            | None -> incr bad_lanes
            | Some o ->
                let still_propagates =
                  Reduce.propagates o.reduced ~pivot ~falsified:(falsified_in fals)
                in
                let still_conflicting =
                  Reduce.slack_with_pivot_falsified o.reduced ~pivot
                    ~falsified:(falsified_in fals)
                  < 0
                in
                if
                  not
                    (still_propagates && still_conflicting
                    && Reduce.postcondition_holds r v o)
                then incr bad_lanes)
          Reduce.reductions
  done;
  check
    (Printf.sprintf
       "M2-L5 (b): over %d pseudo-random propagating reasons, every reduction's output \
        still propagates the pivot AND still has negative slack"
       rounds)
    (!bad_lanes = 0);
  if !bad_lanes > 0 then
    Printf.printf "       %d lane(s) broke the invariant\n" !bad_lanes

(* The property above is worth nothing unless it can go red, so here is a reduction that
   breaks it, run through the same postcondition: one that weakens FALSIFIED literals
   too. Weakening a falsified literal takes its coefficient out of the degree but not out
   of the slack sum, so the slack rises by that coefficient -- and where the reason was
   tight, that is enough to lose the conflict outright.

     C = 3v + 3f >= 3,  pivot v (d = 3),  f FALSIFIED.  Slack 0, so C propagates v.

       honest      weakens nothing:        3v + 3f >= 3   / 3  ->  v + f >= 1   slack 0
       wrong       weakens f as well:      3v      >= 0   / 3  ->  v     >= 0   slack 1

   [v >= 0] is not false -- it is vacuously true, and a reduction that hands the analysis
   a vacuous reason has thrown the conflict away without saying so. The postcondition is
   what says so. *)
let test_reduce_property_has_teeth () =
  let row = Learned.make [ (3, rv); (3, ru) ] 3 in
  let v = view row ~pivot:rv ~falsified:[ ru ] in
  check "M2-L5 (b) control: the row propagates its pivot, so it is a legitimate reason"
    (Reduce.propagates row ~pivot:rv ~falsified:(falsified_in [ ru ]));
  let honest = Option.get (Reduce.round_to_one.reduce v) in
  check_eq "M2-L5 (b) control: the honest reduction keeps the falsified literal"
    ~expected:"+1 x_ge_1 +1 y_ge_2 >= 1"
    ~got:(Learned.to_string honest.reduced);
  check "M2-L5 (b) control: and it keeps the conflict"
    (Reduce.slack_with_pivot_falsified honest.reduced ~pivot:rv
       ~falsified:(falsified_in [ ru ])
     < 0
    && Reduce.postcondition_holds Reduce.round_to_one v honest);
  (* The same rule with the "never weaken a falsified literal" clause removed: weaken
     every literal but the pivot, then divide. *)
  let wrong =
    {
      Reduce.name = "weaken-everything (deliberately wrong)";
      reduce =
        (fun (vw : Reduce.view) ->
          match Reduce.round_to_one.reduce vw with
          | None -> None
          | Some o ->
              let d = o.divisor in
              let dropped =
                List.filter
                  (fun (tm : Learned.term) -> not (Lit.equal tm.lit vw.pivot))
                  (Learned.terms vw.row)
              in
              let degree =
                List.fold_left
                  (fun acc (tm : Learned.term) -> acc - tm.coeff)
                  (Learned.degree vw.row) dropped
              in
              let up x = if x <= 0 then 0 else ((x - 1) / d) + 1 in
              Some
                {
                  o with
                  reduced = Learned.make [ (1, vw.pivot) ] (up degree);
                  weakened =
                    List.map
                      (fun (tm : Learned.term) -> (tm.coeff, Lit.negate tm.lit))
                      dropped;
                });
      postcondition = Reduce.round_to_one.postcondition;
    }
  in
  match wrong.reduce v with
  | None -> check "M2-L5 (b) control: the wrong rule applies" false
  | Some o ->
      check_eq "M2-L5 (b) THE BREAK: weakening the falsified f gives a VACUOUS reason"
        ~expected:"+1 x_ge_1 >= 0" ~got:(Learned.to_string o.reduced);
      check
        "M2-L5 (b) THE BREAK: it no longer propagates the pivot and its slack is no \
         longer negative -- the conflict is gone"
        ((not (Reduce.propagates o.reduced ~pivot:rv ~falsified:(falsified_in [ ru ])))
        && Reduce.slack_with_pivot_falsified o.reduced ~pivot:rv
             ~falsified:(falsified_in [ ru ])
           >= 0);
      check
        "M2-L5 (b) THE BREAK: and the postcondition the property test uses is what says \
         so, so (b) can go red"
        (not (Reduce.postcondition_holds Reduce.round_to_one v o))

(* ------------------------------------------------------------- (c) *)

(* The model every lane of (c) is checked against.

     c1: 3v + 3u + 1w >= 5    the reason row
     c2: ~v >= 1              v is false, so the model is UNSAT (3u + w <= 4 < 5)

   Reducing c1 on pivot v derives [v >= 1] (division) or [v + u >= 2] (roundToOne); both
   imply the bound [x >= 1] the pruning claims. A TRUNCATED reduction -- roundToOne with
   its weakening step dropped, i.e. a bare division of an unweakened row -- derives
   [v + u + w >= 2], which does NOT imply [x >= 1]: by the syntactic implication rule
   2 - 1 - 1 = 0 < 1. That is the whole break, and nothing but the stated conclusion can
   see it. *)
let reduce_break_encoding () =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:3;
  Encoding.declare_int e "y" ~lo:0 ~hi:3;
  Encoding.declare_int e "z" ~lo:0 ~hi:3;
  let c1 = Encoding.add_constraint e (Opb.ge [ (3, rv); (3, ru); (1, rw) ] 5) in
  let c2 = Encoding.add_constraint e (Opb.ge [ (1, Lit.negate rv) ] 1) in
  (e, c1, c2)

(* The checker this break lane runs against. It used to be a LIST -- one entry per
   checker, each paired with the format it could read -- because a break lane measured
   against one binary says nothing about the other (M1-T46). D-0046 left one checker, so
   the list collapsed to a single entry and the pairing has nothing left to pair. The
   cost of that is recorded in D-0046 and is not hidden here: veripb 3.0.2 is now the
   sole oracle for every lane below.

   [] is a FAILURE, never a skip. *)
let reduce_break_checkers () =
  match Baguette_proof.Checker.find () with
  | None -> []
  | Some p -> [ ("veripb 3.0.2, the checker of record", p) ]

let test_reduction_truncation_is_rejected () =
  match reduce_break_checkers () with
  | [] ->
      incr failures;
      print_endline
        ("FAIL M2-L5 (c): " ^ Baguette_proof.Checker.not_found_message
       ^ " -- (c) IS the checker rejecting a truncated reduction, so with no checker \
          there is nothing here. This is not a pass.")
  | checkers -> (
      let dir = Filename.temp_file "baguette_reduce" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let log = Filename.concat dir "log" in
      let last_out = ref "" in
      (* [expl_of] picks the derivation the lane emits; [claim_of] is the ROW the lane
         says it derives, stated against the derivation through [Justify.emit_stating]
         -- the door [Pb_analysis.introduce] uses for a learned PB row -- or [None] for
         a bare `pol`. Until M8-bits-encoding-T5 (D-0131) this went through
         [emit_concluding] with the bound x >= 1 as the claim; that door now writes the
         literal as a `rup`, which states no derivation at all, so a reduction's
         arithmetic is checked by the proof exactly where lib/ checks it: an `ia` of the
         reduced row against the `pol`. Returns [true] iff veripb ACCEPTED. *)
      let run ~veripb ~name ~claim_of ~expl_of =
        let e, c1, c2 = reduce_break_encoding () in
        let pbp = Filename.concat dir (name ^ ".pbp") in
        let opb = Filename.concat dir (name ^ ".opb") in
        let oc = open_out pbp in
        let w = Writer.create ~comments:false ~audit:true oc in
        let oc_opb = open_out opb in
        Encoding.write_opb e oc_opb;
        close_out oc_opb;
        Encoding.start_proof e w;
        let ctx = Justify.create ~writer:w ~encoding:e in
        let row = Learned.make [ (3, rv); (3, ru); (1, rw) ] 5 in
        let v = view row ~pivot:rv ~falsified:[] in
        let expl = expl_of v (Explanation.model_row c1) in
        let id =
          match claim_of v with
          | Some claim -> Justify.emit_stating ctx ~claim expl
          | None -> Justify.emit ctx expl
        in
        Writer.delete w id;
        (* The contradiction is derived under its own origin, from the model rows
           directly, so every lane ends the same way and what differs between them is the
           pruning's line and nothing else. *)
        let bottom =
          Writer.pol w ~origin:"the contradiction"
            Pol.(
              add
                (div
                   (add
                      (add (id c1) (mul (axiom (Lit.negate ru)) 3))
                      (mul (axiom (Lit.negate rw)) 1))
                   3)
                (id c2))
        in
        Writer.conclusion w (Writer.Unsat (Some bottom));
        close_out oc;
        let rc =
          Sys.command
            (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
               (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
        in
        (let ic = open_in_bin log in
         last_out := really_input_string ic (in_channel_length ic);
         close_in ic);
        rc = 0
      in
      let honest (r : Reduce.t) v base = (Option.get (r.reduce v)).derive base in
      (* The row the component itself says it derives -- what [Pb_analysis] states. *)
      let reduced (r : Reduce.t) v =
        Some (Learned.to_opb (Option.get (r.reduce v)).reduced)
      in
      let bare _ = None in
      (* The truncation: roundToOne's divisor with roundToOne's weakening step dropped.
         This is not a mutation knob -- it is the defect a reduction component actually
         has, a rule that weakens less than its own definition says. *)
      let truncated _v base = Explanation.combine [ Explanation.term 1 base ] 3 in
      let contains needle hay =
        let n = String.length needle and h = String.length hay in
        let rec go i = i + n <= h && (String.sub hay i n = needle || go (i + 1)) in
        n = 0 || go 0
      in
      List.iter
        (fun (label, veripb) ->
          let tag = Printf.sprintf " [%s]" label in
          let slug =
            String.map (function 'a' .. 'z' | '0' .. '9' -> '_' | c -> c) label
          in
          let slug = String.concat "" (String.split_on_char ' ' slug) in
          let run = run ~veripb in
          check
            ("M2-L5 (c) baseline: roundToOne's derivation, emitted bare, is ACCEPTED"
           ^ tag)
            (run ~name:("rto_bare" ^ slug) ~claim_of:bare
               ~expl_of:(honest Reduce.round_to_one));
          check
            ("M2-L5 (c) baseline: roundToOne's derivation stating the row it reduces to \
              is ACCEPTED -- an honest reduction pays nothing for the `ia`" ^ tag)
            (run ~name:("rto_stated" ^ slug) ~claim_of:(reduced Reduce.round_to_one)
               ~expl_of:(honest Reduce.round_to_one));
          check
            ("M2-L5 (c) baseline: division's derivation stating its own reduced row is \
              ACCEPTED" ^ tag)
            (run ~name:("div_stated" ^ slug) ~claim_of:(reduced Reduce.division)
               ~expl_of:(honest Reduce.division));
          check
            ("M2-L5 (c) THE GAP: the reduction TRUNCATED -- divided without its \
              weakening step, so it derives v+u+w >= 2 where roundToOne derives v+u >= 2 \
              -- is still ACCEPTED bare. A bare `pol` checks well-formedness, not what \
              was claimed." ^ tag)
            (run ~name:("trunc_bare" ^ slug) ~claim_of:bare ~expl_of:truncated);
          check
            ("M2-L5 (c) THE CONTROL M1-T42 COULD NOT BUILD: the same truncated reduction \
              is REJECTED once roundToOne's row is stated against it (D-0131: through \
              emit_stating, the door Pb_analysis uses)" ^ tag)
            (not
               (run ~name:("trunc_stated" ^ slug) ~claim_of:(reduced Reduce.round_to_one)
                  ~expl_of:truncated));
          (* Which rejection it is, named at full strength: the implication check, not a
             parse error and not a dangling label. The fragment "reverse unit
             propagation" is deliberately not used -- it is the least specific thing the
             checker says, and this is an implication failure, not a RUP one. *)
          let wordings =
            [ ("\"not syntactically implied\"", "not syntactically implied") ]
          in
          let hit = List.filter (fun (_, needle) -> contains needle !last_out) wordings in
          let matched = hit <> [] in
          if matched then
            Printf.printf "note M2-L5 (c)%s said: %s\n" tag
              (String.concat " + " (List.map fst hit));
          check
            ("M2-L5 (c): the rejection is the IMPLICATION check -- \"Expected constraint \
              is not syntactically implied by the constraint at the hint.\" -- not a \
              parse error and not a dangling label" ^ tag)
            matched;
          if not matched then
            Printf.printf "       checker said: %s\n" (String.trim !last_out))
        checkers;
      Sys.readdir dir
      |> Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ());
      try Sys.rmdir dir with _ -> ())

(* M11-complexity-T5 (D-0145, D-0140 J1). The memo's hash changed: an integer mix over a
   bounded prefix, a forced [Deferred] hashed as its forced head, the hash kept for the
   wipe. Its meaning must not have: a hit is PHYSICAL identity and nothing else, a
   [Deferred] is found again after it was forced, colliding entries stay apart, and a
   wipe drops exactly the entries at or above its level. *)
let test_memo_identity_m11t5 () =
  let _, r =
    emitted (fun w ->
        let _, ctx, c = build_ctx w in
        let lin v = Explanation.For_tests.linear [ (1, Lit.ge "x" v) ] 1 in
        (* Forty explanations, many of which share the bounded hash: a Combine of the
           same five first summands differs only past [hash_width]. *)
        let comb k =
          Explanation.combine
            (List.init 5 (fun _ -> Explanation.Term (1, Explanation.model_row c))
            @ List.init k (fun _ -> Explanation.Term (1, Explanation.model_row c)))
            1
        in
        let defer e = Explanation.deferred (fun () -> e) in
        let es =
          List.init 10 (fun i -> lin (1 + (i mod 3)))
          @ List.init 10 (fun k -> comb (k + 1))
          @ List.init 10 (fun i -> defer (lin (1 + (i mod 3))))
          @ List.init 10 (fun k -> defer (comb (k + 1)))
        in
        Writer.set_level w 2;
        let ids = List.map (Justify.emit ctx) es in
        check "m11t5 memo: forty values, forty ids (structural twins are not merged)"
          (List.length (List.sort_uniq Int.compare ids) = 40);
        let last = Writer.last_id w in
        let again = List.map (Justify.emit ctx) es in
        check "m11t5 memo: each one found again by identity, forced Deferreds included"
          (List.equal Int.equal ids again && Writer.last_id w = last);
        Justify.wipe_level ctx 2;
        check "m11t5 memo: the wipe retired every one"
          (List.for_all (fun id -> not (Writer.is_live w id)) ids);
        let after = List.map (Justify.emit ctx) es in
        check "m11t5 memo: after the wipe each is derived afresh"
          (List.for_all (fun id -> id > last) after
          && List.length (List.sort_uniq Int.compare after) = 40);
        Writer.delete_many w after)
  in
  expect_ok "m11t5 memo: no exception" r

(* M11-complexity-T12 (D-0166). Three structures changed representation and none of
   them may change what they answer: the memo is a chained hash that grows (past 2 048
   entries), the writer lists a level's ids as runs of consecutive ids, and the claim
   index keys a clause by a packed array over interned names. 5 000 derivations over
   four interleaved levels, a run at one level broken by an interlude at another, and
   clauses that differ only by kind, sign, name or order. *)
let test_representations_m11t12 () =
  let _, r =
    emitted (fun w ->
        let _, ctx, cx, cy = build_two_ctx w in
        let comb i =
          Explanation.combine
            [
              Explanation.Term (1 + (i mod 7), Explanation.model_row cx);
              Explanation.Term (1, Explanation.model_row cy);
            ]
            1
        in
        let n = 5000 in
        let es = Array.init n comb in
        let lvl i = 1 + (i mod 4) in
        let ids =
          Array.mapi
            (fun i e ->
              Writer.set_level w (lvl i);
              Justify.emit ctx e)
            es
        in
        check "m11t12 memo: 5000 values, 5000 ids, each remembered on its node"
          (List.length (List.sort_uniq Int.compare (Array.to_list ids)) = n
          && Array.for_all2
               (fun e id -> Justify.For_tests.remembered ctx e = Some id)
               es ids);
        Writer.set_level w 4;
        let last = Writer.last_id w in
        let again = Array.map (Justify.emit ctx) es in
        check "m11t12 memo: each found again by identity after the table grew"
          (again = ids && Writer.last_id w = last);
        (* A run at level 2 broken by an interlude at level 1, then resumed. *)
        Writer.set_level w 2;
        let r1 = List.init 3 (fun i -> Justify.emit ctx (comb (n + i))) in
        Writer.set_level w 1;
        let inter_e = comb (n + 3) in
        let inter = Justify.emit ctx inter_e in
        Writer.set_level w 2;
        let r2 = List.init 3 (fun i -> Justify.emit ctx (comb (n + 4 + i))) in
        Writer.set_level w 4;
        Justify.wipe_level ctx 2;
        let live_at l = List.for_all (fun id -> Writer.is_live w id) l in
        let dead l = List.for_all (fun id -> not (Writer.is_live w id)) l in
        let at_or_above k = List.filteri (fun i _ -> lvl i >= k) (Array.to_list ids) in
        let below k = List.filteri (fun i _ -> lvl i < k) (Array.to_list ids) in
        check "m11t12 writer: the wipe of level 2 retires levels 2..4 and nothing else"
          (dead (at_or_above 2)
          && dead r1 && dead r2
          && live_at (below 2)
          && live_at [ inter ]);
        check "m11t12 memo: after the wipe exactly the level-1 nodes answer"
          (Array.for_all
             (fun ok -> ok)
             (Array.mapi
                (fun i e -> Justify.For_tests.remembered ctx e <> None = (lvl i = 1))
                es)
          && Justify.For_tests.remembered ctx inter_e = Some inter);
        Writer.set_level w 1;
        let last = Writer.last_id w in
        let back = Array.map (Justify.emit ctx) es in
        check "m11t12 memo: a level-1 entry answers, a wiped one is derived afresh"
          (Array.for_all2
             (fun (i, a) b -> if lvl i = 1 then a = b else b > last)
             (Array.mapi (fun i a -> (i, a)) ids)
             back);
        (* The claim index: kind, sign, name and order. *)
        Writer.set_level w 1;
        let cl ls = Justify.emit ctx (Explanation.clause ls) in
        let a = cl [ Lit.ge "x" 1; Lit.ge "y" 2 ] in
        let b = cl [ Lit.ge "y" 2; Lit.ge "x" 1 ] in
        let c = cl [ Lit.negate (Lit.ge "x" 1); Lit.ge "y" 2 ] in
        let d = cl [ Lit.ge "x" 2; Lit.ge "y" 1 ] in
        let e = cl [ Lit.ge "y" 1; Lit.ge "x" 2 ] in
        check "m11t12 claims: one set in two orders is one line" (a = b && d = e);
        check "m11t12 claims: a sign or a swapped name is another clause"
          (c <> a && d <> a && c <> d);
        check "m11t12 claims: the index answers the set it holds"
          (Justify.For_tests.defining_line ctx [ Lit.ge "y" 2; Lit.ge "x" 1 ] = Some a
          && Justify.For_tests.defining_line ctx [ Lit.ge "x" 1 ] = None);
        Writer.set_level w 2;
        Justify.wipe_level ctx 1;
        Writer.set_level w 0;
        check "m11t12 claims: the wipe empties the index"
          (Justify.For_tests.defining_line ctx [ Lit.ge "x" 1; Lit.ge "y" 2 ] = None);
        Writer.delete_many w (Writer.live_ids w))
  in
  expect_ok "m11t12 representations: no exception" r

(* M11-complexity-T13 (D-0168). RELEASING a written thunk: once [Justify.emit] has written
   a thunk's derivation, the thunk keeps the line (id, level) and drops its tree, and the
   memo cells that emission made are taken out. Every later reader is driven here:

   - the line answers a second [emit] and a citing parent, with nothing written and
     nothing forced again;
   - [Pb_analysis.cited_ids] and [Explanation.For_tests.lits] force it again and read the same
     derivation as a fresh copy of it;
   - another [ctx] on the same writer does not cite this one's line;
   - after the wipe of the line's level the thunk is forced again and written again, the
     same lines as the first time, ids aside, and a line at a level below the wipe still
     answers;
   - a thunk nested in another's tree, and a tree large enough to grow the memo while it
     is written, leave the memo exactly as it was before;
   - a node the closure CAPTURED keeps its cell, and a closure that gives two different
     derivations is not released at all. *)
let test_release_m11t13 () =
  let first = ref 0 and rewritten = ref 0 in
  let text, r =
    emitted (fun w ->
        let e, ctx, cx, cy = build_two_ctx w in
        let tree () =
          Explanation.combine
            [
              Explanation.Term
                ( 1,
                  Explanation.combine
                    [
                      Explanation.Term (1, Explanation.model_row cx);
                      Explanation.Term (1, Explanation.model_row cy);
                    ]
                    1 );
              Explanation.Term (2, Explanation.model_row cy);
            ]
            2
        in
        let thunk_of = function
          | Explanation.Deferred th -> th
          | _ -> failwith "not a thunk"
        in
        (* M11-complexity-T15: what the thunk's forcing built, watched weakly, so that the
           test can see the tree become collectable once the thunk is released *)
        let watch = Weak.create 2 in
        let t =
          Explanation.deferred (fun () ->
              let x = tree () in
              Weak.set watch 0 (Some x);
              x)
        in
        let th = thunk_of t in
        Writer.set_level w 2;
        let last0 = Writer.last_id w in
        let id = Justify.emit ctx t in
        first := id;
        check "m11t13: the thunk's derivation is two lines" (Writer.last_id w = last0 + 2);
        check "m11t13: the thunk records its line and level"
          (match Explanation.line_of th with
          | Explanation.Line { cid; level; _ } -> cid = id && level = 2
          | Explanation.No_line -> false);
        check "m11t13: the tree is dropped (kept under BAGUETTE_DEBUG)"
          (Baguette_core.Debug.enabled || not (Explanation.For_tests.is_forced t));
        Gc.full_major ();
        check "m11t13/t15: nothing holds the written tree (kept under BAGUETTE_DEBUG)"
          (Baguette_core.Debug.enabled || Weak.get watch 0 = None);
        let reforced0 = Counters.c.reforced in
        let last1 = Writer.last_id w in
        check "m11t13: the line answers a second emit, nothing written"
          (Justify.emit ctx t = id && Writer.last_id w = last1);
        let parent =
          Explanation.combine
            [ Explanation.Term (1, t); Explanation.Term (1, Explanation.model_row cx) ]
            1
        in
        let _ = Justify.emit ctx parent in
        check "m11t13: a citing parent writes its own line only"
          (Writer.last_id w = last1 + 1);
        check "m11t13: neither forced the thunk again" (Counters.c.reforced = reforced0);
        let fresh = Explanation.deferred tree in
        check "m11t13: cited_ids of the released thunk = of a fresh copy"
          (Baguette_core.Pb_analysis.cited_ids t
          = Baguette_core.Pb_analysis.cited_ids fresh);
        check "m11t13: lits of the released thunk = of a fresh copy"
          (Explanation.For_tests.lits t = Explanation.For_tests.lits fresh);
        check "m11t13: both readers forced it again, once each"
          (Counters.c.reforced = reforced0 + 2);
        check "m11t13: a reader does not keep the tree"
          (Baguette_core.Debug.enabled || not (Explanation.For_tests.is_forced t));
        Writer.set_level w 1;
        let low = Explanation.deferred tree in
        let id_low = Justify.emit ctx low in
        Writer.set_level w 3;
        Justify.wipe_level ctx 2;
        Writer.set_level w 2;
        let last2 = Writer.last_id w in
        let again0 = Counters.c.reforced_emit in
        let id3 = Justify.emit ctx t in
        rewritten := id3;
        check
          "m11t13: after the wipe of its level the thunk is forced again and written \
           again, two lines"
          (id3 > last2
          && Writer.last_id w = last2 + 2
          && Counters.c.reforced_emit = again0 + 1);
        check "m11t13: ... once: the new line answers"
          (Justify.emit ctx t = id3 && Writer.last_id w = last2 + 2);
        check "m11t13: a line below the wipe still answers"
          (Justify.emit ctx low = id_low && Writer.last_id w = last2 + 2);
        let other = Justify.create ~writer:w ~encoding:e in
        check "m11t13: another ctx does not cite this ctx's line"
          (Justify.emit other t > last2 + 2);
        (* Nesting and growth: a thunk whose tree cites an unwritten thunk, and a tree of
           3000 inner Combines (the memo starts at 1024 slots and grows at 2048 cells). *)
        Writer.set_level w 2;
        let inner = Explanation.deferred tree in
        let rec chain k acc =
          if k = 0 then acc
          else
            chain (k - 1)
              (Explanation.combine
                 [
                   Explanation.Term (1, acc);
                   Explanation.Term (1, Explanation.model_row cx);
                 ]
                 1)
        in
        let outer =
          Explanation.deferred (fun () ->
              Explanation.combine
                [
                  Explanation.Term
                    ( 1,
                      let c = chain 3000 inner in
                      Weak.set watch 1 (Some c);
                      c );
                  Explanation.Term (1, inner);
                ]
                1)
        in
        let id_outer = Justify.emit ctx outer in
        Gc.full_major ();
        check "m11t13/t15: nested and long, nothing holds the chain once written"
          (Baguette_core.Debug.enabled || Weak.get watch 1 = None);
        check "m11t13: the nested thunk was released with its own line"
          (Justify.emit ctx inner < id_outer
          && (Baguette_core.Debug.enabled || not (Explanation.For_tests.is_forced inner))
          );
        (* A CAPTURED node: the closure returns a tree holding [x], a value it did not
           build and which is held, and written, elsewhere. Its cell is made inside the
           thunk's emission and must stay, so that its holder still finds it. *)
        let x =
          Explanation.combine
            [
              Explanation.Term (1, Explanation.model_row cx);
              Explanation.Term (3, Explanation.model_row cy);
            ]
            1
        in
        let tx =
          Explanation.deferred (fun () ->
              Explanation.combine
                [ Explanation.term 1 x; Explanation.term 2 (Explanation.model_row cy) ]
                2)
        in
        let id_tx = Justify.emit ctx tx in
        let last3 = Writer.last_id w in
        check "m11t13: a captured node keeps its line, its holder finds it"
          (Justify.emit ctx x = id_tx - 1
          && Writer.last_id w = last3
          && Justify.For_tests.remembered ctx x = Some (id_tx - 1));
        (* Until M11-complexity-T15 a closure that did not give the same derivation twice
           was not released (the second forcing that told captured nodes from built ones
           saw it). There is no second forcing now outside BAGUETTE_DEBUG, which refuses
           such a closure (I-X6); the test of that refusal is the debug run's. *)
        Writer.set_level w 3;
        Justify.wipe_level ctx 1;
        Writer.set_level w 0;
        Writer.delete_many w (Writer.live_ids w))
  in
  expect_ok "m11t13 release: no exception" r;
  (* The re-written derivation is the first one's text: its two `pol` lines, the label
     dropped and the inner line's id named by its role. *)
  let lines = String.split_on_char '\n' text in
  let labelled k =
    let tag = Printf.sprintf "@c%d " k in
    let n = String.length tag in
    match
      List.find_opt (fun l -> String.length l > n && String.sub l 0 n = tag) lines
    with
    | Some l -> String.sub l n (String.length l - n)
    | None -> "(missing @c" ^ string_of_int k ^ ")"
  in
  let role inner l =
    String.concat " "
      (List.map
         (fun tok -> if tok = Printf.sprintf "@c%d" inner then "@inner" else tok)
         (String.split_on_char ' ' l))
  in
  let derivation top = (labelled (top - 1), role (top - 1) (labelled top)) in
  check_eq "m11t13: the derivation written again is the first one, ids aside"
    ~expected:(fst (derivation !first) ^ " | " ^ snd (derivation !first))
    ~got:(fst (derivation !rewritten) ^ " | " ^ snd (derivation !rewritten))

(* M11-complexity-T10 (D-0158), restated for M11-complexity-T15 (D-0172), which replaced
   share mode by hash-consing. The two modes over the same scene: a derivation REBUILT at
   each of three levels, as D-0149's propagator rebuilt its [Combine] (one physical copy
   per level), plus a thunk of the same derivation.

   Off (BAGUETTE_HASHCONS=0, [Explanation.set_hashcons false]): every copy is its own value
   and its own line, the proof main wrote before D-0172.
   On (the default): a copy built AFTER the first was written IS the written node and cites
   its line while that line is at or below the writer's level; a copy built BEFORE the first
   was written is a value of its own and writes its own line (share mode found that line
   by rendering; hash-consing does not); a thunk of the same derivation built after cites
   the line and is forced only to be written; after the wipe of the line's level the next
   copy is derived afresh; a copy asked for BELOW the line's level (through [with_level])
   gets its own line. *)
let test_hashcons_m11t15 () =
  let saved = !Explanation.hashcons in
  let run hc =
    Explanation.set_hashcons hc;
    let _, r =
      emitted (fun w ->
          let e, _, cx, cy = build_two_ctx w in
          let ctx = Justify.create ~writer:w ~encoding:e in
          (* every node built, outer and inner, so that the test can ask which of them
             remembers a line *)
          let built = ref [] in
          let copy () =
            let inner =
              Explanation.combine
                [
                  Explanation.Term (1, Explanation.model_row cx);
                  Explanation.Term (1, Explanation.model_row cy);
                ]
                1
            in
            let outer =
              Explanation.combine
                [
                  Explanation.Term (1, inner);
                  Explanation.Term (2, Explanation.model_row cy);
                ]
                2
            in
            built := outer :: inner :: !built;
            outer
          in
          let answering () =
            List.length
              (List.filter (fun n -> Justify.For_tests.remembered ctx n <> None) !built)
          in
          let c2 = copy () in
          Writer.set_level w 1;
          let first = copy () in
          let id1 = Justify.emit ctx first in
          Writer.set_level w 2;
          let id2 = Justify.emit ctx c2 in
          Writer.set_level w 3;
          let third = copy () in
          let id3 = Justify.emit ctx third in
          let n = answering () in
          (* Wipe levels 2 and up: the first line is at level 1. *)
          Justify.wipe_level ctx 2;
          Writer.set_level w 1;
          let n_after_wipe = answering () in
          let last = Writer.last_id w in
          let id2b = Justify.emit ctx c2 in
          let c2_minted = Writer.last_id w > last in
          Writer.set_level w 3;
          let calls = ref 0 in
          let d =
            Explanation.deferred (fun () ->
                incr calls;
                copy ())
          in
          let last = Writer.last_id w in
          let id_d = Justify.emit ctx d in
          let d_minted = Writer.last_id w > last in
          let id_d_again = Justify.emit ctx d in
          Justify.wipe_level ctx 1;
          Writer.set_level w 2;
          let id_after = Justify.emit ctx (copy ()) in
          (* A copy asked for at level 1 while the line is at level 2. *)
          let id_low = Justify.with_level ctx 1 (fun () -> Justify.emit ctx (copy ())) in
          let live_low = Writer.is_live w id_low in
          Justify.wipe_level ctx 1;
          ( [ id1; id2; id3 ],
            (n, third == first),
            (n_after_wipe, id2b, c2_minted),
            (id_d, d_minted, id_d_again, !calls = release_runs d),
            (id_after, id_low, live_low) ))
    in
    Explanation.set_hashcons saved;
    r
  in
  (match run false with
  | Ok
      ( [ id1; id2; id3 ],
        (n, same),
        (n_after, _, c2_minted),
        (_, d_minted, _, calls_ok),
        _ ) ->
      check "m11t15 hash-consing OFF: three rebuilt copies, three lines"
        (List.length (List.sort_uniq Int.compare [ id1; id2; id3 ]) = 3 && not same);
      check
        "m11t15 hash-consing OFF: six nodes remember a line (each copy and its inner \
         Combine)"
        (n = 6);
      check
        "m11t15 hash-consing OFF: a wipe of level 2 drops the copies made at 2 and 3, \
         which are derived again"
        (n_after = 2 && c2_minted);
      check "m11t15 hash-consing OFF: a thunk of the same derivation mints its own line"
        d_minted;
      check "m11t15 hash-consing OFF: the thunk ran to be written (and checked), no more"
        calls_ok
  | Ok _ -> check "m11t15 hash-consing OFF: the scene ran" false
  | Error e ->
      incr failures;
      Printf.printf "FAIL m11t15 hash-consing OFF (raised %s)\n" (Printexc.to_string e));
  match run true with
  | Ok
      ( [ id1; id2; id3 ],
        (_, same),
        (_, id2b, c2_minted),
        (id_d, d_minted, id_d_again, calls_ok),
        (id_after, id_low, live_low) ) ->
      check
        "m11t15 hash-consing ON: a copy built after the first was written IS that node, \
         one line"
        (same && id3 = id1);
      check
        "m11t15 hash-consing ON: a copy built before the first was written writes its \
         own line, and again after its level is wiped"
        (id2 <> id1 && id2b <> id1 && c2_minted);
      check "m11t15 hash-consing ON: a thunk of the same derivation cites the line"
        (id_d = id1 && (not d_minted) && id_d_again = id1);
      check
        "m11t15 hash-consing ON: the thunk ran to be written (and checked), never by a \
         lookup"
        calls_ok;
      check "m11t15 hash-consing ON: after the wipe of the line's level, derived afresh"
        (id_after > id1);
      check
        "m11t15 hash-consing ON: a copy asked for below the line's level gets its own \
         line"
        (id_low > id_after && live_low)
  | Ok _ -> check "m11t15 hash-consing ON: the scene ran" false
  | Error e ->
      incr failures;
      Printf.printf "FAIL m11t15 hash-consing ON (raised %s)\n" (Printexc.to_string e)

(* M11-complexity-T15 (D-0172): what hash-consing holds. The table keeps a WRITTEN node
   alive until the level of its line is wiped (that is how a later build finds it), and
   lets it go with the wipe. Without hash-consing nothing holds it once written, which
   [test_release_m11t13] checks. *)
let test_hashcons_holds_m11t15 () =
  with_hashcons true (fun () ->
      let _, r =
        emitted (fun w ->
            let _, ctx, cx, cy = build_two_ctx w in
            let watch = Weak.create 1 in
            let write () =
              let x =
                Explanation.combine
                  [
                    Explanation.Term (3, Explanation.model_row cx);
                    Explanation.Term (5, Explanation.model_row cy);
                  ]
                  1
              in
              Weak.set watch 0 (Some x);
              ignore (Justify.emit ctx x : Writer.cid)
            in
            Writer.set_level w 2;
            write ();
            Gc.full_major ();
            check "m11t15 hash-consing ON: a written node is held while its line lives"
              (Weak.get watch 0 <> None);
            Writer.set_level w 3;
            Justify.wipe_level ctx 2;
            Gc.full_major ();
            check "m11t15 hash-consing ON: the wipe of its level lets it go"
              (Weak.get watch 0 = None);
            Writer.set_level w 0;
            Writer.delete_many w (Writer.live_ids w))
      in
      expect_ok "m11t15 holds: no exception" r)

(* The same scene end to end, hash-consing ON (the default since D-0172), through 3.0.2:
   the copies at levels 2 and 3 cite the level-1 line, and a [Cut] at level 3 of two more
   rebuilt copies cites it twice.
   Every cited id must be live when it is cited, and the model is satisfiable (D-0053: a
   contradictory database would make the check vacuous). *)
let build_share_proof dir =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:3;
  Encoding.declare_int e "y" ~lo:0 ~hi:3;
  let cx = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 2) ] 1) in
  let cy = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "y" 1) ] 1) in
  let opb = Filename.concat dir "share.opb" in
  let pbp = Filename.concat dir "share.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x >= 2; y >= 1" ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let copy () =
    Explanation.combine
      [
        Explanation.Term (1, Explanation.model_row cx);
        Explanation.Term (2, Explanation.model_row cy);
      ]
      1
  in
  Writer.set_level w 1;
  ignore (Justify.emit ctx (copy ()) : Writer.cid);
  Writer.set_level w 2;
  ignore (Justify.emit ctx (copy ()) : Writer.cid);
  Writer.set_level w 3;
  ignore
    (Justify.emit ctx (Explanation.For_tests.cut (copy ()) (copy ()) 1 2) : Writer.cid);
  Justify.wipe_level ctx 1;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x", 2); ("y", 1) ]));
  close_out oc;
  (opb, pbp)

(* M11-complexity-T5 (D-0145, D-0140 J2): the claim index hashes eight literals of the
   key and its length, where the polymorphic hash read about three. Clauses that agree on
   their first literals and differ further on each keep their own line, and each is
   found again, in whatever order its literals come. *)
let test_index_long_keys_m11t5 () =
  let _, r =
    emitted (fun w ->
        let e = Encoding.create () in
        List.iter
          (fun x -> Encoding.declare_int e x ~lo:0 ~hi:9)
          [ "a"; "b"; "c"; "d"; "z" ];
        Encoding.start_proof e w;
        let ctx = Justify.create ~writer:w ~encoding:e in
        let prefix = [ Lit.ge "a" 1; Lit.ge "b" 1; Lit.ge "c" 1; Lit.ge "d" 1 ] in
        let clause v = prefix @ [ Lit.ge "z" v ] in
        let ids =
          List.init 9 (fun v ->
              Justify.For_tests.emit_rup_clause ctx ~origin:"t" (clause (v + 1)))
        in
        let last = Writer.last_id w in
        let found =
          List.init 9 (fun v ->
              Justify.emit ctx (Explanation.clause (List.rev (clause (v + 1)))))
        in
        check
          "m11t5 index: nine clauses sharing four literals, each found as its own line"
          (List.equal Int.equal ids found && Writer.last_id w = last);
        Writer.delete_many w ids)
  in
  expect_ok "m11t5 index: no exception" r

(* M21-memory-T3 (D-0223): a model row's citation is one shared block per id, and nothing
   that reads a derivation can tell. Checked: [term 1 (model_row id)] is physically one
   value however often it is built, [model_row id] is the one inside it, an id handed out
   after [Justify.create], an id above the cap and a coefficient other than 1 are built
   fresh, and a derivation of shared
   citations writes exactly the lines of the same derivation spelled with fresh blocks.
   The bytes are compared with hash-consing on and off. *)
let test_intern_m21t3 () =
  (* what [Justify.create] does with a writer that has handed out ids up to 100 *)
  Explanation.intern_up_to 100;
  let shared = Explanation.term 1 (Explanation.model_row 7) in
  check "m21t3 intern: [term 1 (model_row id)] is one block per id"
    (shared == Explanation.term 1 (Explanation.model_row 7));
  check "m21t3 intern: [model_row id] is the one it cites"
    (match shared with
    | Explanation.Term (1, m) -> m == Explanation.model_row 7
    | _ -> false);
  check "m21t3 intern: another coefficient is built fresh"
    (Explanation.term 2 (Explanation.model_row 7)
    != Explanation.term 2 (Explanation.model_row 7));
  let late = !Explanation.For_tests.intern_below + 3 in
  check "m21t3 intern: an id the writer had not handed out at [create] is built fresh"
    (Explanation.term 1 (Explanation.model_row late)
    != Explanation.term 1 (Explanation.model_row late));
  let big = Explanation.For_tests.intern_cap + 5 in
  check "m21t3 intern: an id above the cap is built fresh, and is the same citation"
    (match Explanation.term 1 (Explanation.model_row big) with
    | Explanation.Term (1, Explanation.Model_row i) -> i = big
    | _ -> false);
  let derivation ~fresh cx cy =
    let row id =
      if fresh then Explanation.Term (1, Explanation.For_tests.fresh_model_row id)
      else Explanation.term 1 (Explanation.model_row id)
    in
    Explanation.combine
      [
        Explanation.term 1 (Explanation.combine [ row cx; row cy ] 1);
        row cy;
        row cx;
        Explanation.term 2 (Explanation.model_row cy);
      ]
      2
  in
  let write ~fresh =
    emitted (fun w ->
        let _, ctx, cx, cy = build_two_ctx w in
        Writer.set_level w 1;
        let a = Justify.emit ctx (derivation ~fresh cx cy) in
        let b = Justify.emit ctx (derivation ~fresh cx cy) in
        ignore (a, b);
        Writer.set_level w 2;
        Justify.wipe_level ctx 1)
  in
  let fresh_text, rf = write ~fresh:true in
  let shared_text, rs = write ~fresh:false in
  expect_ok "m21t3 intern: fresh citations written" rf;
  expect_ok "m21t3 intern: shared citations written" rs;
  check_eq "m21t3 intern: shared citations write the fresh blocks' lines"
    ~expected:fresh_text ~got:shared_text

(* D-0277 (M21-memory-T3): what a written node keeps is stored smaller, and the bytes
   are the same. (1) a citation of a node at coefficient 1 is one block; (2) a written
   clause's literals and a written [Weaken]'s pairs are the pool's; (3) the proof a
   derivation writes is the same whether its citations are shared blocks or fresh ones;
   (4) [Explanation.forget] drops a flat, never-written tree and nothing else. The rules
   (1) and (2) apply once the table holds [Explanation.For_tests.share_from] nodes, so this test runs
   with it at 0; [test_share_threshold_d0277] checks the default. *)
let with_share_from n f =
  let saved = !Explanation.For_tests.share_from in
  Explanation.For_tests.share_from := n;
  Fun.protect ~finally:(fun () -> Explanation.For_tests.share_from := saved) f

let test_share_threshold_d0277 () =
  let c = Explanation.clause [ Lit.ge "x" 2 ] in
  check "d0277: below the threshold a node's citation is built fresh"
    (Explanation.term 1 c != Explanation.term 1 c);
  check "d0277: and is the same citation"
    (match (Explanation.term 1 c, Explanation.term 1 c) with
    | Explanation.Term (1, a), Explanation.Term (1, b) -> a == c && b == c
    | _ -> false)

let test_shared_d0277 () =
  let lit_x2 () = Lit.ge "x" 2 and lit_y1 () = Lit.ge "y" 1 in
  let c = Explanation.clause [ lit_x2 () ] in
  check "d0277: [term 1 node] is one block per node"
    (Explanation.term 1 c == Explanation.term 1 c);
  check "d0277: the shared block cites that node"
    (match Explanation.term 1 c with Explanation.Term (1, e) -> e == c | _ -> false);
  check "d0277: another coefficient is built fresh"
    (Explanation.term 2 c != Explanation.term 2 c);
  let derivation ~fresh cx cy =
    let inner = Explanation.clause [ lit_x2 (); lit_y1 () ] in
    let cite e = if fresh then Explanation.Term (1, e) else Explanation.term 1 e in
    Explanation.combine
      [
        cite inner;
        Explanation.term 1 (Explanation.model_row cx);
        cite inner;
        Explanation.weaken [ (1, lit_y1 ()) ];
        Explanation.term 1 (Explanation.model_row cy);
      ]
      1
  in
  let write ~fresh =
    emitted (fun w ->
        let _, ctx, cx, cy = build_two_ctx w in
        Writer.set_level w 1;
        ignore (Justify.emit ctx (derivation ~fresh cx cy) : Writer.cid);
        ignore (Justify.emit ctx (derivation ~fresh cx cy) : Writer.cid);
        Writer.set_level w 2;
        Justify.wipe_level ctx 1)
  in
  let fresh_text, rf = write ~fresh:true in
  let shared_text, rs = write ~fresh:false in
  expect_ok "d0277: fresh citations written" rf;
  expect_ok "d0277: shared citations written" rs;
  check_eq "d0277: shared citations write the fresh blocks' lines" ~expected:fresh_text
    ~got:shared_text;
  let _, r =
    emitted (fun w ->
        let _, ctx, cx, _ = build_two_ctx w in
        Writer.set_level w 1;
        let a = Explanation.clause [ lit_x2 () ] in
        let b = Explanation.clause [ lit_y1 (); lit_x2 () ] in
        ignore (Justify.emit ctx a : Writer.cid);
        ignore (Justify.emit ctx b : Writer.cid);
        check "d0277: two written clauses hold one literal of one content"
          (match (a, b) with
          | ( Explanation.Clause { lits = [ p ]; _ },
              Explanation.Clause { lits = [ _; q ]; _ } ) ->
              p == q && Lit.equal p (lit_x2 ())
          | _ -> false);
        let weak () =
          Explanation.combine
            [
              Explanation.term 1 (Explanation.model_row cx);
              Explanation.weaken [ (1, lit_y1 ()) ];
            ]
            1
        in
        let wa = weak () in
        ignore (Justify.emit ctx wa : Writer.cid);
        let wb =
          Explanation.combine
            [
              Explanation.term 1 (Explanation.model_row cx);
              Explanation.weaken [ (2, lit_x2 ()); (1, lit_y1 ()) ];
            ]
            2
        in
        ignore (Justify.emit ctx wb : Writer.cid);
        let pair_of = function
          | Explanation.Combine _ as c -> (
              match Explanation.summands_list c with
              | [ _; Explanation.Weaken ps ] -> List.find_opt (fun (k, _) -> k = 1) ps
              | _ -> None)
          | _ -> None
        in
        check "d0277: two written Weakens hold one pair of one content"
          (match (pair_of wa, pair_of wb) with Some p, Some q -> p == q | _ -> false);
        check "d0277: a pooled clause is still found by a rebuild of its content"
          (Explanation.clause [ lit_x2 () ] == a);
        Writer.set_level w 2;
        Justify.wipe_level ctx 1;
        Writer.set_level w 0;
        Writer.delete_many w (Writer.live_ids w))
  in
  expect_ok "d0277: pooled nodes written" r;
  let lt () =
    Explanation.linear_term ~coeff:1 ~name:"x" ~decl_lo:0 ~decl_hi:3 ~value:2 []
  in
  let flat = Explanation.deferred (fun () -> Explanation.combine [ lt (); lt () ] 1) in
  ignore (Explanation.force flat : Explanation.t);
  Explanation.forget flat;
  check "d0277: forget drops a flat never-written tree"
    (not (Explanation.For_tests.is_forced flat));
  check "d0277: a forgotten thunk forces again to the same derivation"
    (Explanation.same_derivation (Explanation.force flat)
       (Explanation.combine [ lt (); lt () ] 1));
  let nested =
    Explanation.deferred (fun () -> Explanation.combine [ Explanation.term 1 c; lt () ] 1)
  in
  ignore (Explanation.force nested : Explanation.t);
  Explanation.forget nested;
  check "d0277: forget keeps a tree with a node below its head"
    (Explanation.For_tests.is_forced nested)

(* D-0384: the claim key's sort. Its long path packs each pair into one int and sorts the
   ints; it must give exactly the comparison sort's array (pairs ascending by word, then by
   value, as signed integers), and fall back to it when a pair does not fit 30 + 32 bits. *)
let test_d0384_sort_pairs_is_the_reference () =
  let rng = Random.State.make [| 384 |] in
  let reference a =
    let n = Array.length a / 2 in
    let l = List.init n (fun i -> (a.(2 * i), a.((2 * i) + 1))) in
    let l = List.sort compare l in
    let r = Array.make (2 * n) 0 in
    List.iteri
      (fun i (w, v) ->
        r.(2 * i) <- w;
        r.((2 * i) + 1) <- v)
      l;
    r
  in
  let bad = ref 0 and runs = ref 0 in
  let words = [| 0; 1; 7; 8; 1000; (1 lsl 30) - 1; 1 lsl 30; (1 lsl 40) + 3 |] in
  let values =
    [|
      0;
      1;
      -1;
      5;
      -7;
      1000;
      (1 lsl 31) - 1;
      -(1 lsl 31);
      1 lsl 31;
      -(1 lsl 31) - 1;
      max_int;
      min_int + 1;
    |]
  in
  for n = 0 to 300 do
    for wide = 0 to 2 do
      incr runs;
      let a = Array.make (2 * n) 0 in
      for i = 0 to n - 1 do
        (* a few words and values only, so repeats and runs of one word are common; [wide]
           1 draws from the edges of the packed range, 2 from past it as well *)
        a.(2 * i) <-
          (match wide with
          | 0 -> Random.State.int rng 40
          | 1 -> words.(Random.State.int rng 6)
          | _ -> words.(Random.State.int rng (Array.length words)));
        a.((2 * i) + 1) <-
          (match wide with
          | 0 -> Random.State.int rng 60 - 30
          | 1 -> values.(Random.State.int rng 8)
          | _ -> values.(Random.State.int rng (Array.length values)))
      done;
      let expected = reference a in
      Justify.sort_pairs a;
      if a <> expected then incr bad
    done
  done;
  check
    (Printf.sprintf
       "D-0384: sort_pairs equals the reference sort on %d arrays (%d differ)" !runs !bad)
    (!bad = 0)

(* D-0390, BAGUETTE_CITES=read: a [Linear] row with a term on the bits encoding snapshots its
   terms without their cited derivations, because the bits arm that renders every pruning of
   such a row never reads them. The claim to hold: the same answer and the SAME PROOF BYTES with
   the switch off and on (the bits arm reads a term's literal and width only, and memoises no
   node), veripb accepting both, and the switch actually skipping the lists (the snapshot count).

   The model: three element results over constant arrays, so each is held on the ORDER encoding
   with holes between its values (x1, x2 in {0, 8}, x3 in {0, 4, 8}), summed into [obj], which is
   on the BITS encoding, and [obj] in 9..11, which no sum of their values reaches. Every pruning
   of the sum row settles a bound over holes, so its order terms' cited lists hold the holes'
   removal derivations: what the switch leaves out. The off run is taken again after the on run,
   so a switch left on would show. *)
let d0390_source =
  {|
var 1..2: i1;
var 1..2: i2;
var 1..3: i3;
var 0..8: x1;
var 0..8: x2;
var 0..8: x3;
var 0..30: obj :: output_var;
constraint array_int_element(i1, [0, 8], x1);
constraint array_int_element(i2, [8, 0], x2);
constraint array_int_element(i3, [0, 4, 8], x3);
constraint int_lin_eq([1, -1, -1, -1], [obj, x1, x2, x3], 0);
constraint int_le(9, obj);
constraint int_le(obj, 11);
solve satisfy;
|}

let solve_cites ~on dir =
  let module F = Baguette_flatzinc in
  let tag = "D-0390 BAGUETTE_CITES" in
  let opb = Filename.concat dir (if on then "cites_on.opb" else "cites_off.opb") in
  let pbp = Filename.concat dir (if on then "cites_on.pbp" else "cites_off.pbp") in
  let saved = !Linear.cites_read_only in
  Linear.cites_read_only := on;
  Fun.protect
    ~finally:(fun () -> Linear.cites_read_only := saved)
    (fun () ->
      let m = F.Builder.of_string ~file:"d0390_cites" d0390_source in
      let comp = F.Compile.compile m in
      let encoding = comp.F.Compile.encoding in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ tag ] encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer = Writer.create ~audit:true oc in
      Encoding.start_proof encoding writer;
      let ctx = Justify.create ~writer ~encoding in
      let trace = Baguette_core.Trace.create ~history:true () in
      let before = !Linear.uncited_snapshots in
      let outcome =
        Baguette_core.Search.solve ~engine:comp.F.Compile.engine
          ~store:comp.F.Compile.store ~ctx
          ~check:(fun _ -> true)
          ~trace ()
      in
      close_out oc;
      let ic = open_in_bin pbp in
      let proof = really_input_string ic (in_channel_length ic) in
      close_in ic;
      (outcome, proof, !Linear.uncited_snapshots - before, opb, pbp))

let test_d0390_cites () =
  let tag = "D-0390 BAGUETTE_CITES" in
  let dir = Filename.temp_file "baguette_cites" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let o_off, p_off, n_off, _, _ = solve_cites ~on:false dir in
  let o_on, p_on, n_on, _, _ = solve_cites ~on:true dir in
  let o_off2, p_off2, n_off2, _, _ = solve_cites ~on:false dir in
  check (tag ^ ": UNSAT with the switch off") (o_off = Baguette_core.Search.Unsat);
  check (tag ^ ": UNSAT with the switch on") (o_on = Baguette_core.Search.Unsat);
  check (tag ^ ": UNSAT off again") (o_off2 = Baguette_core.Search.Unsat);
  check
    (Printf.sprintf "%s: off, every snapshot carries its cited derivations (%d without)"
       tag n_off)
    (n_off = 0 && n_off2 = 0);
  check
    (Printf.sprintf "%s: on, the sum row's snapshots leave them out (%d without)" tag n_on)
    (n_on > 0);
  check
    (tag ^ ": the proof with the switch on is the proof without, byte for byte")
    (String.equal p_off p_on);
  check
    (tag ^ ": off again, the proof is the first off proof byte for byte")
    (String.equal p_off p_off2);
  List.iter
    (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ())
    [ "cites_on.opb"; "cites_on.pbp"; "cites_off.opb"; "cites_off.pbp" ];
  (try Sys.rmdir dir with _ -> ());
  run_veripb ~name:(tag ^ ": the proof with the switch on, end to end") ~build:(fun d ->
      let _, _, _, opb, pbp = solve_cites ~on:true d in
      (opb, pbp))

let () =
  test_model_row ();
  test_decision_has_no_id ();
  test_emit_rup_clause ();
  test_index_reuses_the_right_line ();
  test_index_is_structural ();
  test_index_ignores_clause_order ();
  test_index_long_keys_m11t5 ();
  test_index_levels ();
  test_wipe_levels_scene ();
  test_defining_lit ();
  test_defining_summand ();
  test_defining_is_data ();
  test_memoisation ();
  test_linear_states_its_own_terms ();
  test_deferred_linear ();
  test_deferred_cut ();
  test_wipe ();
  with_hashcons false test_memo_identity_m11t5;
  test_hashcons_m11t15 ();
  with_hashcons false test_representations_m11t12;
  with_hashcons false test_release_m11t13;
  test_hashcons_holds_m11t15 ();
  with_hashcons false test_intern_m21t3;
  with_hashcons true test_intern_m21t3;
  with_hashcons true (fun () -> with_share_from 0 test_shared_d0277);
  with_hashcons true test_share_threshold_d0277;
  run_veripb ~name:"justify: a Linear explanation, checked end to end"
    ~build:build_linear_proof;
  run_veripb ~name:"justify: a Cut of two Linears, checked end to end"
    ~build:build_cut_proof;
  run_veripb
    ~name:
      "m11t15 hash-consing ON: rebuilt copies citing one line across levels, end to end"
    ~build:build_share_proof;
  run_veripb
    ~name:"justify: a real int_lin_le pruning (one-step bound), checked end to end"
    ~build:build_int_lin_le_ok;
  run_veripb ~name:"justify: a real int_lin_le pruning (two-step bound, the D-0010 chain)"
    ~build:build_int_lin_le_gap;
  run_veripb
    ~name:
      "Defining CONTROL: citing a bound the model does imply (x >= 2) is accepted end to \
       end"
    ~build:(build_defining_proof ~lit:(Lit.ge "x" 2));
  run_veripb_rejects_saying
    ~name:
      "Defining BREAK: citing a bound the model does NOT imply (x >= 3) is refused -- \
       the guard alldiff.ml applies is what keeps this line true"
    ~build:(build_defining_proof ~lit:(Lit.ge "x" 3))
    ~saying:
      "The constraint is not implied by reverse unit propagation (RUP) from core and \
       derived database.";
  test_d0013_conflict ();
  test_conclusion_rejects_a_weakened_pol ();
  test_reduce_pins_both_rules ();
  test_reduce_never_weakens_a_falsified_literal ();
  test_reduce_is_a_no_op_at_divisor_one ();
  test_reduce_declines ();
  test_reduce_preserves_the_conflicting_invariant ();
  test_reduce_property_has_teeth ();
  test_reduction_truncation_is_rejected ();
  test_d0384_sort_pairs_is_the_reference ();
  test_d0390_cites ();
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "\njustify unit tests passed"
