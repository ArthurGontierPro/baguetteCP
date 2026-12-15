(* The integration test: model -> propagators -> engine -> search -> proof -> veripb.

   Owned by the orchestrator, deliberately. Every bug found in M1 so far was invisible
   to the session that wrote the code and to its own green test suite, and showed up
   only when the halves were run together against the real checker. This file is where
   that happens on purpose.

   What it covers that the per-area suites do not:

   1. **Integer variables, not 0/1 flags.** test_engine.ml's search proofs use [0, 1]
      domains, where x = [x >= 1], the order encoding degenerates into clauses, and PB
      unit propagation is as strong as bounds propagation. That is why D-0012 was
      invisible to it. The models here use wide domains, including ones that do not start
      at zero and ones that run negative, so a bound fact is several order-encoding steps
      from its declared bound and the expansion's constant is not zero.

   2. **Coefficients other than 1 and -1.** With unit coefficients a bounds push never
      divides, so the rounding half of int_lin_le (PROOF-FORMAT section 4 promises "one
      division", floor or ceil by sign) is never exercised. Several models below have
      coefficients 2, 3, 4 and negatives, chosen so pushes land on non-integer quotients.

   3. **Model rows built by the real expansion**, from Encoding.add_int_lin_le (M1-T7c),
      not written by hand over [x >= 1] literals.

   4. **The expected answer is computed by brute force**, never asserted by hand. Each
      model is enumerated over its full box and the solver must agree with that. A test
      whose expected answer is hand-written is a test that can be talked into agreeing
      with a bug.

   Several models are UNSAT by parity or divisibility, which bounds reasoning cannot see,
   so the search has to branch rather than being settled at the root.

   Note the asymmetry, recorded in D-0012: a SAT run's proof is accepted almost
   regardless, because `conclusion SAT` checks the assignment against the model rather
   than anything the search derived. Only the UNSAT proofs test the search's reasoning. *)

module Encoding = Baguette_proof.Encoding
module Writer = Baguette_proof.Writer
module Var = Baguette_core.Var
module Domain = Baguette_core.Domain
module Counters = Baguette_core.Counters
module Store = Baguette_core.Store
module Propagator = Baguette_core.Propagator
module Linear = Baguette_core.Linear
module Lin_eq = Baguette_core.Lin_eq
module Engine = Baguette_core.Engine
module Search = Baguette_core.Search
module Justify = Baguette_core.Justify
module Explanation = Baguette_core.Explanation
module Alldiff = Baguette_core.Alldiff

(* M1-T53: the inner heap guard. test_prop.exe is the binary that reached 14.9 GB RSS on
   2026-09-16 and had to be killed by hand, so a guard that covered only test_output and
   test_compile would have missed the one incident it exists to prevent. `ulimit -v` stays
   the outer backstop -- see mem_guard.ml's header for what this cannot see. *)
let () = Mem_guard.install ()

(* D-0201: this suite was written against the ORDER encoding -- its scenes name x_ge_v
   rungs, ladder rows and order-encoding counts -- which stopped being the default when
   D-0199 made it `--bits-above 0`. Pinned before any test runs, so every scene keeps the
   encoding it was measured on; a bits test sets its own W and restores this one. *)
let () =
  Baguette_proof.Encoding.For_tests.update_default (fun c ->
      { c with Baguette_proof.Encoding.bits_above = None })

let failures = ref 0

let check name cond =
  if cond then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n" name)

(* A term is (coefficient, variable index). Turning these into PB rows is Encoding's
   job, not this file's. *)
type cstr = Le of (int * int) list * int | Eq of (int * int) list * int

type model = {
  title : string;
  vars : (string * int * int) array; (* name, lo, hi *)
  cstrs : cstr list;
  needs_search : bool; (* bounds propagation alone cannot settle it *)
}

let models =
  [
    {
      title = "parity, unit coefficients, [0,3]";
      vars = [| ("x1", 0, 3); ("x2", 0, 3); ("x3", 0, 3); ("x4", 0, 3) |];
      cstrs =
        [
          Eq ([ (1, 0); (-1, 1) ], 0);
          Eq ([ (1, 2); (-1, 3) ], 0);
          Eq ([ (1, 0); (1, 1); (1, 2); (1, 3) ], 7);
        ];
      needs_search = true;
    };
    {
      title = "parity, unit coefficients, [0,3], satisfiable";
      vars = [| ("x1", 0, 3); ("x2", 0, 3); ("x3", 0, 3); ("x4", 0, 3) |];
      cstrs =
        [
          Eq ([ (1, 0); (-1, 1) ], 0);
          Eq ([ (1, 2); (-1, 3) ], 0);
          Eq ([ (1, 0); (1, 1); (1, 2); (1, 3) ], 8);
        ];
      needs_search = true;
    };
    {
      title = "divisibility, coefficients 2 and 4, [0,3]";
      vars = [| ("x1", 0, 3); ("x2", 0, 3) |];
      cstrs = [ Eq ([ (2, 0); (4, 1) ], 7) ];
      (* Bounds propagation settles this at the root: the >= row forces x2 >= 1, the <=
         row forces x2 <= 1, and 2*x1 = 3 then has no integer solution. Kept because it
         exercises rounding in both directions with no search at all -- and because its
         proof is rejected too, which shows D-0012 is not only about branching. *)
      needs_search = false;
    };
    {
      title = "mixed signs, negative domain, coefficients 2 and -4";
      vars = [| ("x1", 0, 3); ("x2", -2, 2) |];
      cstrs = [ Eq ([ (2, 0); (-4, 1) ], 3) ];
      (* Also root-refutable: x2 is squeezed to 0 from both sides, leaving 2*x1 = 3. *)
      needs_search = false;
    };
    {
      (* Even left-hand side, odd right-hand side, but with a spread of coefficients and
         enough slack that no bound is contradicted at the root: this one has to branch
         on x2 and refute both children, with divisions in every push. *)
      title = "parity with coefficients 2, 6, 2 -- needs a decision";
      vars = [| ("x1", 0, 3); ("x2", 0, 3); ("x3", 0, 3) |];
      cstrs = [ Eq ([ (2, 0); (6, 1); (2, 2) ], 9) ];
      needs_search = true;
    };
    {
      title = "varied coefficients and offset domains, satisfiable";
      vars = [| ("x1", 1, 4); ("x2", -1, 2); ("x3", -2, 5) |];
      cstrs =
        [
          Eq ([ (3, 0); (-2, 1); (1, 2) ], 4);
          Le ([ (1, 0); (1, 1); (1, 2) ], 6);
          Le ([ (-1, 0); (2, 2) ], 3);
        ];
      needs_search = false;
    };
    {
      title = "common factor 3, right-hand side 5, offset domains";
      vars = [| ("x1", -1, 3); ("x2", 0, 4); ("x3", 2, 6) |];
      cstrs = [ Eq ([ (3, 0); (3, 1); (-3, 2) ], 5) ];
      needs_search = true;
    };
  ]

(* The independent oracle: enumerate the whole box. This is the only thing here that
   says what the answer should be, and the solver is required to agree with it. *)
let evaluate cstrs (assign : int array) =
  let value terms = List.fold_left (fun acc (a, i) -> acc + (a * assign.(i))) 0 terms in
  List.for_all
    (function
      | Le (terms, rhs) -> value terms <= rhs | Eq (terms, rhs) -> value terms = rhs)
    cstrs

let brute_force m =
  let n = Array.length m.vars in
  let assign = Array.make n 0 in
  let found = ref None in
  let rec go i =
    if !found <> None then ()
    else if i = n then (if evaluate m.cstrs assign then found := Some (Array.copy assign))
    else
      let _, lo, hi = m.vars.(i) in
      for v = lo to hi do
        if !found = None then (
          assign.(i) <- v;
          go (i + 1))
      done
  in
  go 0;
  !found

let build_store m =
  Store.create
    ~names:(Array.map (fun (n, _, _) -> n) m.vars)
    ~domains:(Array.map (fun (_, lo, hi) -> Domain.make lo hi) m.vars)

let pack ~id (lin : Linear.t) =
  Propagator.pack ~id (module Linear : Propagator.S with type t = Linear.t) lin

(* A <= is one Linear instance; an equality is its (le, ge) pair -- two instances, one
   per model row (D-0011). *)
let build_engine m store ids =
  let to_vars terms = List.map (fun (a, i) -> (a, Var.of_int i)) terms in
  let instances =
    List.concat
    @@ List.map2
         (fun cstr id ->
           match (cstr, id) with
           | Le (terms, rhs), `Le row_id ->
               [ Linear.make ~row_id store (to_vars terms) rhs ]
           | Eq (terms, rhs), `Eq (le_id, ge_id) ->
               let le, ge = Lin_eq.make ~le_id ~ge_id store (to_vars terms) rhs in
               [ le; ge ]
           | _ -> assert false)
         m.cstrs ids
  in
  Engine.create (List.mapi (fun id lin -> pack ~id lin) instances)

(* An equality posts as its two >= rows explicitly: an .opb line with `=` counts as TWO
   constraints for the `f` rule (PROOF-FORMAT section 2, trap 1). *)
let build_encoding m =
  let e = Encoding.create () in
  Array.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) m.vars;
  let to_names terms =
    List.map
      (fun (a, i) ->
        let n, _, _ = m.vars.(i) in
        (a, n))
      terms
  in
  let negate terms = List.map (fun (a, x) -> (-a, x)) terms in
  (* Each propagator instance must justify against its OWN row (D-0011), so the ids are
     kept and threaded to build_engine rather than discarded. Without that every
     explanation falls back to Trivial, which cannot say which row it meant. *)
  let ids =
    List.map
      (function
        | Le (terms, rhs) -> `Le (Encoding.add_int_lin_le e (to_names terms) rhs)
        | Eq (terms, rhs) ->
            let t = to_names terms in
            let le_id = Encoding.add_int_lin_le e t rhs in
            let ge_id = Encoding.add_int_lin_le e (negate t) (-rhs) in
            `Eq (le_id, ge_id))
      m.cstrs
  in
  (e, ids)

(* M1-T31: a [ctx] has no ambient row. This used to pass a [~model_id] thunk that
   failed if ever consulted, because [Explanation.Trivial] could still resolve through
   it; every explanation now names its own row with [Model_row]. *)
let mk_ctx writer encoding = Justify.create ~writer ~encoding

(* I-S1: re-check against the model itself, never by trusting the propagators. *)
let independent_check m (assignment : Search.assignment) =
  let n = Array.length m.vars in
  let assign = Array.make n 0 in
  List.iter (fun (v, value) -> assign.(Var.to_int v) <- value) assignment;
  let in_box = ref true in
  Array.iteri
    (fun i (_, lo, hi) -> if assign.(i) < lo || assign.(i) > hi then in_box := false)
    m.vars;
  !in_box && evaluate m.cstrs assign

(* Which checker to run: lib/proof/checker.ml, shared with scripts/checker.sh.
   Every test module open-coded this search, and every copy resolved it differently --
   so a project-wide choice of checker lived in nine places and could silently mean a
   build nobody intended (M1-T18). [None] is a FAILURE at every
   call site below, never a skip. *)
let veripb_path () = Baguette_proof.Checker.find ()

let read_file path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let run_model m =
  let expected = brute_force m in
  let expect_sat = expected <> None in
  let dir = Filename.temp_file "baguette_e2e" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "model.opb" in
  let pbp = Filename.concat dir "model.pbp" in
  let store = build_store m in
  let encoding, ids = build_encoding m in
  let engine = build_engine m store ids in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ m.title ] encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  let entry_level = Store.level store in
  let outcome = Search.solve ~engine ~store ~ctx ~check:(independent_check m) () in
  close_out oc;
  let exit_level = Store.level store in
  let proof = read_file pbp in
  let tag = m.title in
  (match outcome with
  | Search.Sat assignment ->
      check (Printf.sprintf "%s: agrees with brute force (SAT)" tag) expect_sat;
      check
        (Printf.sprintf "%s: the solution independently satisfies the model (I-S1)" tag)
        (independent_check m assignment)
  | Search.Unsat ->
      check (Printf.sprintf "%s: agrees with brute force (UNSAT)" tag) (not expect_sat));
  check
    (Printf.sprintf "%s: decision level restored on return (I-S3)" tag)
    (entry_level = exit_level);
  if m.needs_search then
    check
      (Printf.sprintf "%s: the search really branched" tag)
      (Writer.For_tests.opens_level 1 proof);
  (* There is no xfail here any more. M1-T13 (docs/DECISIONS.md D-0018) closed the
     branching case: a branch's own propagation trace is logged, so the nogood over the
     decision literals is ordinary RUP and every model in this table verifies. The three
     models that used to be marked -- the D-0012 parity instances -- are exactly the ones
     that now exercise the trace, so they are the last ones that should be excused. *)
  let xfail_veripb = false in
  (match veripb_path () with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- I-X1 was NOT checked. Do not treat this as a pass.\n"
        tag
  | Some veripb ->
      let log = Filename.concat dir "log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
      in
      if not xfail_veripb then (
        check (Printf.sprintf "%s: veripb accepts the search proof (I-X1)" tag) (rc = 0);
        if rc <> 0 then
          Printf.printf "  veripb said:\n%s\n  model:\n%s\n  proof:\n%s\n" (read_file log)
            (read_file opb) proof)
      else if rc = 0 then (
        incr failures;
        Printf.printf
          "XPASS %s: veripb now ACCEPTS this UNSAT proof. Either D-0012 is fixed or this \
           model stopped exercising it -- check which, then remove the xfail.\n"
          tag)
      else
        Printf.printf
          "xfail %s: veripb rejects the UNSAT proof (D-0012). The answer is right; the \
           proof is not.\n"
          tag);
  List.iter
    (fun f -> try Sys.remove f with _ -> ())
    [ opb; pbp; Filename.concat dir "log" ];
  try Sys.rmdir dir with _ -> ()

(* M1-T48 tripwire. `Writer.comment` has exactly three callers, all in the M4
   direct-encoding path (lib/proof/encoding.ml), which no current model reaches -- so
   `--proof-comments` is a no-op on every model in test/models/ today, and nothing was
   watching that. This test pins the no-op down two ways:

   1. Directly against Writer.comment: with [comments:false] it must emit nothing at
      all (not even a suppressed attempt reaching the channel); with [comments:true] it
      must emit the line. This is the actual mechanism the flag switches, exercised
      independently of any caller.

   2. End-to-end against a real model+proof, run twice with the two settings: the
      emitted .pbp must be byte-identical, matching M1-T47's finding on all 30 shipped
      models. The day a propagator or M4's direct-encoding path starts calling
      Writer.comment on a reachable path, this half goes red -- which is the point: it
      is the signal that the CLI usage text (bin/main.ml) needs updating again. *)
let test_proof_comments_noop () =
  (* (1) the mechanism itself *)
  let with_flag flag =
    let path = Filename.temp_file "baguette_comment" "" in
    let oc = open_out path in
    let w = Writer.create ~comments:flag ~audit:false oc in
    Writer.comment w "probe";
    close_out oc;
    let s = read_file path in
    Sys.remove path;
    s
  in
  check "Writer.comment: comments:false emits nothing" (with_flag false = "");
  check "Writer.comment: comments:true emits the comment line"
    (String.length (with_flag true) > 0);
  (* (2) end-to-end no-op on a real model *)
  let m = List.nth models 1 in
  let run_once comments =
    let dir = Filename.temp_file "baguette_e2e_flag" "" in
    Sys.remove dir;
    Sys.mkdir dir 0o700;
    let pbp = Filename.concat dir "model.pbp" in
    let store = build_store m in
    let encoding, ids = build_encoding m in
    let engine = build_engine m store ids in
    let oc = open_out pbp in
    let writer = Writer.create ~comments ~audit:true oc in
    Encoding.start_proof encoding writer;
    let ctx = mk_ctx writer encoding in
    ignore (Search.solve ~engine ~store ~ctx ~check:(independent_check m) ());
    close_out oc;
    let s = read_file pbp in
    (try Sys.remove pbp with _ -> ());
    (try Sys.rmdir dir with _ -> ());
    s
  in
  let without = run_once false in
  let with_ = run_once true in
  check "end-to-end: --proof-comments is still a no-op on a real model (M1-T48)"
    (without = with_)

(* --------------------------------------------------------------- M5-T1/M5-T2

   Branch and bound, end to end and through the REAL front end: FlatZinc text ->
   Builder -> Compile -> Search.optimise -> proof -> veripb, with the I-X2 audit on.

   The models above go through this file's hand-built stores on purpose (the header says
   why); this lane does not, because the thing being tested is the whole pipeline
   including the .opb's `min:` line, which only [Compile] writes.

   WHAT IT ASSERTS BEYOND "veripb said yes", and why each one needs asserting:

   - THE AUDIT. [Writer.conclusion] runs the I-X2 audit and raises if the live set is
     non-empty, so reaching the end at all is the check -- but the live set is asserted
     empty here as well, because "no exception escaped" and "nothing leaked" are only
     the same claim while the audit is on, and [Writer.create ~audit:true] is this
     lane's doing rather than the library's default.

   - EVERY DELETED ID IS DELETED ONCE. The audit CANNOT see a double delete (I-X2 says
     so: a second forget is a no-op and the live set is empty either way). The proof
     TEXT can, which is the route test_learned.ml takes for the same reason, and a
     branch-and-bound run is where it matters most -- several solutions, several level-0
     introductions and a sweep at the end.

   - THE `soli` IDS ARE NOT DELETED. That is the whole of [Writer.improving]'s argument:
     deleting one is an unchecked deletion that weakens the guarantee over the
     conclusion that follows it. test_proof.ml performs the break; this asserts the
     solver does not take it.

   - THE LOWER-BOUND ID IS CITED AND NOT DELETED. docs/PROOF-FORMAT.md section 5 says it
     "counts as discharged by the conclusion"; the task's obligation (c) is to assert
     that rather than assume it, so the id in the conclusion line is read back and
     checked against every `del` in the file. *)

let fz_optimisation_model =
  (* The same scene as test/models/opt_min_sat.fzn: two improving solutions, an optimum
     strictly inside the declared domain, and a subtree that has to be refuted rather
     than read off a bound. Repeated here rather than read from disk so that this lane
     does not depend on the cwd -- test_proof.ml's `obju` gate shows what that costs. *)
  "var 0..5: x :: output_var;\n\
   var 0..5: y :: output_var;\n\
   constraint int_lin_le([-1,-1],[x,y],-4);\n\
   constraint int_lin_le([1,-2],[x,y],0);\n\
   solve minimize y;\n"

let count_substring hay needle =
  let hl = String.length hay and nl = String.length needle in
  let rec go i n =
    if i + nl > hl then n
    else go (i + 1) (if String.sub hay i nl = needle then n + 1 else n)
  in
  if nl = 0 then 0 else go 0 0

(* Every constraint id named by a `del` line, with repeats kept -- a `del range LO HI`
   is expanded over its half-open interval (measured, M1-T22: HI survives). Repeats are
   the point: this is the only instrument that can see a double delete. *)
let deleted_ids proof =
  let ids = ref [] in
  List.iter
    (fun line ->
      let line = String.trim line in
      let words = String.split_on_char ' ' line |> List.filter (fun w -> w <> "") in
      let label w =
        let w =
          if String.length w > 0 && w.[String.length w - 1] = ';' then
            String.sub w 0 (String.length w - 1)
          else w
        in
        if String.length w > 2 && String.sub w 0 2 = "@c" then
          int_of_string_opt (String.sub w 2 (String.length w - 2))
        else int_of_string_opt w
      in
      match words with
      | "del" :: "id" :: rest ->
          List.iter
            (fun w -> match label w with Some i -> ids := i :: !ids | None -> ())
            rest
      | "del" :: "range" :: a :: b :: _ -> (
          match (label a, label b) with
          | Some lo, Some hi ->
              for i = lo to hi - 1 do
                ids := i :: !ids
              done
          | _ -> ())
      | _ -> ())
    (String.split_on_char '\n' proof);
  !ids

let test_m5_branch_and_bound () =
  let m = Baguette_flatzinc.Builder.of_string ~file:"m5" fz_optimisation_model in
  let compiled = Baguette_flatzinc.Compile.compile m in
  let dir = Filename.temp_file "baguette_m5_e2e" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "m5.opb" and pbp = Filename.concat dir "m5.pbp" in
  let store = compiled.Baguette_flatzinc.Compile.store in
  let encoding = compiled.Baguette_flatzinc.Compile.encoding in
  let oc = open_out opb in
  Encoding.write_opb encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  let objective =
    match compiled.Baguette_flatzinc.Compile.objective with
    | Some o -> o
    | None -> failwith "test_m5: Compile did not resolve `solve minimize y;`"
  in
  let printed = ref 0 in
  let stats = Search.stats_create () in
  let check_asn assignment =
    let values = Array.make (Baguette_flatzinc.Model.nvars m) 0 in
    List.iter (fun (v, x) -> values.(Var.to_int v) <- x) assignment;
    Baguette_flatzinc.Model.check_assignment m values
  in
  let outcome =
    Search.optimise ~engine:compiled.Baguette_flatzinc.Compile.engine ~store ~ctx
      ~check:check_asn ~objective ~stats
      ~on_solution:(fun _ -> incr printed)
      ()
  in
  let live_at_end = Writer.live_ids writer in
  let objective_ids = Writer.For_tests.objective_ids writer in
  close_out oc;
  let proof = read_file pbp in
  (match outcome with
  | Search.Opt (_, value) ->
      check "M5 e2e: the optimum of `minimize y` is 2, and it is PROVED not merely found"
        (value = 2)
  | Search.Opt_unsat ->
      incr failures;
      print_endline "FAIL M5 e2e: a satisfiable optimisation model reported no solution");
  check "M5 e2e: both improving solutions were reported to the caller (SPEC 2.2)"
    (!printed = 2);
  (* I-X2, first half: nothing leaked. *)
  check "M5 e2e: the writer's live set is empty at the conclusion (I-X2)"
    (live_at_end = []);
  (* I-X2, second half, and the half the audit structurally cannot see. *)
  let deleted = deleted_ids proof in
  let sorted = List.sort compare deleted in
  let rec has_dup = function a :: (b :: _ as r) -> a = b || has_dup r | _ -> false in
  check "M5 e2e: no constraint id is deleted twice across the whole run (I-X2)"
    (not (has_dup sorted));
  check "M5 e2e: there was something to check -- the run did delete ids" (deleted <> []);
  (* The `soli` ids: one per improving solution, none of them deleted. *)
  check
    "M5 e2e: one objective id per improving solution, recorded apart from the live set"
    (List.length objective_ids = 2);
  check "M5 e2e: `soli` appears once per improving solution in the proof"
    (count_substring proof "soli " = 2);
  check
    "M5 e2e: NO `soli` constraint is deleted -- deleting one is an unchecked deletion \
     that weakens the guarantee over the conclusion after it"
    (List.for_all (fun id -> not (List.mem id deleted)) objective_ids);
  (* The lower-bound id: cited by the conclusion, and discharged BY it rather than by a
     `del` (docs/PROOF-FORMAT.md section 5). *)
  let conclusion_line =
    List.find_opt
      (fun l -> String.length l > 10 && String.sub (String.trim l) 0 10 = "conclusion")
      (String.split_on_char '\n' proof)
  in
  (match conclusion_line with
  | None ->
      incr failures;
      print_endline "FAIL M5 e2e: the proof has no conclusion line"
  | Some line ->
      check "M5 e2e: the conclusion is `conclusion BOUNDS 2 : <id> 2`, both bounds equal"
        (count_substring line "conclusion BOUNDS 2 : " = 1
        && count_substring line " 2 ;" = 1);
      (* The cited id, read back out of the line rather than assumed. *)
      let cited =
        String.split_on_char ' ' (String.trim line)
        |> List.filter_map (fun w ->
               if String.length w > 2 && String.sub w 0 2 = "@c" then
                 int_of_string_opt (String.sub w 2 (String.length w - 2))
               else None)
      in
      check "M5 e2e: the conclusion cites exactly one constraint (the lower bound)"
        (List.length cited = 1);
      check
        "M5 e2e: the cited lower-bound id is NOT deleted -- it is discharged by the \
         conclusion (PROOF-FORMAT section 5), asserted rather than assumed"
        (List.for_all (fun id -> not (List.mem id deleted)) cited));
  (* I-X4: THE PROOF IS APPEND-ONLY AND NEVER REWOUND. Branch and bound re-solves under a
     tightened bound, and the hazard the invariant names is that the re-solve becomes
     truncation -- a second pass overwriting the first pass's lines, or reusing its ids.
     Neither can happen here, because the bound is installed on the node the search is
     standing on and the search simply carries on; but "cannot happen" is what the two
     halves of this suite exist to stop anyone from having to take on trust. The
     observable form is that ids are minted strictly increasing and each is defined
     exactly once: a rewind would show up as a repeat or a decrease. *)
  let minted =
    List.filter_map
      (fun l ->
        match String.split_on_char ' ' (String.trim l) with
        | lbl :: _ when String.length lbl > 2 && String.sub lbl 0 2 = "@c" ->
            int_of_string_opt (String.sub lbl 2 (String.length lbl - 2))
        | _ -> None)
      (String.split_on_char '\n' proof)
  in
  let rec increasing = function
    | a :: (b :: _ as r) -> a < b && increasing r
    | _ -> true
  in
  check
    "M5 e2e: constraint ids are minted strictly increasing across the whole run -- the \
     proof is append-only and no re-solve rewound it (I-X4)"
    (minted <> [] && increasing minted);
  (* SPEC 3.4 fixes the search as depth-first with RESTARTS DISABLED, and a re-solve
     under a tightened bound is the obvious place to have smuggled one in. M1-T36's
     identity is what says none was: on an exhausted tree nodes = 2 * decisions + 1 -
     skipped exactly, which can only hold if every node was dispatched once. A restart
     would re-walk a prefix of the tree and break it. *)
  check
    "M5 e2e: nodes = 2 * decisions + 1 - skipped on the exhausted tree -- the re-entry \
     at a solution node is not a restart (SPEC 3.4)"
    (Search.stats_consistent stats ~exhausted:true);
  (* And the product: the checker's verdict, under checked deletion, so that none of the
     above rests on an acceptance bought with a weakened guarantee. *)
  (match veripb_path () with
  | None ->
      incr failures;
      print_endline
        "FAIL M5 e2e: veripb not found -- invariant I-X1 was NOT checked for the \
         branch-and-bound proof. A missing checker is a failure, never a skip."
  | Some veripb ->
      let log = Filename.concat dir "log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s -c %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
      in
      let out = read_file log in
      let says needle =
        let hl = String.length out and nl = String.length needle in
        let rec go i = i + nl <= hl && (String.sub out i nl = needle || go (i + 1)) in
        go 0
      in
      check "M5 e2e: veripb VERIFIES the branch-and-bound proof under checked deletion"
        (rc = 0);
      check "M5 e2e: ... and reports the bounds it verified, both equal to the optimum"
        (says "VERIFIED BOUNDS 2 <= obj <= 2");
      if rc <> 0 then Printf.printf "%s\n" out);
  List.iter
    (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ())
    (Array.to_list (Sys.readdir dir));
  try Sys.rmdir dir with _ -> ()

(* ------------------------------------------------- M5: IS THE DERIVATION LOAD-BEARING?

   The question this project has had to ask three times, and has twice answered wrongly by
   not asking. A refutation that rests on a clause makes every `pol` in the file
   decorative, because veripb accepts a `pol` whatever it derives -- D-0057 and D-0060
   both found deliberate breaks reddening nothing for exactly that reason. So "veripb said
   VERIFIED BOUNDS" is not evidence that M5 proves optimality until the objective
   derivation has been shown to be load-bearing, by breaking it and watching the checker
   refuse.

   M5's chain is in better shape than a `pol` chain, and the reason is structural rather
   than lucky: the two rules it is made of are both CHECKED.

     - the improving constraint is minted by `soli`, which the CHECKER builds for itself
       from the objective it read out of the .opb. We never write it, so we cannot write
       it wrongly.
     - the bound it licenses is a `rup`, and a `rup` is verified by unit propagation. A
       wrong one is refused where a wrong `pol` is waved through.

   That is the argument. Below is the measurement, on the REAL emitted proof of
   test/models/opt_min_sat.fzn, which is the ordinary branch-and-bound path.

   And one more thing is established here, because the argument above does not reach it:
   `conclusion BOUNDS` CHECKS THE ID IT CITES whatever minted that id. Across the five
   optimisation models the cited id is minted three different ways -- `rup` (the root
   empty clause, opt_min_sat), `soli` (the floor case, opt_floor_sat/opt_max_sat/
   opt_ne_sat) and `pol` (the infeasible case, opt_unsat) -- and the `pol` one is the
   shape the warning above is about. It is broken below too. *)

let m5_emit dir name src =
  let m = Baguette_flatzinc.Builder.of_string ~file:name src in
  let compiled = Baguette_flatzinc.Compile.compile m in
  let opb = Filename.concat dir (name ^ ".opb")
  and pbp = Filename.concat dir (name ^ ".pbp") in
  let store = compiled.Baguette_flatzinc.Compile.store in
  let encoding = compiled.Baguette_flatzinc.Compile.encoding in
  let oc = open_out opb in
  Encoding.write_opb encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  let objective =
    match compiled.Baguette_flatzinc.Compile.objective with
    | Some o -> o
    | None -> failwith ("m5_emit: " ^ name ^ " has no objective")
  in
  let check_asn assignment =
    let values = Array.make (Baguette_flatzinc.Model.nvars m) 0 in
    List.iter (fun (v, x) -> values.(Var.to_int v) <- x) assignment;
    Baguette_flatzinc.Model.check_assignment m values
  in
  let outcome =
    Search.optimise ~engine:compiled.Baguette_flatzinc.Compile.engine ~store ~ctx
      ~check:check_asn ~objective
      ~on_solution:(fun _ -> ())
      ()
  in
  close_out oc;
  (opb, pbp, read_file pbp, outcome)

(* Run the checker over a proof written out from [lines], and return (accepted, log). *)
let m5_run_lines checker dir tag opb lines =
  let pbp = Filename.concat dir (tag ^ ".pbp") in
  let oc = open_out pbp in
  List.iter (fun l -> output_string oc (l ^ "\n")) lines;
  close_out oc;
  let log = Filename.concat dir (tag ^ ".log") in
  let rc =
    Sys.command
      (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote checker) (Filename.quote opb)
         (Filename.quote pbp) (Filename.quote log))
  in
  (rc = 0, read_file log)

let m5_says out needle =
  let hl = String.length out and nl = String.length needle in
  let rec go i = i + nl <= hl && (String.sub out i nl = needle || go (i + 1)) in
  go 0

(* The label a line defines, if it defines one: "@c13 rup ..." -> Some (13, "rup"). *)
let m5_minted line =
  match String.split_on_char ' ' (String.trim line) with
  | lbl :: rule :: _ when String.length lbl > 2 && String.sub lbl 0 2 = "@c" -> (
      match int_of_string_opt (String.sub lbl 2 (String.length lbl - 2)) with
      | Some i -> Some (i, rule)
      | None -> None)
  | _ -> None

let test_m5_derivation_is_load_bearing () =
  match veripb_path () with
  | None ->
      incr failures;
      print_endline
        "FAIL M5 load-bearing: veripb not found, so NOTHING about the objective \
         derivation was established. A missing checker is a failure, never a skip."
  | Some checker -> (
      let dir = Filename.temp_file "baguette_m5_lb" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      (* ---------------------------------------------- the ordinary path, opt_min_sat *)
      let opb, _pbp, proof, _ = m5_emit dir "bb" fz_optimisation_model in
      let lines = String.split_on_char '\n' proof in
      let f_line =
        List.find_opt
          (fun l -> String.length l > 1 && String.sub (String.trim l) 0 2 = "f ")
          lines
      in
      let conclusion =
        List.find_opt
          (fun l ->
            String.length (String.trim l) > 10
            && String.sub (String.trim l) 0 10 = "conclusion")
          lines
      in
      (* Which id does the conclusion cite, and WHAT MINTED IT -- read back out of the
         file, never assumed. *)
      let cited =
        match conclusion with
        | None -> None
        | Some l -> (
            String.split_on_char ' ' (String.trim l)
            |> List.filter_map (fun w ->
                   if String.length w > 2 && String.sub w 0 2 = "@c" then
                     int_of_string_opt (String.sub w 2 (String.length w - 2))
                   else None)
            |> function
            | id :: _ -> Some id
            | [] -> None)
      in
      let minted_by id =
        List.find_map
          (fun l ->
            match m5_minted l with Some (i, r) when i = id -> Some r | _ -> None)
          lines
      in
      (match cited with
      | None ->
          incr failures;
          print_endline "FAIL M5 load-bearing: the conclusion cites no constraint"
      | Some id ->
          check
            "M5 load-bearing: the conclusion's cited id was minted by a `rup` -- a \
             CHECKED rule, not a `pol` the checker would wave through"
            (minted_by id = Some "rup"));
      (* BREAK 1. Delete each improving constraint as soon as it is introduced, so the
         objective derivation is gone while every other line stays exactly where it was
         and no id shifts. The first line that uses the bound must be refused. *)
      let neutralised =
        List.concat_map
          (fun l ->
            match m5_minted l with
            | Some (i, "soli") -> [ l; Printf.sprintf "del id @c%d ;" i ]
            | _ -> [ l ])
          lines
      in
      let ok, out = m5_run_lines checker dir "neutralised" opb neutralised in
      check
        "M5 BREAK: with the improving constraints deleted, the proof is REFUSED -- the \
         objective derivation is load-bearing, not decorative"
        (not ok);
      check "M5 BREAK: ... and it is refused on the JUDGEMENT, not on the grammar"
        (m5_says out
           "The constraint is not implied by reverse unit propagation (RUP) from core \
            and derived database.");
      (* BREAK 2, and the one that reaches the CONCLUSION rather than the first bound.
         The model is SATISFIABLE, so the empty clause the conclusion cites cannot come
         from the model rows: it exists only because the objective bound is in the
         database. Asserted by deriving it against the .opb alone. *)
      (match f_line with
      | None ->
          incr failures;
          print_endline "FAIL M5 load-bearing: the proof has no `f` line to reuse"
      | Some f ->
          let ok, out =
            m5_run_lines checker dir "no_objective" opb
              [
                "pseudo-Boolean proof version 3.0";
                String.trim f;
                "rup >= 1 ;";
                "output NONE ;";
                "conclusion UNSAT ;";
                "end pseudo-Boolean proof ;";
              ]
          in
          check
            "M5 load-bearing: the contradiction the conclusion cites is NOT derivable \
             from the model alone -- the model is satisfiable, so the refutation is the \
             objective bound's and nothing else's"
            (not ok);
          check "M5 load-bearing: ... refused on the judgement"
            (m5_says out
               "The constraint is not implied by reverse unit propagation (RUP) from \
                core and derived database."));
      (* ------------------------------------- the cited contradiction, opt_unsat's shape

         An infeasible optimisation model concludes BOUNDS INF INF citing the line that
         refutes the root. Until M8-bits-encoding-T5 (D-0131) that was [int_lin_le]'s
         D-0013 `pol`; it is now the empty clause `rup >= 1`, derived after the root's
         trace. Either way the citation is NOT decorative: the conclusion checks that the
         cited constraint really is a contradiction, and the break below makes it one
         that is not. *)
      let opb2, _, proof2, outcome2 =
        m5_emit dir "inf"
          "var 0..3: x :: output_var;\n\
           constraint int_lin_le([1],[x],1);\n\
           constraint int_lin_le([-1],[x],-3);\n\
           solve minimize x;\n"
      in
      check "M5: an infeasible optimisation model reports no solution"
        (outcome2 = Search.Opt_unsat);
      let lines2 = String.split_on_char '\n' proof2 in
      check "M5: ... and concludes BOUNDS INF INF, the only conclusion available to it"
        (List.exists
           (fun l -> m5_says l "conclusion BOUNDS INF" && m5_says l "INF ;")
           lines2);
      let cited2 =
        List.find_map
          (fun l ->
            if
              String.length (String.trim l) > 10
              && String.sub (String.trim l) 0 10 = "conclusion"
            then
              String.split_on_char ' ' (String.trim l)
              |> List.filter_map (fun w ->
                     if String.length w > 2 && String.sub w 0 2 = "@c" then
                       int_of_string_opt (String.sub w 2 (String.length w - 2))
                     else None)
              |> function
              | id :: _ -> Some id
              | [] -> None
            else None)
          lines2
      in
      (match cited2 with
      | None ->
          incr failures;
          print_endline "FAIL M5: the INF conclusion cites no constraint"
      | Some id ->
          check
            "M5: the INF conclusion's cited id was minted by the empty clause `rup >= 1` \
             (D-0131's root close)"
            (List.find_map
               (fun l ->
                 match m5_minted l with
                 | Some (i, r) when i = id ->
                     Some (r, String.trim (Writer.For_tests.strip_label (String.trim l)))
                 | _ -> None)
               lines2
            = Some ("rup", "rup >= 1 ;"));
          (* BREAK 3: make the cited line something sound but NOT a contradiction -- a
             tautology, label kept -- leaving the conclusion unchanged. If the conclusion
             did not check its citation this would sail through, which is the whole
             worry. *)
          let corrupted =
            List.map
              (fun l ->
                match m5_minted l with
                | Some (i, "rup") when i = id -> (
                    match String.split_on_char ' ' (String.trim l) with
                    | lbl :: _ -> lbl ^ " rup +1 x_ge_1 +1 ~x_ge_1 >= 1 ;"
                    | [] -> l)
                | _ -> l)
              lines2
          in
          check "M5 BREAK CONTROL: the corruption really changed the cited line"
            (corrupted <> lines2);
          let ok, out = m5_run_lines checker dir "polbad" opb2 corrupted in
          check
            "M5 BREAK: a cited line that is sound but not contradictory is REFUSED by \
             the conclusion -- BOUNDS checks the id it cites"
            (not ok);
          check "M5 BREAK: ... at full strength, naming the citation"
            (m5_says out "is not contradicting, as specified by the hint."));
      List.iter
        (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ())
        (Array.to_list (Sys.readdir dir));
      try Sys.rmdir dir with _ -> ())

(* ================================================== M4-T3: array_int_element ========

   Obligations (b) and (c) of the row, and they are one lane because (c) is what makes
   (b) mean anything: veripb accepts a [pol] whatever it derives, so a break that
   corrupts a [pol] and stops establishes NOTHING. Only a later line that NEEDS the pol --
   here `conclusion UNSAT : <its id>` -- turns the corruption into a rejection. That is
   D-0057 and D-0060, twice found, and test_prop.ml's alldiff lane says the same thing
   for the same reason.

   Both halves are asserted, because "it cites the derivation" is only informative next
   to a case where it does not. test/models/element_range_unsat.fzn is the positive case
   and test/models/element_moved_unsat.fzn the negative one; the sources are restated
   here rather than read from disk, the same way the alldiff lane does it. *)

let el_solve dir name src =
  let m = Baguette_flatzinc.Builder.of_string ~file:name src in
  let compiled = Baguette_flatzinc.Compile.compile m in
  let opb = Filename.concat dir (name ^ ".opb")
  and pbp = Filename.concat dir (name ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb compiled.Baguette_flatzinc.Compile.encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof compiled.Baguette_flatzinc.Compile.encoding writer;
  let ctx = mk_ctx writer compiled.Baguette_flatzinc.Compile.encoding in
  let check_asn assignment =
    let values = Array.make (Baguette_flatzinc.Model.nvars m) 0 in
    List.iter (fun (v, x) -> values.(Var.to_int v) <- x) assignment;
    Baguette_flatzinc.Model.check_assignment m values
  in
  let outcome =
    Search.solve ~engine:compiled.Baguette_flatzinc.Compile.engine
      ~store:compiled.Baguette_flatzinc.Compile.store ~ctx ~check:check_asn ()
  in
  close_out oc;
  (opb, read_file pbp, outcome)

(* The id `conclusion UNSAT` cites, and the line that minted it -- READ BACK OUT of the
   file, never assumed. *)
let el_cited_line proof =
  let lines = String.split_on_char '\n' proof in
  let cited =
    List.fold_left
      (fun acc l ->
        if m5_says l "conclusion UNSAT" then
          match String.index_opt l ':' with
          | Some i ->
              Some
                (String.trim
                   (List.hd
                      (String.split_on_char ' '
                         (String.trim (String.sub l (i + 1) (String.length l - i - 1))))))
          | None -> acc
        else acc)
      None lines
  in
  match cited with
  | None -> (lines, None, None)
  | Some lbl ->
      ( lines,
        Some lbl,
        List.find_opt (fun l -> m5_says (String.trim l ^ " ") (lbl ^ " ")) lines )

(* The last `pol` line before the one labelled [cited]. Since D-0131 the conclusion
   cites the empty clause `rup >= 1`, and the derivation it rests on -- element's own,
   written ahead of the close because the family is [Needs_derivation] (I-X10) -- is
   the `pol` just before it. *)
let el_last_pol_before lines cited =
  match cited with
  | None -> None
  | Some lbl ->
      let starts p t =
        String.length t >= String.length p && String.sub t 0 (String.length p) = p
      in
      let rec go acc = function
        | [] -> acc
        | l :: rest ->
            let t = String.trim l in
            if starts (lbl ^ " ") t then acc
            else go (if m5_says (" " ^ t) " pol " then Some l else acc) rest
      in
      go None lines

let rup_wording =
  "The constraint is not implied by reverse unit propagation (RUP) from core and derived \
   database."

(* [line] replaced by a tautology that keeps its label, so every later citation still
   parses and the checker judges what rested on it (test_matrix.ml's [blank_rules]
   recipe). [victim] selects the lines. *)
let el_blank ~victim ~taut lines =
  List.map
    (fun l ->
      if victim l then
        match String.split_on_char ' ' (String.trim l) with
        | lbl :: _ -> Printf.sprintf "%s rup +1 %s +1 ~%s >= 1 ;" lbl taut taut
        | [] -> l
      else l)
    lines

let el_is_rup_not_close l =
  let t = String.trim l in
  m5_says (" " ^ t) " rup " && not (m5_says (t ^ " ") " rup >= 1 ; ")

let el_range_src =
  "var 1..3: i;\n\
   var 0..4: c;\n\
   constraint array_int_element(i, [7, 8, 9], c);\n\
   solve satisfy;\n"

let el_moved_src =
  "var 1..2: i;\n\
   var 1..2: j;\n\
   var 0..9: c;\n\
   constraint array_int_element(i, [1, 2], c);\n\
   constraint array_int_element(j, [3, 4], c);\n\
   solve satisfy;\n"

(* D-0260: the TIES of a merged gcc cover are load-bearing on a SATISFIABLE model.
   [Builder.merge_gcc_cover_repeats] keeps one occurrence per cover value and ties every
   later count to the first one's with a linear equality in the .opb; the proof's steps
   about a later count rest on those rows. CLAUDE.md, "Proof discipline": a `rup` is shown
   real by a later line resting on it, not by the model's answer, so the scene is
   satisfiable and the break is the TIE ROW weakened to a tautology in the .opb (label
   kept), one at a time: at least one such break must be judged by the checker with its
   RUP wording. The scene is test/models/gcc_dupcover_low_up_src_sat.fzn with its counts
   renamed k1..k5 (the cover [2,2,2,2,2] over [x3,x1,3,x3]); measured on 3.0.2 with the
   CLI, 4 of its 8 tie rows are load-bearing. *)
let gcc_tie_src =
  "predicate baguette_global_cardinality(array [int] of var int: x,array [int] of int: \
   cover,array [int] of var int: counts);\n\
   var 0..3: x1:: output_var;\n\
   var 0..3: x3:: output_var;\n\
   var 1..3: k1;\n\
   var 0..1: k2;\n\
   var 0..2: k3;\n\
   var 0..1: k4;\n\
   var 1..2: k5;\n\
   constraint baguette_global_cardinality([x3,x1,3,x3],[2,2,2,2,2],[k1,k2,k3,k4,k5]);\n\
   solve satisfy;\n"

let test_gcc_cover_ties_are_load_bearing () =
  match veripb_path () with
  | None ->
      incr failures;
      print_endline
        "FAIL D-0260 load-bearing: veripb not found, so NOTHING about the gcc cover ties \
         was established. A missing checker is a failure, never a skip."
  | Some checker ->
      let dir = Filename.temp_file "baguette_gcc_tie" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let opb, proof, outcome = el_solve dir "gcctie" gcc_tie_src in
      check "D-0260: the merged-cover scene is SATISFIABLE"
        (match outcome with Search.Sat _ -> true | _ -> false);
      let lines = String.split_on_char '\n' proof in
      let ok, _ = m5_run_lines checker dir "gcctie_ok" opb lines in
      check "D-0260 BREAK CONTROL: the unmodified proof is accepted" ok;
      let opb_rows = String.split_on_char '\n' (read_file opb) in
      (* A tie row names two DIFFERENT counts k1..k5; a count's own ladder row names one. *)
      let names_of row =
        List.sort_uniq compare
          (List.filter_map
             (fun w ->
               let w =
                 if String.length w > 0 && w.[0] = '~' then
                   String.sub w 1 (String.length w - 1)
                 else w
               in
               if String.length w >= 2 && w.[0] = 'k' && w.[1] >= '1' && w.[1] <= '5' then
                 Some (String.sub w 0 2)
               else None)
             (String.split_on_char ' ' row))
      in
      let is_tie row =
        String.length row > 2
        && String.sub row 0 2 = "@c"
        && List.length (names_of row) = 2
      in
      let ties = List.filter is_tie opb_rows in
      check "D-0260: the .opb holds the tie rows (4 ties, 2 rows each)"
        (List.length ties = 8);
      let judged =
        List.filteri
          (fun i victim ->
            let weakened =
              List.map
                (fun r ->
                  if r == victim then
                    match String.rindex_opt r '>' with
                    | Some j -> String.sub r 0 j ^ ">= -1000 ;"
                    | None -> r
                  else r)
                opb_rows
            in
            let mopb = Filename.concat dir (Printf.sprintf "gcctie_w%d.opb" i) in
            let oc = open_out mopb in
            output_string oc (String.concat "\n" weakened);
            close_out oc;
            let ok, out =
              m5_run_lines checker dir (Printf.sprintf "gcctie_w%d" i) mopb lines
            in
            (not ok) && m5_says out rup_wording)
          ties
      in
      check
        "D-0260: at least one tie row, weakened to a tautology, makes the checker REJECT \
         the proof with its RUP wording: the ties carry the proof, on a satisfiable \
         model"
        (judged <> [])

let test_element_derivation_is_load_bearing () =
  match veripb_path () with
  | None ->
      incr failures;
      print_endline
        "FAIL M4-T3 load-bearing: veripb not found, so NOTHING about the element \
         derivation was established. A missing checker is a failure, never a skip."
  | Some checker -> (
      let dir = Filename.temp_file "baguette_el_lb" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      (* ------------------------------------------------ (c) the positive half *)
      let opb, proof, outcome = el_solve dir "elrange" el_range_src in
      check "M4-T3 (c): the declared-range scene is UNSAT" (outcome = Search.Unsat);
      let lines, cited, minting = el_cited_line proof in
      check "M4-T3 (c): the conclusion names an id" (cited <> None);
      (* D-0131: the conclusion cites the empty clause, and element's derivation -- the
         counting argument the empty clause rests on -- is the `pol` written ahead of it
         (the family is [Needs_derivation], so the close is one propagation past it). *)
      (match minting with
      | None -> check "M4-T3 (c): the conclusion names a line THIS proof minted" false
      | Some line ->
          check "M4-T3 (c): the conclusion names a line THIS proof minted" true;
          check
            "M4-T3 (c): `conclusion UNSAT` cites the empty clause `rup >= 1`, D-0131's \
             root close"
            (String.trim (Writer.For_tests.strip_label (String.trim line)) = "rup >= 1 ;"));
      let derivation = el_last_pol_before lines cited in
      check
        "M4-T3 (c): and the ELEMENT DERIVATION -- a pol -- is on the page ahead of the \
         close, which is what the close rests on"
        (derivation <> None);
      (* ----------------------- (b) what a break can and cannot show on this scene

         Measured on 3.0.2 (M8-bits-encoding-T5, D-0131): with element's pol AND every
         trace line replaced by tautologies, `rup >= 1` is still ACCEPTED here. The
         declared-range scene is refuted by its .opb alone under unit propagation
         (`c <= 4` makes every `~idx_eq_p \/ c >= as[p]` row a unit, and the at-least-one
         closes), which is D-0030's shape: no corruption of the derivation or of the trace
         can be judged on it. The old BREAK -- the pol's last operand dropped, refused at
         `conclusion UNSAT`'s SYNTACTIC check of its citation -- tested that check, not
         the derivation. The fact is pinned so that the day it stops holding (a weaker
         encoding of the guards, say) the lane says so, and the load-bearing break lives
         on the moved-bound scene below, where the checker refuses it. *)
      (match derivation with
      | None -> ()
      | Some line ->
          let ok, _ = m5_run_lines checker dir "elok" opb lines in
          check "M4-T3 BREAK CONTROL: the unmodified proof is accepted" ok;
          let blanked =
            el_blank ~taut:"c_ge_1"
              ~victim:(fun l -> l = line || el_is_rup_not_close l)
              lines
          in
          check "M4-T3 (b) premise: the blanking really changed the file"
            (blanked <> lines);
          let ok, _ = m5_run_lines checker dir "elvac" opb blanked in
          check
            "M4-T3 (b), MEASURED (D-0131): the declared-range scene is refuted by its \
             .opb alone under unit propagation -- with element's pol and the whole trace \
             blanked the empty clause is still ACCEPTED, so no break is judged here and \
             the load-bearing lane is the moved-bound scene's"
            ok);
      (* ---------------------------------- (c) the negative half, INVERTED by M4-T8

         M4-T3 wrote this half asserting `rup >= 1`, deliberately, so that it would go
         red exactly when the swap to [Explanation.Defining] (D-0064) landed -- see
         docs/ROADMAP.md's M4-T8 row and lib/core/prop/element.ml's
         [established_at_root]. The bound `element_moved_src` moves is one element1's
         OWN root-level fixpoint sets (unconditionally, no decision anywhere in this
         scene), so it is establish_at_root-true and now gets the same exact
         [Defining] cancellation as the declared-range half above: the residue
         cancels, `Search.rests_on_a_clause` no longer trips, and `conclusion UNSAT`
         cites element.ml's own [pol] (Route A) rather than the empty clause (Route
         B). This is the CONTROL half of that assertion, not a fresh one -- it is the
         same model, still exercised, with the expectation flipped and a break added,
         exactly like (b) above did for the positive half. *)
      let opb, proof, outcome = el_solve dir "elmoved" el_moved_src in
      check "M4-T3/M4-T8 (c): the moved-bound scene is UNSAT" (outcome = Search.Unsat);
      let lines, cited, minting = el_cited_line proof in
      check "M4-T8 (c): the moved-bound conclusion names an id" (cited <> None);
      (match minting with
      | None ->
          check "M4-T8 (c): the moved-bound conclusion names a line THIS proof minted"
            false
      | Some line ->
          check "M4-T8 (c): the moved-bound conclusion names a line THIS proof minted"
            true;
          check
            "M4-T8 (c): with the bound MOVED, `conclusion UNSAT` cites the empty clause \
             (D-0131's root close, which is also what the pre-M4-T8 Route B wrote -- the \
             difference is now in what the close RESTS on, below)"
            (String.trim (Writer.For_tests.strip_label (String.trim line)) = "rup >= 1 ;"));
      let derivation = el_last_pol_before lines cited in
      check
        "M4-T8 (c): ... and element.ml's OWN pol is on the page ahead of it -- D-0064's \
         Defining cancels the moved bound exactly, where the old Clause stand-in could \
         not, so the derivation is what the empty clause rests on and it is not \
         decorative for this scene"
        (derivation <> None);
      (* ------------------------- M4-T8 obligation (b): what the empty clause rests on

         Measured on 3.0.2 (M8-bits-encoding-T5, D-0131), and the answer is not a single
         line. The moved bound `c <= 2` is on the page TWICE: as its trace line, and
         inside element's derivation, where D-0064's [Defining] cites that very line so
         the cancellation is exact. Blank the trace alone and the close is still
         ACCEPTED (the derivation, with its citation turned into a tautology, still
         derives a row the element rows then refute by unit propagation); blank the
         derivation alone and it is still ACCEPTED (the trace puts the bound where the
         rows refute it); blank BOTH and the empty clause is REFUSED, at the RUP wording.
         The old BREAK (the pol's last operand dropped, refused at the conclusion's
         syntactic check of its citation) measured the citation check; this measures the
         proof, and what the proof says is that the refutation needs what the solver
         wrote and not only the rows -- which is the D-0030 property, now asserted on
         the moved-bound scene where it holds. *)
      (match derivation with
      | None -> ()
      | Some line ->
          let ok, _ = m5_run_lines checker dir "elmovedok" opb lines in
          check "M4-T8 BREAK CONTROL: the unmodified moved-bound proof is accepted" ok;
          let trace_blanked = el_blank ~taut:"c_ge_1" ~victim:el_is_rup_not_close lines in
          check "M4-T8 BREAK premise: there is a trace to blank" (trace_blanked <> lines);
          let ok, _ = m5_run_lines checker dir "elmovedtrace" opb trace_blanked in
          check
            "M4-T8 (b), MEASURED (D-0131): with the root's trace alone blanked the empty \
             clause is still ACCEPTED -- element's exact derivation carries the bound \
             too"
            ok;
          let pol_blanked = el_blank ~taut:"c_ge_1" ~victim:(fun l -> l = line) lines in
          let ok, _ = m5_run_lines checker dir "elmovedpol" opb pol_blanked in
          check
            "M4-T8 (b), MEASURED (D-0131): with element's derivation alone blanked the \
             empty clause is still ACCEPTED -- the trace carries the bound too"
            ok;
          let both_blanked =
            el_blank ~taut:"c_ge_1"
              ~victim:(fun l -> l = line || el_is_rup_not_close l)
              lines
          in
          let ok, out = m5_run_lines checker dir "elmovedboth" opb both_blanked in
          if ok then
            Printf.printf "     accepted with both blanked; the proof was:\n%s\n"
              (String.concat "\n" both_blanked);
          check
            "M4-T8 BREAK (b): with the trace AND element's derivation blanked the empty \
             clause is REFUSED -- the refutation rests on what the solver wrote, not on \
             the rows"
            (not ok);
          check
            "M4-T8 BREAK (b): ... at full strength -- the checker's RUP wording, not an \
             exit status and not a parse error"
            (m5_says out rup_wording));
      List.iter
        (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ())
        (Array.to_list (Sys.readdir dir));
      try Sys.rmdir dir with _ -> ())

let check_bool_m6 name cond = check name cond

(* veripb 3.0.2's refusal of a `conclusion UNSAT` the database does not support. Measured
   2026-10-01 on the M6-T9 stopped pigeonhole proof, not recalled. *)
let m6_unsat_wording = "There is no contradicting constraint in the database."

(* ------------------------------------------------------------ M6-T9 time limit *)

(* M6-T9: a search STOPPED by [config.stop] -- the hook `--time-limit` drives -- ends its
   proof with `conclusion NONE`, and that proof is CHECKED. The stop here is a node
   counter, not a clock, so the lane is deterministic: the stop fires at the same node on
   every machine. What is asserted, and why each needs asserting:

   1. The run raises [Search.Stopped] and NOT an answer -- and the CONTROL (same model,
      no stop) does answer, so the stop really interrupted a search that had more to do.
   2. Learned constraints are on the page (the evidence a stopped run exists to keep),
      and the I-X2 audit (on) passed: every id the stopped solve received was deleted.
   3. veripb -c accepts it and says VERIFIED NO CONCLUSION.
   4. THE BREAK: the same proof with `conclusion NONE` replaced by `conclusion UNSAT` is
      REFUSED, in the checker's wording. Without this, (3) could be a checker that
      accepts anything over this file; with it, the stopped proof is known to claim no
      more than it derived -- the contradiction the full search reaches is not on it. *)
let m6_pigeons =
  (* 4 pigeons, 3 holes, 0/1 cells (D-0028: hardness from structure, never width). *)
  let b = Buffer.create 512 in
  for p = 1 to 4 do
    for h = 1 to 3 do
      Buffer.add_string b (Printf.sprintf "var 0..1: x%d%d :: output_var;\n" p h)
    done
  done;
  for p = 1 to 4 do
    Buffer.add_string b
      (Printf.sprintf "constraint int_lin_eq([1,1,1],[x%d1,x%d2,x%d3],1);\n" p p p)
  done;
  for h = 1 to 3 do
    Buffer.add_string b
      (Printf.sprintf "constraint int_lin_le([1,1,1,1],[x1%d,x2%d,x3%d,x4%d],1);\n" h h h
         h)
  done;
  Buffer.add_string b "solve satisfy;\n";
  Buffer.contents b

let m6_setup dir name src =
  let m = Baguette_flatzinc.Builder.of_string ~file:name src in
  let compiled = Baguette_flatzinc.Compile.compile m in
  let opb = Filename.concat dir (name ^ ".opb")
  and pbp = Filename.concat dir (name ^ ".pbp") in
  let encoding = compiled.Baguette_flatzinc.Compile.encoding in
  let oc = open_out opb in
  Encoding.write_opb encoding oc;
  close_out oc;
  let poc = open_out pbp in
  let writer = Writer.create ~audit:true poc in
  Encoding.start_proof encoding writer;
  let ctx = mk_ctx writer encoding in
  let check_asn assignment =
    let values = Array.make (Baguette_flatzinc.Model.nvars m) 0 in
    List.iter (fun (v, x) -> values.(Var.to_int v) <- x) assignment;
    Baguette_flatzinc.Model.check_assignment m values
  in
  (compiled, opb, pbp, poc, writer, ctx, check_asn)

let m6_veripb veripb dir opb pbp =
  let log = Filename.concat dir "m6.log" in
  let rc =
    Sys.command
      (Printf.sprintf "%s -c %s %s > %s 2>&1" (Filename.quote veripb) (Filename.quote opb)
         (Filename.quote pbp) (Filename.quote log))
  in
  (rc, read_file log)

let m6_says out needle =
  let hl = String.length out and nl = String.length needle in
  let rec go i = i + nl <= hl && (String.sub out i nl = needle || go (i + 1)) in
  go 0

let m6_after n =
  let k = ref 0 in
  fun () ->
    incr k;
    !k > n

let test_m6_time_limit () =
  match veripb_path () with
  | None ->
      incr failures;
      print_endline
        "FAIL M6-T9: veripb not found -- the stopped proofs were NOT checked. A missing \
         checker is a failure, never a skip."
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_m6" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      (* (1) control: unstopped, the pigeons are refuted. *)
      (let compiled, _, _, poc, _, ctx, check = m6_setup dir "ctl" m6_pigeons in
       let stats = Search.stats_create () in
       let r =
         Search.solve ~engine:compiled.Baguette_flatzinc.Compile.engine
           ~store:compiled.Baguette_flatzinc.Compile.store ~ctx ~check ~stats ()
       in
       close_out poc;
       check_bool_m6 "M6-T9 CONTROL: unstopped, 4 pigeons in 3 holes is UNSAT"
         (r = Search.Unsat);
       check_bool_m6
         (Printf.sprintf
            "M6-T9 CONTROL: ... and the full search takes more than the 6 nodes the \
             stopped run is allowed (%d)"
            stats.Search.nodes)
         (stats.Search.nodes > 6));
      (* (1)-(4) the stopped satisfaction run. *)
      (let compiled, opb, pbp, poc, writer, ctx, check = m6_setup dir "stop" m6_pigeons in
       let stats = Search.stats_create () in
       (* [m6_after] COUNTS its calls, so this lane asks for M6-T9's contract, the stop
          asked at node entry only, which is [stop_poll_runs = 0] (D-0136). It ran on the
          default config until M6-T23 (D-0149) added polls inside a conflict's trace and
          PB analysis: those ask a counting predicate more often, and on the default
          config this lane then stops inside the first conflict's trace instead of at the
          7th node. *)
       let config =
         { Search.default_config with Search.stop = m6_after 6; stop_poll_runs = 0 }
       in
       let r =
         match
           Search.solve ~engine:compiled.Baguette_flatzinc.Compile.engine
             ~store:compiled.Baguette_flatzinc.Compile.store ~ctx ~check ~stats ~config ()
         with
         | _ -> `Answered
         | exception Search.Stopped { best = None } -> `Stopped
         | exception Search.Stopped { best = Some _ } -> `Stopped_with_incumbent
       in
       let live = Writer.live_ids writer in
       close_out poc;
       check_bool_m6 "M6-T9: the stopped satisfaction run raises Stopped, no incumbent"
         (r = `Stopped);
       check_bool_m6
         "M6-T9: ... AT the 7th node: [stop] is asked on entry, after the node is counted"
         (stats.Search.nodes = 7);
       check_bool_m6
         (Printf.sprintf "M6-T9: ... having learned something to keep (%d learned)"
            stats.Search.n_learned)
         (stats.Search.n_learned > 0);
       check_bool_m6 "M6-T9: ... every id it received is deleted (I-X2, audit on)"
         (live = []);
       let proof = read_file pbp in
       check_bool_m6 "M6-T9: ... and the proof ENDS output NONE / conclusion NONE / end"
         (m6_says proof "output NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n");
       let rc, out = m6_veripb veripb dir opb pbp in
       check_bool_m6 "M6-T9: veripb -c accepts the stopped proof" (rc = 0);
       check_bool_m6 "M6-T9: ... and says VERIFIED NO CONCLUSION"
         (m6_says out "VERIFIED NO CONCLUSION");
       if rc <> 0 then print_endline out;
       (* (4) the break. *)
       let broken =
         let needle = "conclusion NONE ;" in
         let i =
           let rec find i =
             if i + String.length needle > String.length proof then 0
             else if String.sub proof i (String.length needle) = needle then i
             else find (i + 1)
           in
           find 0
         in
         String.sub proof 0 i ^ "conclusion UNSAT ;"
         ^ String.sub proof
             (i + String.length needle)
             (String.length proof - i - String.length needle)
       in
       let pbp2 = Filename.concat dir "broken.pbp" in
       let oc = open_out pbp2 in
       output_string oc broken;
       close_out oc;
       let rc2, out2 = m6_veripb veripb dir opb pbp2 in
       check_bool_m6
         "M6-T9 BREAK: the stopped proof with `conclusion UNSAT` in place of NONE is \
          REFUSED -- the stopped run's database is not already contradictory"
         (rc2 <> 0);
       check_bool_m6
         "M6-T9 BREAK: ... at full strength, the checker's own wording for an unproved \
          UNSAT claim"
         (m6_says out2 m6_unsat_wording);
       if not (m6_says out2 m6_unsat_wording) then print_endline out2);
      (* The optimisation run, stopped at the first node after its first incumbent. *)
      (let compiled, opb, pbp, poc, writer, ctx, check =
         m6_setup dir "opt" fz_optimisation_model
       in
       let objective =
         match compiled.Baguette_flatzinc.Compile.objective with
         | Some o -> o
         | None -> failwith "M6-T9: no objective"
       in
       let printed = ref [] in
       let config =
         { Search.default_config with Search.stop = (fun () -> !printed <> []) }
       in
       let r =
         match
           Search.optimise ~engine:compiled.Baguette_flatzinc.Compile.engine
             ~store:compiled.Baguette_flatzinc.Compile.store ~ctx ~check ~objective
             ~config
             ~on_solution:(fun a -> printed := a :: !printed)
             ()
         with
         | _ -> None
         | exception Search.Stopped { best } -> Some best
       in
       let live = Writer.live_ids writer in
       close_out poc;
       (match r with
       | Some (Some (_, v)) ->
           check_bool_m6
             (Printf.sprintf
                "M6-T9 opt: stopped with the incumbent it printed (%d), which is NOT the \
                 optimum 2 -- so the stop interrupted a search with more to do"
                v)
             (List.length !printed = 1 && v > 2)
       | _ ->
           check_bool_m6 "M6-T9 opt: the stopped run raises Stopped with an incumbent"
             false);
       check_bool_m6 "M6-T9 opt: every id deleted, the soli ids included (I-X2)"
         (live = []);
       let rc, out = m6_veripb veripb dir opb pbp in
       (* M6-T24 (D-0225): the declared floor and the incumbent, where it was NONE. *)
       let v = match r with Some (Some (_, v)) -> v | _ -> -1 in
       check_bool_m6 "M6-T9 opt: veripb -c accepts the stopped optimisation proof"
         (rc = 0 && m6_says out (Printf.sprintf "VERIFIED BOUNDS 0 <= obj <= %d" v));
       if rc <> 0 then print_endline out;
       (* THE BREAKS: a bound that was not derived and a value that was not found are both
          refused, so the line above is a claim the checker weighs. *)
       let proof = read_file pbp in
       let said = Printf.sprintf "conclusion BOUNDS 0 %d ;" v in
       let refuses claim wording =
         let i =
           let rec find i =
             if i + String.length said > String.length proof then
               failwith "M6-T24: no BOUNDS conclusion in the stopped proof"
             else if String.sub proof i (String.length said) = said then i
             else find (i + 1)
           in
           find 0
         in
         let pbp2 = Filename.concat dir "opt_broken.pbp" in
         let oc = open_out pbp2 in
         output_string oc
           (String.sub proof 0 i ^ claim
           ^ String.sub proof
               (i + String.length said)
               (String.length proof - i - String.length said));
         close_out oc;
         let rc, out = m6_veripb veripb dir opb pbp2 in
         if not (rc <> 0 && m6_says out wording) then print_endline out;
         rc <> 0 && m6_says out wording
       in
       check_bool_m6 "M6-T24 BREAK: a value never found is refused as the upper bound"
         (refuses
            (Printf.sprintf "conclusion BOUNDS 0 %d ;" (v - 1))
            (Printf.sprintf
               "The claimed upper bound of %d mismatches the best recorded upper bound \
                of %d."
               (v - 1) v));
       check_bool_m6 "M6-T24 BREAK: optimality of the incumbent is refused"
         (refuses
            (Printf.sprintf "conclusion BOUNDS %d %d ;" v v)
            "Constraint not syntactically implied by any constraint in the database."));
      List.iter
        (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ())
        (Array.to_list (Sys.readdir dir));
      try Sys.rmdir dir with _ -> ())

(* --------------------------------- M6-T21 / D-0136: the stop poll inside propagation *)

(* M6-T21: [config.stop] is also asked inside [Engine.propagate], after every
   [stop_poll_runs]-th completed propagator run, and a [true] there leaves through M6-T9's
   path. Here the poll is asked after EVERY run ([stop_poll_runs = 1]) and the stop is a
   predicate on the engine's own run counter, so where it lands is deterministic.

   What is asserted, and why each needs asserting:

   1. The run stops INSIDE propagation ([stats.stopped_in_propagation]) and with exactly
      [k] runs taken: the poll fires after the k-th run completes and nothing runs after
      it, which is the "never mid-run, never one more" half of the design.
   2. It stops past the root, with learned constraints on the page, so the conclusion has
      something real to sweep; every id is deleted (I-X2, audit on).
   3. veripb -c accepts the proof and says VERIFIED NO CONCLUSION: a HALF-PROPAGATED node
      concluded NONE is a valid proof.
   4. THE BREAK, as in M6-T9: `conclusion UNSAT` in its place is refused in the checker's
      wording, so (3) is not a checker accepting anything over this file.
   5. THE CONTROL: the same predicate with [stop_poll_runs = 0] (node entry only, M6-T9's
      contract) stops at a node ENTRY and only after MORE than [k] runs -- the node that
      crossed [k] ran on to its end. Without (5), (1) could be a stop that would have
      landed there anyway. *)
let test_m6_t21_stop_in_propagation () =
  match veripb_path () with
  | None ->
      incr failures;
      print_endline
        "FAIL M6-T21: veripb not found -- the stopped proofs were NOT checked. A missing \
         checker is a failure, never a skip."
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_m6t21" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let run ~name ~k ~poll =
        let compiled, opb, pbp, poc, writer, ctx, check = m6_setup dir name m6_pigeons in
        let engine = compiled.Baguette_flatzinc.Compile.engine in
        let stats = Search.stats_create () in
        let config =
          {
            Search.default_config with
            Search.stop = (fun () -> (Engine.counters engine).Engine.c_runs >= k);
            stop_poll_runs = poll;
          }
        in
        let stopped =
          match
            Search.solve ~engine ~store:compiled.Baguette_flatzinc.Compile.store ~ctx
              ~check ~stats ~config ()
          with
          | _ -> false
          | exception Search.Stopped { best = None } -> true
          | exception Search.Stopped { best = Some _ } -> false
        in
        let live = Writer.live_ids writer in
        close_out poc;
        (stopped, stats, (Engine.counters engine).Engine.c_runs, live, opb, pbp)
      in
      (* The first k whose stop lands strictly inside a node PAST the root, once something
         has been learned: a k that a node's propagation happens to end on is caught at
         the next entry instead, and a k inside the root's propagation leaves nothing on
         the page to sweep; neither is this lane's case. Deterministic, so the same k on
         every machine. *)
      let rec pick k =
        if k > 200 then None
        else
          let ((_, st, runs, _, _, _) as r) = run ~name:"t21" ~k ~poll:1 in
          if
            st.Search.stopped_in_propagation && runs = k && st.Search.nodes > 1
            && st.Search.n_learned > 0
          then Some (k, r)
          else pick (k + 1)
      in
      (match pick 1 with
      | None ->
          check_bool_m6
            "M6-T21: some k in 1..200 stops INSIDE propagation, past the root and after \
             a learned constraint, with exactly k runs taken"
            false
      | Some (k, (stopped, st, runs, live, opb, pbp)) ->
          check_bool_m6 "M6-T21: the stopped run raises Stopped, no incumbent" stopped;
          check_bool_m6
            (Printf.sprintf
               "M6-T21: ... INSIDE propagation, after exactly the k = %d-th run (%d \
                taken)"
               k runs)
            (st.Search.stopped_in_propagation && runs = k);
          check_bool_m6
            (Printf.sprintf
               "M6-T21: ... past the root, with learned constraints (%d nodes, %d \
                learned)"
               st.Search.nodes st.Search.n_learned)
            (st.Search.nodes > 1 && st.Search.n_learned > 0);
          check_bool_m6 "M6-T21: ... every id it received is deleted (I-X2, audit on)"
            (live = []);
          let proof = read_file pbp in
          check_bool_m6
            "M6-T21: ... and the proof ENDS output NONE / conclusion NONE / end"
            (m6_says proof
               "output NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n");
          let rc, out = m6_veripb veripb dir opb pbp in
          check_bool_m6
            "M6-T21: veripb -c accepts the proof of a run stopped mid-propagation, and \
             says VERIFIED NO CONCLUSION"
            (rc = 0 && m6_says out "VERIFIED NO CONCLUSION");
          if rc <> 0 then print_endline out;
          let needle = "conclusion NONE ;" in
          let i =
            let rec find i =
              if i + String.length needle > String.length proof then 0
              else if String.sub proof i (String.length needle) = needle then i
              else find (i + 1)
            in
            find 0
          in
          let broken =
            String.sub proof 0 i ^ "conclusion UNSAT ;"
            ^ String.sub proof
                (i + String.length needle)
                (String.length proof - i - String.length needle)
          in
          let pbp2 = Filename.concat dir "t21_broken.pbp" in
          let oc = open_out pbp2 in
          output_string oc broken;
          close_out oc;
          let rc2, out2 = m6_veripb veripb dir opb pbp2 in
          check_bool_m6
            "M6-T21 BREAK: `conclusion UNSAT` in place of NONE is REFUSED, at full \
             strength (the checker's own wording for an unproved UNSAT claim)"
            (rc2 <> 0 && m6_says out2 m6_unsat_wording);
          if not (m6_says out2 m6_unsat_wording) then print_endline out2;
          (* (5) the control. *)
          let stopped0, st0, runs0, live0, opb0, pbp0 = run ~name:"t21ctl" ~k ~poll:0 in
          check_bool_m6
            (Printf.sprintf
               "M6-T21 CONTROL: node entry only, the same stop lands at a node ENTRY and \
                after MORE than k = %d runs (%d)"
               k runs0)
            (stopped0 && (not st0.Search.stopped_in_propagation) && runs0 > k);
          check_bool_m6 "M6-T21 CONTROL: ... every id deleted (I-X2)" (live0 = []);
          let rc0, out0 = m6_veripb veripb dir opb0 pbp0 in
          check_bool_m6 "M6-T21 CONTROL: ... and veripb -c accepts it, NO CONCLUSION"
            (rc0 = 0 && m6_says out0 "VERIFIED NO CONCLUSION");
          if rc0 <> 0 then print_endline out0);
      List.iter
        (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ())
        (Array.to_list (Sys.readdir dir));
      try Sys.rmdir dir with _ -> ())

(* ------------------------------------- M7-T27 (b) / D-0123: the streamed .opb, end to end *)

(* The CLI's shape: [Encoding.row_sink] set to stream BEFORE [Compile.compile], the
   .opb written from the body file, the proof over it, and veripb over both. Holes, a
   disequality (an aux, renamed) and a bare bool, so that every header input of the
   streamed writer is exercised on the way to the checker; and the .opb compared byte
   for byte with the retained-rows compile of the same source, which is the path every
   file in test/expected/ came from. *)
let m7t27_src =
  "var {1,3,5}: x :: output_var;\n\
   var 0..4: y :: output_var;\n\
   var bool: b :: output_var;\n\
   constraint int_lin_le([1,-1],[x,y],1);\n\
   constraint int_ne(x, y);\n\
   constraint bool2int(b, y);\n\
   solve satisfy;\n"

let test_m7t27_streamed_proof_verifies () =
  match veripb_path () with
  | None ->
      incr failures;
      print_endline
        "FAIL M7-T27 (b): veripb not found, so the streamed .opb was NOT checked against \
         its proof. A missing checker is a failure, never a skip."
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_m7t27" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let rows = Filename.concat dir "streamed.opb.rows" in
      let saved = (Encoding.For_tests.default ()).Encoding.row_sink in
      Encoding.For_tests.update_default (fun c ->
          { c with Encoding.row_sink = Encoding.Stream_rows_to rows });
      let opb, pbp, outcome =
        Fun.protect
          ~finally:(fun () ->
            Encoding.For_tests.update_default (fun c ->
                { c with Encoding.row_sink = saved }))
          (fun () ->
            let opb, pbp, outcome = el_solve dir "streamed" m7t27_src in
            (opb, pbp, outcome))
      in
      check "M7-T27 (b) e2e: the scene is SAT"
        (match outcome with Search.Sat _ -> true | _ -> false);
      check "M7-T27 (b) e2e: the body file was consumed" (not (Sys.file_exists rows));
      let rc, out = m6_veripb veripb dir opb (Filename.concat dir "streamed.pbp") in
      check "M7-T27 (b) e2e: veripb VERIFIES the proof over the streamed .opb (I-X1)"
        (rc = 0);
      if rc <> 0 then print_endline out;
      ignore pbp;
      let opb_ref, _, _ = el_solve dir "retained" m7t27_src in
      check "M7-T27 (b) e2e: the ambient policy was restored"
        ((Encoding.For_tests.default ()).Encoding.row_sink = Encoding.Retain_rows);
      let streamed = read_file opb and retained = read_file opb_ref in
      check "M7-T27 (b) e2e: the streamed .opb is byte-identical to the retained one"
        (streamed = retained);
      if streamed <> retained then
        Printf.printf "  streamed:\n%s\n  retained:\n%s\n" streamed retained;
      check "M7-T27 (b) e2e: the renamed aux is in the header"
        (m6_says streamed "* name $ne0 -> _ne0\n");
      List.iter
        (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ())
        (Array.to_list (Sys.readdir dir));
      try Sys.rmdir dir with _ -> ())

(* ------------------------------------------------- M9-no-proof-T2: solving without a proof

   docs/DECISIONS.md D-0126 (the design) and D-0135 (what landed); docs/SPEC.md section 1's
   amended paragraph. `--no-proof` is a measurement instrument, and this is the ONLY unit
   test allowed to use it, beside the stdout-identity pass of scripts/run_model_tests.sh.
   Two lanes:

   (a) IN PROCESS, the id rule. The same three models compiled under [Retain_rows] with a
       real writer and under [Discard_rows] with the null writer ([Writer.create
       ~null:true]): the same answer, the same tree ([Search.stats]), the same
       [Encoding.For_tests.n_constraints] and [Encoding.cost], the same rung, hole and
       direct-encoding ids -- every id an [Explanation] can carry, D-0126's rule -- and
       FEWER deferred reasons materialised, which is what the mode is for.

   (b) THROUGH THE CLI, the files. `baguette M.fzn --no-proof` prints the bytes the proved
       run prints, exits as it exits, writes to stderr only what it is asked for and
       creates NO file: none beside the model, none in the temp directory. `--stats` says
       the run is unproved, `--time` counts zero emitted lines, and `--no-proof --proof` is
       refused with exit 2 before anything is opened. test/unit/dune declares bin/main.exe
       as a dependency of the test binaries, so `dune runtest` builds the solver this lane
       runs -- the stale-binary trap CLAUDE.md records does not reach it.

   The three models are test/models/ files verbatim: alldiff_const_sat (a direct encoding,
   so [start_proof] mints ids through the writer), backjump_deep_unsat (learning and
   backjumps, so [Learned.introduce] and [Retention] run through the null writer) and
   opt_min_sat (branch and bound, so `soli` and the conclusion do). *)

let m9_models =
  [
    ( "alldiff_const_sat",
      "var 1..3: p :: output_var;\n\
       var 1..3: q :: output_var;\n\
       constraint all_different_int([p, q, 2]);\n\
       constraint int_le(p, q);\n\
       solve satisfy;\n" );
    ( "backjump_deep_unsat",
      "var 0..1: p :: output_var;\n\
       var 0..1: q :: output_var;\n\
       var 0..1: r :: output_var;\n\
       var 0..3: x :: output_var;\n\
       var 0..3: y :: output_var;\n\
       constraint int_ne(x, y);\n\
       constraint int_eq(x, y);\n\
       solve satisfy;\n" );
    ( "opt_min_sat",
      "var 0..5: x :: output_var;\n\
       var 0..5: y :: output_var;\n\
       constraint int_lin_le([-1,-1],[x,y],-4);\n\
       constraint int_lin_le([1,-2],[x,y],0);\n\
       solve minimize y;\n" );
  ]

(* What the proved and the unproved run of one model must agree on. *)
type m9_run = {
  m9_answer : string; (* the outcome, rendered *)
  m9_tree : int list; (* nodes, decisions, conflicts, max_depth, skipped, learned, pb *)
  m9_n : int; (* Encoding.For_tests.n_constraints: ids minted by [commit] *)
  m9_cost : Encoding.cost;
  m9_ids : (string * int option) list; (* every id an Explanation can carry, by name *)
  m9_later : int; (* deferred reasons materialised during this solve (D-0124) *)
}

let m9_solve ~null name src =
  let saved = (Encoding.For_tests.default ()).Encoding.row_sink in
  Encoding.For_tests.update_default (fun c ->
      {
        c with
        Encoding.row_sink = (if null then Encoding.Discard_rows else Encoding.Retain_rows);
      });
  let m = Baguette_flatzinc.Builder.of_string ~file:name src in
  let compiled =
    Fun.protect
      ~finally:(fun () ->
        Encoding.For_tests.update_default (fun c -> { c with Encoding.row_sink = saved }))
      (fun () -> Baguette_flatzinc.Compile.compile m)
  in
  let enc = compiled.Baguette_flatzinc.Compile.encoding in
  let store = compiled.Baguette_flatzinc.Compile.store in
  let path = if null then Filename.null else Filename.temp_file "baguette_m9" ".pbp" in
  let oc = open_out path in
  let writer = Writer.create ~audit:(not null) ~null oc in
  Encoding.start_proof enc writer;
  let ctx = mk_ctx writer enc in
  let stats = Search.stats_create () in
  let check_asn assignment =
    let values = Array.make (Baguette_flatzinc.Model.nvars m) 0 in
    List.iter (fun (v, x) -> values.(Var.to_int v) <- x) assignment;
    Baguette_flatzinc.Model.check_assignment m values
  in
  let render asn =
    String.concat " "
      (List.map (fun (v, x) -> Printf.sprintf "%s=%d" (Store.name store v) x) asn)
  in
  let later0 = Baguette_core.Counters.c.materialisations in
  let answer =
    match compiled.Baguette_flatzinc.Compile.objective with
    | None -> (
        match
          Search.solve ~engine:compiled.Baguette_flatzinc.Compile.engine ~store ~ctx
            ~check:check_asn ~stats ?order:compiled.Baguette_flatzinc.Compile.order ()
        with
        | Search.Sat asn -> "SAT " ^ render asn
        | Search.Unsat -> "UNSAT")
    | Some objective -> (
        let printed = ref [] in
        match
          Search.optimise ~engine:compiled.Baguette_flatzinc.Compile.engine ~store ~ctx
            ~check:check_asn ~stats ~objective
            ?order:compiled.Baguette_flatzinc.Compile.order
            ~on_solution:(fun asn -> printed := render asn :: !printed)
            ()
        with
        | Search.Opt (asn, v) ->
            Printf.sprintf "OPT %d %s [%s]" v (render asn)
              (String.concat "; " (List.rev !printed))
        | Search.Opt_unsat -> "OPT_UNSAT")
  in
  let later = Baguette_core.Counters.c.materialisations - later0 in
  close_out oc;
  if not null then Sys.remove path;
  let ids =
    List.concat_map
      (fun x ->
        let lo, hi = Encoding.domain enc x in
        List.concat_map
          (fun v ->
            [
              (Printf.sprintf "rung %s>=%d" x v, Encoding.consistency_id enc x v);
              (Printf.sprintf "hole %s<>%d" x v, Encoding.For_tests.hole_id enc x v);
              (Printf.sprintf "direct-lo %s=%d" x v, Encoding.direct_lo_id enc x v);
              (Printf.sprintf "direct-hi %s=%d" x v, Encoding.direct_hi_id enc x v);
              (Printf.sprintf "direct-fwd %s=%d" x v, Encoding.direct_fwd_id enc x v);
            ])
          (List.init (max 0 (hi - lo + 1)) (fun i -> lo + i))
        @ [ (Printf.sprintf "at-least-one %s" x, Encoding.at_least_one_id enc x) ])
      (Encoding.For_tests.vars enc)
  in
  {
    m9_answer = answer;
    m9_tree =
      [
        stats.Search.nodes;
        stats.Search.decisions;
        stats.Search.conflicts;
        stats.Search.max_depth;
        stats.Search.skipped;
        stats.Search.n_learned;
        stats.Search.n_pb_learned;
      ];
    m9_n = Encoding.For_tests.n_constraints enc;
    m9_cost = Encoding.cost enc;
    m9_ids = ids;
    m9_later = later;
  }

let m9_ints xs = String.concat "," (List.map string_of_int xs)
let m9_opt = function None -> "-" | Some i -> string_of_int i

let test_m9_no_proof_in_process () =
  List.iter
    (fun (name, src) ->
      let tag = "M9-no-proof-T2 (a) " ^ name in
      let p = m9_solve ~null:false name src in
      let n = m9_solve ~null:true name src in
      check
        (tag ^ ": the same answer with and without a proof")
        (p.m9_answer = n.m9_answer);
      if p.m9_answer <> n.m9_answer then
        Printf.printf "  proved: %s\n  no-proof: %s\n" p.m9_answer n.m9_answer;
      check
        (tag
       ^ ": the same tree -- nodes, decisions, conflicts, depth, skipped, learned, pb")
        (p.m9_tree = n.m9_tree);
      if p.m9_tree <> n.m9_tree then
        Printf.printf "  proved: %s\n  no-proof: %s\n" (m9_ints p.m9_tree)
          (m9_ints n.m9_tree);
      check
        (tag ^ ": the same number of ids minted by Encoding.commit (D-0126 rule 1)")
        (p.m9_n = n.m9_n);
      check (tag ^ ": the same Encoding.cost") (p.m9_cost = n.m9_cost);
      check
        (tag ^ ": every rung, hole and direct-encoding id identical (D-0126's id rule)")
        (p.m9_ids = n.m9_ids);
      if p.m9_ids <> n.m9_ids then
        List.iter2
          (fun (k, a) (_, b) ->
            if a <> b then
              Printf.printf "  %s: proved %s, no-proof %s\n" k (m9_opt a) (m9_opt b))
          p.m9_ids n.m9_ids;
      if name = "alldiff_const_sat" then
        check
          (tag
         ^ ": the direct encoding WAS minted through the null writer (the control: \
            start_proof ran, D-0126 rule 2)")
          (List.exists
             (fun (k, v) ->
               String.length k > 7 && String.sub k 0 7 = "direct-" && v <> None)
             n.m9_ids);
      check
        (Printf.sprintf
           "%s: --no-proof materialises no more deferred reasons than the proved run (%d \
            vs %d)"
           tag n.m9_later p.m9_later)
        (n.m9_later <= p.m9_later);
      if name <> "alldiff_const_sat" then
        check
          (tag
         ^ ": ...and strictly fewer: the trace's per-entry materialisations are gone \
            (D-0124, D-0126)")
          (n.m9_later < p.m9_later))
    m9_models

(* bin/main.exe, found above the test's own cwd (dune runs a test in
   _build/default/test/unit, and _build/default/bin/main.exe is two levels up). *)
let m9_binary () =
  let exe = Filename.concat "bin" "main.exe" in
  let rec up d n =
    if n > 6 then None
    else
      let p = Filename.concat d exe in
      if Sys.file_exists p then Some p
      else up (Filename.concat d Filename.parent_dir_name) (n + 1)
  in
  up (Sys.getcwd ()) 0

(* Run the solver with [args] from inside [cwd]; return (exit code, stdout, stderr) and
   leave [cwd] as it was apart from what the solver itself created. *)
let m9_run ?tmpdir binary ~cwd args =
  let out = Filename.concat cwd "out" and err = Filename.concat cwd "err" in
  let env =
    match tmpdir with None -> "" | Some d -> "TMPDIR=" ^ Filename.quote d ^ " "
  in
  let rc =
    Sys.command
      (Printf.sprintf "cd %s && %s%s %s > %s 2> %s" (Filename.quote cwd) env
         (Filename.quote binary) args (Filename.quote out) (Filename.quote err))
  in
  let o = read_file out and e = read_file err in
  Sys.remove out;
  Sys.remove err;
  (rc, o, e)

(* The temp directory a run sees: its own, empty, so "--no-proof opened no temp file" is
   a statement about THIS run and not about whatever the other test binaries dune runs in
   parallel create and delete in the shared one. Until M9-no-proof-T5 the CLI opened its
   proof channel without --proof with [Filename.temp_file], which honours TMPDIR; it no
   longer opens any temp file, and the check stays as the guard that it does not. *)
let m9_fresh_dir parent name =
  let d = Filename.concat parent name in
  Sys.mkdir d 0o700;
  d

let rec m9_rm_rf p =
  if Sys.is_directory p then (
    Array.iter (fun f -> m9_rm_rf (Filename.concat p f)) (Sys.readdir p);
    Sys.rmdir p)
  else Sys.remove p

(* D-0290: `--proof-comments` through the CLI. The .opb gains the reader comments (a bits
   variable's offset, a linear row over the integers), the checker accepts it, and the
   .pbp, stdout and the .opb with its comment lines removed are the bytes of the run
   without the switch. *)
let test_d0290_opb_comments_cli () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline "FAIL D-0290: bin/main.exe was not found above the test's cwd"
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0290" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let oc = open_out (Filename.concat dir "m.fzn") in
      output_string oc
        "var 1000..1007: x :: output_var;\n\
         var 1000..1003: y :: output_var;\n\
         var -3..2: z :: output_var;\n\
         constraint int_lin_le([1,1],[x,y],2005);\n\
         constraint int_lin_le([2,-1],[z,x],-1000);\n\
         solve maximize z;\n";
      close_out oc;
      let run pre flag =
        let rc =
          Sys.command
            (Printf.sprintf "cd %s && %s m.fzn %s --proof %s > %s.out 2> %s.err"
               (Filename.quote dir) (Filename.quote binary) flag pre pre pre)
        in
        let file ext = read_file (Filename.concat dir (pre ^ ext)) in
        (rc, file ".out", file ".opb", file ".pbp")
      in
      let rc0, out0, opb0, pbp0 = run "off" "" in
      let rc1, out1, opb1, pbp1 = run "on" "--proof-comments" in
      check "D-0290 cli: both runs exit 0" (rc0 = 0 && rc1 = 0);
      check "D-0290 cli: the same stdout and the same .pbp" (out0 = out1 && pbp0 = pbp1);
      let lines s = String.split_on_char '\n' s in
      let has l = List.mem l (lines opb1) in
      check "D-0290 cli: x's offset is written"
        (has "* x = 1000 + 1 x_bit_0 + 2 x_bit_1 + 4 x_bit_2, in 1000..1007");
      check "D-0290 cli: z's negative offset is written"
        (has "* z = -3 + 1 z_bit_0 + 2 z_bit_1 + 4 z_bit_2, in -3..2");
      check "D-0290 cli: the linear row over the integers" (has "* x + y <= 2005");
      let notes = List.filter (fun l -> not (List.mem l (lines opb0))) (lines opb1) in
      check "D-0290 cli: every added line is a comment, and nothing else moved"
        (List.for_all (fun l -> String.starts_with ~prefix:"* " l) notes
        && List.filter (fun l -> not (List.mem l notes)) (lines opb1) = lines opb0);
      (match veripb_path () with
      | Some v ->
          let vrc, log =
            m6_veripb v dir (Filename.concat dir "on.opb") (Filename.concat dir "on.pbp")
          in
          check "D-0290 cli: veripb accepts the commented .opb" (vrc = 0);
          if vrc <> 0 then print_endline log
      | None ->
          incr failures;
          print_endline "FAIL D-0290: veripb not found -- the proof was NOT checked");
      m9_rm_rf dir

(* D-0272: `--e2e` states all_different by PAIRWISE rows whatever BAGUETTE_ALLDIFF_ROWS
   says, because the end-to-end prefix derives baguette's rows from cake_pb_cp's pairwise
   statement, and says so ONCE on stderr. A model with two all_different scopes, solved
   with --e2e under `amo` and under `pairs`: both exit 0, the `amo` run's stderr holds the
   line exactly once (the `pairs` run's not at all), and the .opb, the .pbp (prefix
   included) and stdout are the same bytes. *)
let test_d0272_e2e_takes_pairs () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline "FAIL D-0272: bin/main.exe was not found above the test's cwd"
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0272" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let fzn = Filename.concat dir "m.fzn" in
      let oc = open_out fzn in
      output_string oc
        "var 1..3: x :: output_var;\n\
         var 1..3: y :: output_var;\n\
         var 1..3: z :: output_var;\n\
         var 2..4: w :: output_var;\n\
         constraint all_different_int([x, y, z]);\n\
         constraint all_different_int([y, w]);\n\
         solve satisfy;\n";
      close_out oc;
      let run rows =
        let out = Filename.concat dir (rows ^ ".stdout")
        and err = Filename.concat dir (rows ^ ".stderr") in
        let rc =
          Sys.command
            (Printf.sprintf
               "cd %s && BAGUETTE_ALLDIFF_ROWS=%s %s m.fzn --proof %s --e2e > %s 2> %s"
               (Filename.quote dir) rows (Filename.quote binary) rows (Filename.quote out)
               (Filename.quote err))
        in
        (rc, read_file out, read_file err)
      in
      let rc_a, out_a, err_a = run "amo" in
      let rc_p, out_p, err_p = run "pairs" in
      let line = "--e2e: all_different is stated by pairwise rows" in
      let count hay =
        let n = ref 0 and k = String.length line in
        for i = 0 to String.length hay - k do
          if String.sub hay i k = line then incr n
        done;
        !n
      in
      let file f = read_file (Filename.concat dir f) in
      check "D-0272: --e2e under amo exits 0 (no refusal)" (rc_a = 0);
      check "D-0272: --e2e under pairs exits 0" (rc_p = 0);
      check "D-0272: the amo run says once that --e2e takes pairs" (count err_a = 1);
      check "D-0272: the pairs run says nothing" (count err_p = 0);
      check "D-0272: same .opb under amo and pairs with --e2e"
        (file "amo.opb" = file "pairs.opb");
      check "D-0272: same .pbp under amo and pairs with --e2e"
        (file "amo.pbp" = file "pairs.pbp");
      check "D-0272: same stdout" (out_a = out_p && out_a <> "");
      m9_rm_rf dir

(* D-0396: BAGUETTE_INVERSE_AMO=on gives the all_different an `inverse` implies one
   at-most-one line per shared value, derived from the channel rows. Each line is pinned
   to the row it must say by the CHECKER: after the block of `pol` lines the run writes,
   one `ia sum_{x in P_v} ~x_eq_v >= K_v - 1 : @line ;` per value is inserted (syntactic
   implication from that line alone, PROOF-FORMAT section 2a), and veripb must accept the
   whole proof. A line that derived anything weaker (a lost rounding, a missing rung, an
   end axiom on the wrong literal) is refused at its `ia`. The negative control asks one
   line for K_v instead of K_v - 1 and must be refused at that `ia`. Six models: the gaps
   (holders whose indices skip values, bridged by the other cell's rungs, and holders above
   the other cell's range), a constant other cell and a holder below the range, the two end
   axioms with a holder declared at the value, a singleton other cell with set domains, and
   the two fallbacks (`--stats` counts them): a value outside the other index set, and a
   variable in both arrays. The lines come G's scope first: compile.ml's
   [stage2 `F f @ stage2 `G g] evaluates its right operand first, as the pairwise lemmas'
   registration always did. *)
type d0396_cell = R of int * int | S of int list | C of int

let test_d0396_inverse_amo_exact () =
  match (m9_binary (), veripb_path ()) with
  | None, _ ->
      incr failures;
      print_endline "FAIL D-0396: bin/main.exe was not found above the test's cwd"
  | _, None ->
      incr failures;
      print_endline "FAIL D-0396: veripb not found -- the proofs were NOT checked"
  | Some binary, Some veripb ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0396" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let hull = function
        | R (a, b) -> (a, b)
        | S l -> (List.hd l, List.nth l (List.length l - 1))
        | C k -> (k, k)
      in
      let names pre cells = List.mapi (fun k _ -> Printf.sprintf "%s%d" pre k) cells in
      let fzn ~fmin ~f ~gmin ~g ~extra =
        let decl pre cells =
          String.concat ""
            (List.mapi
               (fun k c ->
                 match c with
                 | R (a, b) ->
                     Printf.sprintf "var %d..%d: %s%d :: output_var;\n" a b pre k
                 | S l ->
                     Printf.sprintf "var {%s}: %s%d :: output_var;\n"
                       (String.concat "," (List.map string_of_int l))
                       pre k
                 | C _ -> "")
               cells)
        in
        let arr pre cells =
          String.concat ","
            (List.mapi
               (fun k c ->
                 match c with C v -> string_of_int v | _ -> Printf.sprintf "%s%d" pre k)
               cells)
        in
        "predicate baguette_inverse(array [int] of var int: f,int: fmin,array [int] of \
         var int: g,int: gmin);\n" ^ decl "a" f ^ decl "b" g
        ^ Printf.sprintf "constraint baguette_inverse([%s],%d,[%s],%d);\n" (arr "a" f)
            fmin (arr "b" g) gmin
        ^ extra ^ "solve satisfy;\n"
      in
      (* The expected lines of one scope (the array's variable cells), value by value. *)
      let expected pre cells =
        let held =
          List.concat
            (List.map2
               (fun n c -> match c with C _ -> [] | c -> [ (n, hull c) ])
               (names pre cells) cells)
        in
        let lo = List.fold_left (fun m (_, (a, _)) -> min m a) max_int held
        and hi = List.fold_left (fun m (_, (_, b)) -> max m b) min_int held in
        List.filter_map
          (fun v ->
            let p = List.filter (fun (_, (a, b)) -> a <= v && v <= b) held in
            if List.length p < 2 then None
            else
              Some
                ( String.concat ""
                    (List.map (fun (n, _) -> Printf.sprintf "+1 ~%s_eq_%d " n v) p),
                  List.length p ))
          (List.init (max 0 (hi - lo + 1)) (fun k -> lo + k))
      in
      let run tag ~fmin ~f ~gmin ~g ?(extra = "") ?src ~stats () =
        let src = match src with Some s -> s | None -> fzn ~fmin ~f ~gmin ~g ~extra in
        let oc = open_out (Filename.concat dir (tag ^ ".fzn")) in
        output_string oc src;
        close_out oc;
        let rc =
          Sys.command
            (Printf.sprintf
               "cd %s && BAGUETTE_INVERSE_AMO=on BAGUETTE_SAT_PROOF=full %s %s.fzn \
                --stats --proof-comments --proof %s > %s.out 2> %s.err"
               (Filename.quote dir) (Filename.quote binary) tag tag tag tag)
        in
        check (Printf.sprintf "D-0396 %s: the solver exits 0" tag) (rc = 0);
        let err = read_file (Filename.concat dir (tag ^ ".err")) in
        check
          (Printf.sprintf "D-0396 %s: --stats says `%s`" tag stats)
          (m6_says err stats);
        let lines =
          Array.of_list
            (String.split_on_char '\n' (read_file (Filename.concat dir (tag ^ ".pbp"))))
        in
        let at = ref (-1) in
        Array.iteri
          (fun i l ->
            if !at < 0 && m6_says l "from the channel rows (D-0396)" then at := i)
          lines;
        let rec block i acc =
          if i < Array.length lines && m6_says lines.(i) " pol " && lines.(i).[0] = '@'
          then block (i + 1) (List.hd (String.split_on_char ' ' lines.(i)) :: acc)
          else (i, List.rev acc)
        in
        if !at < 0 then (lines, Array.length lines, [])
        else
          let stop, labels = block (!at + 1) [] in
          (lines, stop, labels)
      in
      let verify ?(opb_of = "") tag lines stop claims =
        let ia =
          List.map (fun (body, label) -> Printf.sprintf "ia %s: %s ;" body label) claims
        in
        let out =
          Array.to_list (Array.sub lines 0 stop)
          @ ia
          @ Array.to_list (Array.sub lines stop (Array.length lines - stop))
        in
        let pbp = Filename.concat dir (tag ^ ".ia.pbp") in
        let oc = open_out pbp in
        output_string oc (String.concat "\n" out);
        close_out oc;
        let opb = if opb_of = "" then tag else opb_of in
        m6_veripb veripb dir (Filename.concat dir (opb ^ ".opb")) pbp
      in
      let exact tag ~fmin ~f ~gmin ~g ?extra ?src ?want () =
        let lines, stop, labels =
          run tag ~fmin ~f ~gmin ~g ?extra ?src
            ~stats:"2 scopes inverse's all_different with per-value lines, 0 kept" ()
        in
        let want =
          match want with Some w -> w | None -> expected "b" g @ expected "a" f
        in
        check
          (Printf.sprintf "D-0396 %s: one line per shared value of each scope (%d)" tag
             (List.length want))
          (List.length labels = List.length want);
        if List.length labels = List.length want then (
          let claims =
            List.map2
              (fun (t, k) l -> (Printf.sprintf "%s>= %d" t (k - 1), l))
              want labels
          in
          let rc, log = verify tag lines stop claims in
          check
            (Printf.sprintf
               "D-0396 %s: veripb accepts every line's `ia` of its at-most-one" tag)
            (rc = 0);
          if rc <> 0 then print_endline log;
          (labels, want, lines, stop))
        else (labels, want, lines, stop)
      in
      ignore
        (exact "gaps" ~fmin:0
           ~f:[ R (10, 11); R (12, 14); R (10, 11); R (12, 14); R (10, 11) ]
           ~gmin:10
           ~g:(List.init 5 (fun _ -> R (0, 4)))
           ());
      let labels, want, lines, stop =
        exact "const" ~fmin:1
          ~f:[ R (3, 5); R (2, 4); R (1, 5); R (2, 4); R (2, 4) ]
          ~gmin:1
          ~g:[ R (1, 5); R (1, 5); C 1; R (2, 5); R (1, 5) ]
          ()
      in
      ignore
        (exact "ends" ~fmin:1
           ~f:[ R (3, 5); R (1, 4); R (1, 4); R (2, 2); R (5, 5) ]
           ~gmin:1
           ~g:[ R (2, 3); R (1, 5); C 1; R (1, 4); R (1, 5) ]
           ~extra:"constraint int_lin_le([1,-1],[a2,a1],-1);\n" ());
      ignore
        (exact "single" ~fmin:1
           ~f:[ S [ 1; 3 ]; R (1, 3); R (2, 3) ]
           ~gmin:1
           ~g:[ R (1, 3); R (2, 2); R (1, 3) ]
           ());
      (* The negative control, on const's value 2 of f (holders 2..5, three of them inside
         g[2]'s range, so the line's degree is exactly K - 1): asked for K, refused. *)
      (match (labels, want) with
      | _ :: _, _ :: _ ->
          let nb =
            List.length (expected "b" [ R (1, 5); R (1, 5); C 1; R (2, 5); R (1, 5) ])
          in
          let t, k = List.nth want nb and l = List.nth labels nb in
          let rc, log =
            verify ~opb_of:"const" "const-neg" lines stop
              [ (Printf.sprintf "%s>= %d" t k, l) ]
          in
          check
            "D-0396 const: the control -- the same line asked for K_v is refused at its \
             ia"
            (rc <> 0 && m6_says log "Checking error at" && m6_says log "ia.pbp:")
      | _ -> check "D-0396 const: lines to control" false);
      (* The fallbacks: no line for the scope they concern, `--stats` counts it kept. *)
      ignore
        (run "outside" ~fmin:1
           ~f:[ R (1, 3); R (1, 3) ]
           ~gmin:1
           ~g:[ R (1, 2); R (1, 2) ]
           ~stats:"1 scopes inverse's all_different with per-value lines, 1 kept" ());
      (* An involution, the same array on both sides: per-value lines on both (identical)
         scopes, each x_k a holder of its own index k + 1. *)
      let inv = [ R (1, 4); R (1, 3); S [ 1; 3; 4 ]; R (2, 4) ] in
      ignore
        (exact "involution" ~fmin:1 ~f:[] ~gmin:1 ~g:[]
           ~src:
             "predicate baguette_inverse(array [int] of var int: f,int: fmin,array [int] \
              of var int: g,int: gmin);\n\
              var 1..4: x0 :: output_var;\n\
              var 1..3: x1 :: output_var;\n\
              var {1,3,4}: x2 :: output_var;\n\
              var 2..4: x3 :: output_var;\n\
              constraint baguette_inverse([x0,x1,x2,x3],1,[x0,x1,x2,x3],1);\n\
              solve satisfy;\n"
           ~want:(expected "x" inv @ expected "x" inv)
           ());
      (* Shared variables in other positions: no line, both scopes kept pairwise. *)
      ignore
        (run "shared" ~fmin:1 ~f:[] ~gmin:1 ~g:[]
           ~src:
             "predicate baguette_inverse(array [int] of var int: f,int: fmin,array [int] \
              of var int: g,int: gmin);\n\
              var 1..3: a :: output_var;\n\
              var 1..3: b :: output_var;\n\
              var 1..3: c :: output_var;\n\
              constraint baguette_inverse([a,b,c],1,[b,a,c],1);\n\
              solve satisfy;\n"
           ~stats:"0 scopes inverse's all_different with per-value lines, 2 kept" ());
      List.iter
        (fun t ->
          let rc, log =
            m6_veripb veripb dir
              (Filename.concat dir (t ^ ".opb"))
              (Filename.concat dir (t ^ ".pbp"))
          in
          check (Printf.sprintf "D-0396 %s: the fallback's proof verifies" t) (rc = 0);
          if rc <> 0 then print_endline log)
        [ "outside"; "shared" ];
      m9_rm_rf dir

(* D-0272 amendment: the size rule of `auto`, pinned at its boundary. One all_different over
   x, y, z in 1..3 has a pairwise table of 3 pairs x 3 shared values = 9 rows. With the
   threshold lowered to 9 by BAGUETTE_ALLDIFF_T (the test-only knob, so no test declares a
   wide domain) `auto` must give the pairwise rows, the .opb of BAGUETTE_ALLDIFF_ROWS=pairs
   byte for byte; at 8, the per-value rows, the .opb of BAGUETTE_ALLDIFF_ROWS=amo byte for
   byte; `auto` with no override (the real threshold is far above 9), the pairwise rows.
   With no setting at all, the default since D-0385, the per-value rows (D-0385 took the
   default from `auto` to `amo`). Both forms' proofs are verified. *)
let test_d0272_auto_boundary () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline
        "FAIL D-0272 amendment: bin/main.exe was not found above the test's cwd"
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0272auto" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let oc = open_out (Filename.concat dir "m.fzn") in
      output_string oc
        "var 1..3: x :: output_var;\n\
         var 1..3: y :: output_var;\n\
         var 1..3: z :: output_var;\n\
         var 0..1: b :: output_var;\n\
         constraint all_different_int([x, y, z]);\n\
         constraint int_lin_le([1, -1], [x, y], -1);\n\
         solve satisfy;\n";
      close_out oc;
      let run name env =
        let rc =
          Sys.command
            (Printf.sprintf
               "cd %s && env -u BAGUETTE_ALLDIFF_ROWS -u BAGUETTE_ALLDIFF_T %s %s m.fzn \
                --proof %s > %s.out 2> %s.err"
               (Filename.quote dir) env (Filename.quote binary) name name name)
        in
        (rc, read_file (Filename.concat dir (name ^ ".opb")))
      in
      let rc_p, opb_p = run "pairs" "BAGUETTE_ALLDIFF_ROWS=pairs" in
      let rc_a, opb_a = run "amo" "BAGUETTE_ALLDIFF_ROWS=amo" in
      let rc_9, opb_9 = run "t9" "BAGUETTE_ALLDIFF_ROWS=auto BAGUETTE_ALLDIFF_T=9" in
      let rc_8, opb_8 = run "t8" "BAGUETTE_ALLDIFF_ROWS=auto BAGUETTE_ALLDIFF_T=8" in
      let rc_u, opb_u = run "auto" "BAGUETTE_ALLDIFF_ROWS=auto" in
      let rc_d, opb_d = run "dflt" "" in
      check "D-0272 amendment: every run exits 0"
        (List.for_all (( = ) 0) [ rc_p; rc_a; rc_9; rc_8; rc_u; rc_d ]);
      check "D-0272 amendment: the two forms differ on this model (the test can see them)"
        (opb_p <> opb_a);
      check
        "D-0272 amendment: under `auto` a table of 9 rows at threshold 9 gets the \
         pairwise rows"
        (opb_9 = opb_p);
      check
        "D-0272 amendment: under `auto` a table of 9 rows at threshold 8 gets the \
         per-value rows"
        (opb_8 = opb_a);
      check
        "D-0272 amendment: `auto` at the default threshold gives this small table the \
         pairwise rows"
        (opb_u = opb_p);
      check "D-0385: with no setting (the default `amo`) the per-value rows"
        (opb_d = opb_a);
      (match veripb_path () with
      | None ->
          incr failures;
          print_endline
            "FAIL D-0272 amendment: veripb not found -- the proofs were NOT checked"
      | Some veripb ->
          List.iter
            (fun n ->
              let rc, log =
                m6_veripb veripb dir
                  (Filename.concat dir (n ^ ".opb"))
                  (Filename.concat dir (n ^ ".pbp"))
              in
              check
                (Printf.sprintf "D-0272 amendment: veripb accepts the %s proof" n)
                (rc = 0);
              if rc <> 0 then print_endline log)
            [ "t9"; "t8" ]);
      m9_rm_rf dir

(* D-0276: BAGUETTE_ARITH_SPLIT=bits, the binary case split of int_times and int_div, on
   small models, the threshold lowered by BAGUETTE_ARITH_BITS_ABOVE (the test-only knob,
   so no test declares a wide domain). For each model and setting: the answer (SAT with
   the relation holding, or UNSAT) is the values split's, veripb accepts the proof, and
   the .opb says which form was posted: the default and `bits` at or above the width give
   the values split byte for byte, `bits` below it a different .opb. A Boolean product
   takes the binary form at the default threshold and has no auxiliary at all. *)
let test_d0276_arith_split () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline "FAIL D-0276: bin/main.exe was not found above the test's cwd"
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0276" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let models =
        [
          ( "times_sat",
            "var -3..3: x :: output_var;\n\
             var 0..5: y :: output_var;\n\
             var -15..15: z :: output_var;\n\
             constraint int_times(x, y, z);\n\
             constraint int_le(4, z);\n\
             solve satisfy;\n",
            5 );
          ( "times_unsat",
            "var 2..5: x :: output_var;\n\
             var 2..5: y :: output_var;\n\
             var 0..30: z :: output_var;\n\
             constraint int_times(x, y, z);\n\
             constraint int_eq(z, 7);\n\
             solve satisfy;\n",
            3 );
          ( "div_sat",
            "var -7..7: x :: output_var;\n\
             var -3..4: y :: output_var;\n\
             var -7..7: q :: output_var;\n\
             constraint int_div(x, y, q);\n\
             constraint int_le(5, x);\n\
             constraint int_le(y, -2);\n\
             solve satisfy;\n",
            7 );
          ( "div_unsat",
            "var -7..7: x :: output_var;\n\
             var -3..4: y :: output_var;\n\
             var -7..7: q :: output_var;\n\
             constraint int_div(x, y, q);\n\
             constraint int_eq(x, -7);\n\
             constraint int_eq(q, 3);\n\
             solve satisfy;\n",
            7 );
          ( "boolprod",
            "var 0..1: x :: output_var;\n\
             var 0..1: y :: output_var;\n\
             var 0..1: z :: output_var;\n\
             constraint int_times(x, y, z);\n\
             constraint int_eq(z, 1);\n\
             solve satisfy;\n",
            1 );
        ]
      in
      let veripb = veripb_path () in
      if veripb = None then (
        incr failures;
        print_endline "FAIL D-0276: veripb not found -- the proofs were NOT checked");
      List.iter
        (fun (name, text, width) ->
          let oc = open_out (Filename.concat dir (name ^ ".fzn")) in
          output_string oc text;
          close_out oc;
          let run tag env =
            let pre = name ^ "_" ^ tag in
            let rc =
              Sys.command
                (Printf.sprintf
                   "cd %s && env -u BAGUETTE_ARITH_SPLIT -u BAGUETTE_ARITH_BITS_ABOVE %s \
                    %s %s.fzn --proof %s > %s.out 2> %s.err"
                   (Filename.quote dir) env (Filename.quote binary) name pre pre pre)
            in
            let file ext = read_file (Filename.concat dir (pre ^ ext)) in
            (match veripb with
            | Some v ->
                let vrc, log =
                  m6_veripb v dir
                    (Filename.concat dir (pre ^ ".opb"))
                    (Filename.concat dir (pre ^ ".pbp"))
                in
                check (Printf.sprintf "D-0276: veripb accepts %s" pre) (vrc = 0);
                if vrc <> 0 then print_endline log
            | None -> ());
            (rc, file ".out", file ".opb")
          in
          let rc_v, out_v, opb_v = run "values" "" in
          let rc_at, _, opb_at =
            run "at"
              (Printf.sprintf "BAGUETTE_ARITH_SPLIT=bits BAGUETTE_ARITH_BITS_ABOVE=%d"
                 width)
          in
          let rc_b, out_b, opb_b =
            run "below"
              (Printf.sprintf "BAGUETTE_ARITH_SPLIT=bits BAGUETTE_ARITH_BITS_ABOVE=%d"
                 (width - 1))
          in
          let rc_d, _, opb_d = run "dflt" "BAGUETTE_ARITH_SPLIT=bits" in
          let unsat out =
            let k = "=====UNSATISFIABLE=====" in
            let n = String.length k in
            let rec go i =
              i + n <= String.length out && (String.sub out i n = k || go (i + 1))
            in
            go 0
          in
          check
            (Printf.sprintf "D-0276: %s, every run exits 0" name)
            (List.for_all (( = ) 0) [ rc_v; rc_at; rc_b; rc_d ]);
          check
            (Printf.sprintf "D-0276: %s, the binary split gives the same verdict" name)
            (unsat out_v = unsat out_b && out_v <> "" && out_b <> "");
          check
            (Printf.sprintf "D-0276: %s, the binary split's .opb differs" name)
            (opb_b <> opb_v);
          if width > 1 then (
            check
              (Printf.sprintf
                 "D-0276: %s, bits at the width is the values split, byte for byte" name)
              (opb_at = opb_v);
            check
              (Printf.sprintf
                 "D-0276: %s, bits at the default threshold is the values split" name)
              (opb_d = opb_v))
          else
            check
              "D-0276: a Boolean product takes the binary form by default, no auxiliary"
              (opb_d = opb_b
              &&
              let k = "X_INTRODUCED_arith" in
              let n = String.length k in
              let rec go i =
                i + n <= String.length opb_d && (String.sub opb_d i n = k || go (i + 1))
              in
              not (go 0)))
        models;
      m9_rm_rf dir

let test_m9_no_proof_cli () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline
        "FAIL M9-no-proof-T2 (b): bin/main.exe was not found above the test's cwd, so \
         the CLI lane was NOT run. Build bin/ first (`dune build bin/`); test/unit/dune \
         declares the dependency, so under `dune runtest` this cannot happen."
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_m9cli" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      List.iter
        (fun (name, src) ->
          let tag = "M9-no-proof-T2 (b) " ^ name in
          let fzn = Filename.concat dir (name ^ ".fzn") in
          let oc = open_out fzn in
          output_string oc src;
          close_out oc;
          let q = Filename.quote fzn in
          let proved = Filename.concat dir (name ^ ".proved")
          and unproved = Filename.concat dir (name ^ ".noproof") in
          Sys.mkdir proved 0o700;
          Sys.mkdir unproved 0o700;
          let tmp = m9_fresh_dir dir (name ^ ".tmp") in
          let rc_p, out_p, err_p = m9_run binary ~cwd:proved ("--proof p " ^ q) in
          let rc_n, out_n, err_n =
            m9_run ~tmpdir:tmp binary ~cwd:unproved ("--no-proof " ^ q)
          in
          check (tag ^ ": the proved run exits 0") (rc_p = 0);
          check (tag ^ ": --no-proof exits as the proved run does") (rc_n = rc_p);
          check
            (tag ^ ": --no-proof prints the proved run's bytes, exactly")
            (out_n = out_p);
          if out_n <> out_p then Printf.printf "  proved:\n%s  no-proof:\n%s" out_p out_n;
          check
            (tag ^ ": neither run writes to stderr unasked (M1-T49)")
            (err_p = "" && err_n = "");
          if err_p <> "" || err_n <> "" then
            Printf.printf "  proved:\n%s  no-proof:\n%s" err_p err_n;
          check
            (tag ^ ": the proved run DID write p.opb and p.pbp (the control)")
            (Sys.file_exists (Filename.concat proved "p.opb")
            && Sys.file_exists (Filename.concat proved "p.pbp"));
          check
            (tag ^ ": --no-proof created NO file beside the model")
            (Sys.readdir unproved = [||]);
          check (tag ^ ": ...and none in its temp directory") (Sys.readdir tmp = [||]);
          let _, out_s, err_s =
            m9_run ~tmpdir:tmp binary ~cwd:unproved ("--no-proof --stats " ^ q)
          in
          check
            (tag ^ ": --stats under --no-proof says the run is unproved")
            (m6_says err_s "stats: no-proof" && m6_says err_s "UNVERIFIED");
          check
            (tag ^ ": ...and reports no proof-shape or atom counter")
            ((not (m6_says err_s "pol-tokens")) && not (m6_says err_s "atomlinks"));
          check (tag ^ ": ...with stdout untouched") (out_s = out_p);
          let _, out_t, err_t =
            m9_run ~tmpdir:tmp binary ~cwd:unproved ("--no-proof --time " ^ q)
          in
          check
            (tag ^ ": --time under --no-proof counts zero emitted lines")
            (m6_says err_t (Printf.sprintf "time: %-10s %10d lines" "emitln" 0));
          check (tag ^ ": ...with stdout untouched") (out_t = out_p);
          check
            (tag ^ ": --stats and --time created no file either")
            (Sys.readdir unproved = [||] && Sys.readdir tmp = [||]);
          let rc_x, out_x, err_x =
            m9_run binary ~cwd:unproved ("--no-proof --proof x " ^ q)
          in
          check (tag ^ ": --no-proof beside --proof is a usage error, exit 2") (rc_x = 2);
          check
            (tag ^ ": ...that names both flags")
            (m6_says err_x "--no-proof" && m6_says err_x "--proof");
          check
            (tag ^ ": ...prints nothing on stdout and opens no file")
            (out_x = "" && Sys.readdir unproved = [||]))
        m9_models;
      m9_rm_rf dir

(* M7-T32 (D-0150): the MiniZinc standard flags, through the real binary. Each flag is a
   thin mapping onto an option that already existed, so the lane's main claim is a
   NEGATIVE one: a flag that only asks for what the CLI does anyway (-i, -a on an
   optimisation model, -n 1, -r, -p, -t with room to spare) leaves stdout byte for byte
   as the plain run's, and stderr empty. The positive claims: -i's run prints every
   improving solution with one `soli` per `----------`, and the proof verifies; -s
   appends exactly one `%%%mzn-stat:` block to that stdout; -f becomes the D-0137
   combination with its warning under -v; enumeration on a SATISFACTION model is
   refused with exit 3 before anything is printed; a malformed argument is a usage
   error, exit 2. tools/baguette.msc declares the flags; MiniZinc's own handling of them
   (which it passes, and when) is measured in D-0150, not here. *)
let m7t32_sat_src =
  "var 1..4: a :: output_var;\n\
   var 1..4: b :: output_var;\n\
   constraint int_lt(a, b);\n\
   solve satisfy;\n"

let test_m7t32_std_flags () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline
        "FAIL M7-T32: bin/main.exe was not found above the test's cwd, so the \
         standard-flags lane was NOT run. Build bin/ first."
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_m7t32" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let write name src =
        let p = Filename.concat dir (name ^ ".fzn") in
        let oc = open_out p in
        output_string oc src;
        close_out oc;
        Filename.quote p
      in
      let opt = write "opt" fz_optimisation_model and sat = write "sat" m7t32_sat_src in
      (* M9-no-proof-T5: a run without --proof keeps ./opt.opb and ./opt.pbp, so every run
         here that does not name its proof names one, `plain`, rather than leaving the
         default name to be overwritten by the next run; the end of the lane checks that
         no default-named proof appeared. A proved run rather than --no-proof, because
         SPEC 1 says `make check` always proves. *)
      (* M19-config-T1 (D-0261): the lane pins the fixed search's output (two improving
         solutions, and every flag compared with them), so each run names --fixed-search;
         the runs about -f itself go through [run_free] and name their own search. *)
      let run_free args =
        m9_run binary ~cwd:dir
          (if m6_says args "--proof " then args else "--proof plain " ^ args)
      in
      let run args = run_free ("--fixed-search " ^ args) in
      let tag = "M7-T32" in
      (* The plain runs every flag is compared with. *)
      let rc_o, out_o, err_o = run opt and rc_s, out_s, err_s = run sat in
      check
        (tag ^ ": the plain runs exit 0 with stderr empty (the control)")
        (rc_o = 0 && rc_s = 0 && err_o = "" && err_s = "");
      check
        (tag ^ ": the optimisation model prints two improving solutions and the marker")
        (count_substring out_o "----------\n" = 2 && m6_says out_o "==========\n");
      let same name model args out_ref =
        let rc, out, err = run (args ^ " " ^ model) in
        check
          (Printf.sprintf "%s: %s leaves stdout as the plain run's and stderr empty" tag
             name)
          (rc = 0 && out = out_ref && err = "");
        if out <> out_ref || err <> "" then
          Printf.printf "  plain:\n%s  with %s:\n%s  stderr:\n%s" out_ref args out err
      in
      same "-i (optimisation)" opt "-i" out_o;
      same "-a (optimisation)" opt "-a" out_o;
      same "--all (optimisation)" opt "--all" out_o;
      same "-n 3 (optimisation: -n is for satisfaction)" opt "-n 3" out_o;
      same "-i (satisfaction: -i is for optimisation)" sat "-i" out_s;
      same "-n 1 (satisfaction)" sat "-n 1" out_s;
      same "-t 600000" opt "-t 600000" out_o;
      same "-r 7 -p 4 (no -s, no -v: no note)" opt "-r 7 -p 4" out_o;
      (* -i with the proof: one `soli` per printed solution, and it verifies. *)
      let rc_p, out_p, _ = run ("-i --proof ip " ^ opt) in
      let pbp = read_file (Filename.concat dir "ip.pbp") in
      check
        (tag ^ ": -i --proof prints what the plain run prints")
        (rc_p = 0 && out_p = out_o);
      check
        (tag ^ ": ...with one `soli` line per printed solution")
        (count_substring pbp " soli " + count_substring pbp "\nsoli "
        = count_substring out_p "----------\n");
      (match veripb_path () with
      | None ->
          incr failures;
          Printf.printf "FAIL %s: veripb not found -- the -i proof was NOT checked.\n" tag
      | Some veripb ->
          let rc, out =
            m6_veripb veripb dir
              (Filename.concat dir "ip.opb")
              (Filename.concat dir "ip.pbp")
          in
          check
            (tag ^ ": ...and veripb verifies it at the printed optimum")
            (rc = 0 && m6_says out "VERIFIED BOUNDS 2 <= obj <= 2");
          (* -f with the proof, on this small model: the mapping reaches the search and
             the proof closes. The instances D-0137 section 13 refused are M7-T31's, and
             D-0148's 1 233 runs (hrc under -f's combination among them) cover them. *)
          let rc_f, out_f, _ = run_free ("-f --proof fp " ^ opt) in
          let rc, out =
            m6_veripb veripb dir
              (Filename.concat dir "fp.opb")
              (Filename.concat dir "fp.pbp")
          in
          check
            (tag ^ ": -f solves the model to the same optimum and veripb verifies it")
            (rc_f = 0
            && m6_says out_f "y = 2;\n----------\n==========\n"
            && rc = 0
            && m6_says out "VERIFIED BOUNDS 2 <= obj <= 2"));
      (* -s: the plain stdout, then exactly one block. *)
      let rc_st, out_st, err_st = run ("-s -r 7 -p 4 " ^ opt) in
      let lo = String.length out_o in
      let tail =
        if String.length out_st >= lo && String.sub out_st 0 lo = out_o then
          Some (String.sub out_st lo (String.length out_st - lo))
        else None
      in
      let lines =
        match tail with
        | None -> []
        | Some t -> List.filter (( <> ) "") (String.split_on_char '\n' t)
      in
      check (tag ^ ": -s keeps the plain stdout as its prefix") (rc_st = 0 && tail <> None);
      check
        (tag ^ ": ...and appends one %%%mzn-stat block, ending %%%mzn-stat-end")
        (lines <> []
        && List.for_all
             (fun l -> String.length l >= 11 && String.sub l 0 11 = "%%%mzn-stat")
             lines
        && List.nth lines (List.length lines - 1) = "%%%mzn-stat-end"
        && count_substring out_st "%%%mzn-stat-end" = 1);
      check
        (tag ^ ": ...naming nodes, failures and the objective it reached")
        (List.mem "%%%mzn-stat: objective=2" lines
        && List.exists (fun l -> m6_says l "%%%mzn-stat: nodes=") lines
        && List.exists (fun l -> m6_says l "%%%mzn-stat: failures=") lines);
      check
        (tag ^ ": ...with --stats on stderr and the -p and -r notes")
        (m6_says err_st "stats: nodes" && m6_says err_st "one thread"
        && m6_says err_st "-r 7 accepted and unused");
      (* -f: the combination, with an explicit flag winning in either order. *)
      let _, _, err_f = run_free ("-f -v " ^ opt) in
      check
        (tag ^ ": -f -v says alternate, luby and phase saving, and no longer warns")
        (m6_says err_f "search=alternate restarts=luby:100 phase-saving=true"
        && (not (m6_says err_f "WARNING"))
        && not (m6_says err_f "M7-T31"));
      let _, _, err_f2 = run_free ("--search activity -f --restarts geom -v " ^ opt) in
      check
        (tag ^ ": an explicit --search or --restarts wins over -f, in either order")
        (m6_says err_f2 "search=activity restarts=geom:100:1.5 phase-saving=true");
      (* The default (M19-config-T1, D-0261): with no search option the run is what -f
         names, and an explicit setting replaces its own part of it. *)
      let _, _, err_d = run_free ("-v " ^ opt) in
      check
        (tag ^ ": with no search option -v says alternate, luby and phase saving (D-0261)")
        (m6_says err_d "search=alternate restarts=luby:100 phase-saving=true");
      let _, _, err_d2 = run_free ("--search annotation -v " ^ opt) in
      check
        (tag ^ ": ...and an explicit --search replaces only the order")
        (m6_says err_d2 "search=annotation restarts=luby:100 phase-saving=true");
      (* --fixed-search (M19-config-T1, D-0261): the fixed search by name, an explicit
         setting still wins over it, and with -f it is a usage error. *)
      let _, _, err_x = run ("-v " ^ opt) in
      check
        (tag ^ ": --fixed-search -v says annotation, no restarts, no phase saving")
        (m6_says err_x "search=annotation restarts=none phase-saving=false");
      let _, _, err_x2 = run ("--restarts geom -v " ^ opt) in
      check
        (tag ^ ": an explicit --restarts wins over --fixed-search")
        (m6_says err_x2 "search=annotation restarts=geom:100:1.5 phase-saving=false");
      List.iter
        (fun args ->
          let rc, out, err = run_free (args ^ " " ^ opt) in
          check
            (Printf.sprintf "%s: `%s` is a usage error, exit 2, stdout empty" tag args)
            (rc = 2 && out = "" && m6_says err "contradict"))
        [ "-f --fixed-search"; "--fixed-search -f" ];
      let _, _, err_t = run ("-t 2500 -v " ^ opt) in
      check (tag ^ ": -t is milliseconds") (m6_says err_t "time-limit=2.5s");
      (* Refused: enumeration of a satisfaction model, exit 3, nothing on stdout. *)
      List.iter
        (fun args ->
          let rc, out, err = run (args ^ " " ^ sat) in
          check
            (Printf.sprintf
               "%s: %s on a satisfaction model is refused, exit 3, stdout empty" tag args)
            (rc = 3 && out = "" && m6_says err "D-0150"))
        [ "-a"; "--all"; "-n 2" ];
      (* Malformed arguments: usage errors, exit 2. *)
      List.iter
        (fun args ->
          let rc, out, _ = run (args ^ " " ^ opt) in
          check
            (Printf.sprintf "%s: `%s` is a usage error, exit 2" tag args)
            (rc = 2 && out = ""))
        [ "-t abc"; "-t -5"; "-n 0"; "-p 0"; "-r x"; "-n" ];
      check
        (tag ^ ": no run of this lane left a default-named proof (M9-no-proof-T5)")
        (List.for_all
           (fun f -> not (Sys.file_exists (Filename.concat dir f)))
           [ "opt.opb"; "opt.pbp"; "sat.opb"; "sat.pbp" ]);
      m9_rm_rf dir

(* M9-no-proof-T5 (D-0163): THE DEFAULT RUN KEEPS ITS PROOF. The user decided on 2026-11-19
   that a run without --proof writes the proof and keeps it, under the name
   bin/main.ml's [default_proof_prefix] takes from the model; the DIRECTORY (the current
   one) is the proposal on record and the user's to confirm, so this lane pins the rule as
   it stands and is the one place to change with it. Through the real binary, each run in
   its own empty cwd with the model elsewhere:
     (a) `baguette DIR/keep.fzn` writes ./keep.opb and ./keep.pbp, veripb accepts them,
         stderr is empty (M1-T49) and nothing appears beside the model;
     (b) a second run overwrites them with the same bytes and leaves nothing else;
     (c) a model without the .fzn extension keeps its whole name: ./bare.opb;
     (d) MiniZinc's temporary `mznfile*.fzn` gives ./baguette-proof-YYYYMMDD-HHMMSS-PID.opb
         and .pbp (D-0298), which veripb accepts, and stderr names both by their full path;
         two such runs started together in one directory keep two proofs;
     (e) a model the front end refuses (exit 2) leaves no file at all. *)
let test_m9t5_default_keeps_proof () =
  match (m9_binary (), veripb_path ()) with
  | None, _ ->
      incr failures;
      print_endline
        "FAIL M9-no-proof-T5: bin/main.exe was not found above the test's cwd, so the \
         default-proof lane was NOT run. Build bin/ first."
  | _, None ->
      incr failures;
      print_endline
        "FAIL M9-no-proof-T5: veripb not found -- the kept proofs were NOT checked. A \
         missing checker is a failure, never a skip."
  | Some binary, Some veripb ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let tag = "M9-no-proof-T5" in
      let dir = Filename.temp_file "baguette_m9t5" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let models = m9_fresh_dir dir "models" in
      let write name src =
        let p = Filename.concat models name in
        let oc = open_out p in
        output_string oc src;
        close_out oc;
        Filename.quote p
      in
      let sorted d = List.sort compare (Array.to_list (Sys.readdir d)) in
      let verifies cwd prefix =
        let rc, out =
          m6_veripb veripb dir
            (Filename.concat cwd (prefix ^ ".opb"))
            (Filename.concat cwd (prefix ^ ".pbp"))
        in
        rc = 0 && m6_says out "VERIFIED"
      in
      (* (a) *)
      let keep = write "keep.fzn" m7t32_sat_src in
      let cwd_a = m9_fresh_dir dir "a" in
      let rc, out, err = m9_run binary ~cwd:cwd_a keep in
      check
        (tag ^ " (a): the plain run exits 0 and prints a solution")
        (rc = 0 && m6_says out "----------");
      check (tag ^ " (a): ...writes nothing on stderr (M1-T49)") (err = "");
      check
        (tag ^ " (a): ...and keeps exactly ./keep.opb and ./keep.pbp in its cwd")
        (sorted cwd_a = [ "keep.opb"; "keep.pbp" ]);
      check (tag ^ " (a): ...which veripb accepts") (verifies cwd_a "keep");
      check
        (tag ^ " (a): ...and nothing appears beside the model")
        (sorted models = [ "keep.fzn" ]);
      (* (b) *)
      let first = read_file (Filename.concat cwd_a "keep.pbp") in
      let rc2, out2, _ = m9_run binary ~cwd:cwd_a keep in
      check
        (tag ^ " (b): a second run overwrites the proof, the same bytes, nothing else")
        (rc2 = 0 && out2 = out
        && read_file (Filename.concat cwd_a "keep.pbp") = first
        && sorted cwd_a = [ "keep.opb"; "keep.pbp" ]);
      (* (c) *)
      let bare = write "bare" m7t32_sat_src in
      let cwd_c = m9_fresh_dir dir "c" in
      let rc, _, _ = m9_run binary ~cwd:cwd_c bare in
      check
        (tag ^ " (c): a model without .fzn keeps its whole name: ./bare.opb, ./bare.pbp")
        (rc = 0 && sorted cwd_c = [ "bare.opb"; "bare.pbp" ]);
      (* (d) M22-review-T13, D-0298: the name is baguette-proof-YYYYMMDD-HHMMSS-PID. The
         test checks its shape, not the clock: eight digits, six digits, a process id. *)
      let mzn = write "mznfileQ1w2E3.fzn" m7t32_sat_src in
      let is_digits s = s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s in
      (* The stem of a default MiniZinc proof file, if [f] is one. *)
      let mzn_stem f =
        let base = Filename.remove_extension f in
        let ext = Filename.extension f in
        match String.split_on_char '-' base with
        | [ "baguette"; "proof"; date; time; pid ]
          when (ext = ".opb" || ext = ".pbp")
               && String.length date = 8
               && is_digits date
               && String.length time = 6
               && is_digits time && is_digits pid ->
            Some base
        | _ -> None
      in
      let stems cwd = List.sort_uniq compare (List.filter_map mzn_stem (sorted cwd)) in
      let cwd_d = m9_fresh_dir dir "d" in
      let rc, _, err = m9_run binary ~cwd:cwd_d mzn in
      let stem = match stems cwd_d with [ s ] -> s | _ -> "" in
      check
        (tag
       ^ " (d): MiniZinc's temporary model gives \
          ./baguette-proof-YYYYMMDD-HHMMSS-PID.opb and .pbp, and nothing else")
        (rc = 0 && stem <> "" && sorted cwd_d = [ stem ^ ".opb"; stem ^ ".pbp" ]);
      if stem = "" then Printf.printf "  files: %s\n" (String.concat " " (sorted cwd_d));
      check (tag ^ " (d): ...which veripb accepts") (stem <> "" && verifies cwd_d stem);
      check
        (tag ^ " (d): ...and stderr names both by their full path")
        (stem <> ""
        && m6_says err (Filename.concat cwd_d (stem ^ ".opb"))
        && m6_says err (Filename.concat cwd_d (stem ^ ".pbp")));
      if stem = "" || not (m6_says err (Filename.concat cwd_d (stem ^ ".opb"))) then
        Printf.printf "  stderr:\n%s" err;
      (* (d') Two MiniZinc runs started together in one directory, in the same second in
         practice: the process id keeps their proofs apart, two pairs, both checked. Before
         D-0298 both wrote ./baguette-proof.opb and .pbp, and one proof was lost. *)
      let cwd_d2 = m9_fresh_dir dir "d2" in
      let rc2 =
        Sys.command
          (Printf.sprintf
             "cd %s && { %s %s > out1 2> err1 & %s %s > out2 2> err2 & wait; }"
             (Filename.quote cwd_d2) (Filename.quote binary) mzn (Filename.quote binary)
             mzn)
      in
      List.iter
        (fun f -> Sys.remove (Filename.concat cwd_d2 f))
        [ "out1"; "err1"; "out2"; "err2" ];
      let two = stems cwd_d2 in
      check
        (tag ^ " (d'): two runs started together in one directory keep two proofs")
        (rc2 = 0
        && List.length two = 2
        && List.length (sorted cwd_d2) = 4
        && List.for_all (verifies cwd_d2) two);
      if List.length two <> 2 then
        Printf.printf "  files: %s\n" (String.concat " " (sorted cwd_d2));
      (* (e) *)
      let bad = write "bad.fzn" "this is not flatzinc;\n" in
      let cwd_e = m9_fresh_dir dir "e" in
      let rc, _, _ = m9_run binary ~cwd:cwd_e bad in
      check
        (tag ^ " (e): a refused model exits 2 and leaves no file")
        (rc = 2 && sorted cwd_e = []);
      m9_rm_rf dir

(* ------------------------------------------- D-0200: the heap budget is timely *)

(* The M7-T8 budget used to be read only at the end of a major cycle, and a cycle lasts
   longer the larger the heap is: Challenge runs at --max-heap-mb 8192 grew from 6.6 GB at
   one cycle end to the 16 GiB address-space limit before the next, and died on "Fatal
   error: allocation failure during minor GC" instead of the refusal. The same lag, on a
   heap small enough for a test: a 10-into-9 pigeonhole over clauses (Boolean cells, no
   width), whose learned clauses grow the heap, under OCAMLRUNPARAM's [o=100000], a GC
   pacing that makes major cycles rare. [s=256k] pins the minor heap, which bin/main.ml
   otherwise sizes from `ulimit -v`. Measured on f365c1e, before D-0200: exit 5 at 16 MB
   past an 8 MB budget (and exit 0, budget never enforced, without [s=]); after it, 9 MB
   on 30 runs out of 30. Asserted here: exit 5, the refusal's wording, the heap it names
   at most 12 MB -- the poll is a CPU-time ticker, so what the heap gains in one tick
   depends on the machine, and the bound leaves room for that while staying well under
   the 16 MB the old guard reached -- and no runtime abort. *)
let d0200_pigeons =
  let b = Buffer.create 4096 in
  let p = 10 and h = 9 in
  for i = 1 to p do
    for j = 1 to h do
      Buffer.add_string b (Printf.sprintf "var bool: x%d_%d :: output_var;\n" i j)
    done
  done;
  for i = 1 to p do
    Buffer.add_string b
      (Printf.sprintf "constraint bool_clause([%s],[]);\n"
         (String.concat "," (List.init h (fun j -> Printf.sprintf "x%d_%d" i (j + 1)))))
  done;
  for j = 1 to h do
    for i = 1 to p do
      for k = i + 1 to p do
        Buffer.add_string b
          (Printf.sprintf "constraint bool_clause([],[x%d_%d,x%d_%d]);\n" i j k j)
      done
    done
  done;
  Buffer.add_string b "solve satisfy;\n";
  Buffer.contents b

(* M6-T24 (D-0225): REAL signals to the real binary, at instants nothing controls. A
   knapsack whose proof of optimality takes far longer than the test, so every stop lands
   in the search with an incumbent printed. One signal is the clean stop, two at once end
   the proof where it stands, and the heap budget does the same from its own handler.
   Asserted for each: exit 0, a proof veripb accepts with BOUNDS, whose upper bound is the
   last objective value printed, and no `==========`. Which of the two stop paths a pair
   of signals took is not asserted: the first may have stopped the run already. *)
let m6_t24_knapsack =
  let n = 40 and rows = 8 in
  let seed = ref 12345 in
  let next lo hi =
    seed := ((!seed * 1103515245) + 12345) land 0x3fffffff;
    lo + ((!seed lsr 8) mod (hi - lo + 1))
  in
  let b = Buffer.create 4096 in
  let vars = String.concat "," (List.init n (Printf.sprintf "x%d")) in
  let ints l = String.concat "," (List.map string_of_int l) in
  for i = 0 to n - 1 do
    Buffer.add_string b (Printf.sprintf "var 0..1: x%d :: output_var;\n" i)
  done;
  let value = List.init n (fun _ -> next 1 4) in
  Buffer.add_string b
    (Printf.sprintf "var 0..%d: obj :: output_var;\n" (List.fold_left ( + ) 0 value));
  for _ = 1 to rows do
    let w = List.init n (fun _ -> next 3 30) in
    Buffer.add_string b
      (Printf.sprintf "constraint int_lin_le([%s],[%s],%d);\n" (ints w) vars
         (List.fold_left ( + ) 0 w / 2))
  done;
  Buffer.add_string b
    (Printf.sprintf "constraint int_lin_eq([%s,-1],[%s,obj],0);\n" (ints value) vars);
  Buffer.add_string b
    (Printf.sprintf
       "solve :: int_search([%s],first_fail,indomain_min,complete) maximize obj;\n" vars);
  Buffer.contents b

let test_m6_t24_interrupt_cli () =
  match (m9_binary (), veripb_path ()) with
  | None, _ ->
      incr failures;
      print_endline
        "FAIL M6-T24: bin/main.exe was not found above the test's cwd, so the signal \
         lane was NOT run. Build bin/ first (`dune build bin/`)."
  | _, None ->
      incr failures;
      print_endline "FAIL M6-T24: veripb not found. A missing checker is a failure."
  | Some binary, Some veripb ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_m6t24" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let file f = Filename.concat dir f in
      let oc = open_out (file "k.fzn") in
      output_string oc m6_t24_knapsack;
      close_out oc;
      let last_obj o =
        List.fold_left
          (fun acc l -> try Scanf.sscanf l "obj = %d;" (fun v -> Some v) with _ -> acc)
          None (String.split_on_char '\n' o)
      in
      let case name flags how =
        let cmd =
          Printf.sprintf "%s %s %s --proof %s > %s 2> %s" (Filename.quote binary) flags
            (Filename.quote (file "k.fzn"))
            (Filename.quote (file "p"))
            (Filename.quote (file "out"))
            (Filename.quote (file "err"))
        in
        let rc = Sys.command (how cmd) in
        let o = read_file (file "out") and e = read_file (file "err") in
        check
          (Printf.sprintf "M6-T24 %s: the stopped run exits 0 (got %d)" name rc)
          (rc = 0);
        check
          (Printf.sprintf "M6-T24 %s: an answer was printed, and not as optimal" name)
          (last_obj o <> None && not (m6_says o "=========="));
        check
          (Printf.sprintf "M6-T24 %s: stderr says it was stopped" name)
          (m6_says e "limit: ");
        let vrc, out = m6_veripb veripb dir (file "p.opb") (file "p.pbp") in
        let want =
          match last_obj o with
          | Some v -> Printf.sprintf "<= obj <= %d" (-v)
          | None -> "no value printed"
        in
        check
          (Printf.sprintf "M6-T24 %s: veripb -c accepts the proof, BOUNDS ... %s" name
             want)
          (vrc = 0 && m6_says out "VERIFIED BOUNDS" && m6_says out want);
        if vrc <> 0 then print_endline out
      in
      (* [exec] so that $! is baguette's own pid. The signal waits for a first printed
         solution and not for a fixed time, so a loaded machine cannot make it early. *)
      let signalled sigs cmd =
        Printf.sprintf
          "(exec %s) & p=$!; n=0; until grep -q -e ---------- %s 2>/dev/null || [ $n -ge \
           600 ]; do sleep 0.1; n=$((n+1)); done; sleep 0.3; %s wait $p"
          cmd
          (Filename.quote (file "out"))
          (String.concat " "
             (List.map (fun s -> Printf.sprintf "kill -%s $p 2>/dev/null;" s) sigs))
      in
      (* M19-config-T1 (D-0261): every case but the -f one names --fixed-search, the search
         these stops were written against; the -f case names its own. *)
      let fx = "--fixed-search" in
      case "one SIGTERM" fx (signalled [ "TERM" ]);
      case "one SIGINT" fx (signalled [ "INT" ]);
      case "one SIGXCPU, -f" "-f" (signalled [ "XCPU" ]);
      case "SIGINT then SIGTERM" fx (signalled [ "INT"; "TERM" ]);
      case "SIGTERM twice, order encoding" (fx ^ " --bits-above none")
        (signalled [ "TERM"; "TERM" ]);
      (* The grace timer's own signal, sent by hand: the handler it shares. *)
      case "SIGTERM then SIGALRM" fx (signalled [ "TERM"; "ALRM" ]);
      case "--time-limit" (fx ^ " --time-limit 2") Fun.id;
      case "the heap budget" (fx ^ " --max-heap-mb 16") (fun cmd ->
          "OCAMLRUNPARAM=s=256k " ^ cmd);
      List.iter
        (fun f -> Sys.remove (Filename.concat dir f))
        (Array.to_list (Sys.readdir dir));
      Sys.rmdir dir

let test_d0200_heap_budget_cli () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline
        "FAIL D-0200: bin/main.exe was not found above the test's cwd, so the \
         heap-budget lane was NOT run. Build bin/ first (`dune build bin/`)."
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0200" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let fzn = Filename.concat dir "pigeons.fzn" in
      let oc = open_out fzn in
      output_string oc d0200_pigeons;
      close_out oc;
      let out = Filename.concat dir "out" and err = Filename.concat dir "err" in
      let rc =
        Sys.command
          (Printf.sprintf
             "OCAMLRUNPARAM=s=256k,o=100000 timeout 300 %s --fixed-search --no-proof \
              --max-heap-mb 8 %s > %s 2> %s"
             (Filename.quote binary) (Filename.quote fzn) (Filename.quote out)
             (Filename.quote err))
      in
      let o = read_file out and e = read_file err in
      let reached =
        let needle = "heap has reached " in
        let nl = String.length needle in
        let rec find i =
          if i + nl > String.length e then -1
          else if String.sub e i nl = needle then
            try
              Scanf.sscanf
                (String.sub e (i + nl) (String.length e - i - nl))
                "%d MB" Fun.id
            with _ -> -1
          else find (i + 1)
        in
        find 0
      in
      check "D-0200: a heap budget crossed during the search ends in exit 5" (rc = 5);
      check "D-0200: with the refusal's wording"
        (m6_says e "baguette: the heap budget is exhausted");
      check
        (Printf.sprintf
           "D-0200: naming a heap past the 8 MB budget and at most 12 MB (named %d MB)"
           reached)
        (reached >= 8 && reached <= 12);
      (* At the start of a line: the refusal itself QUOTES the runtime's abort, in
         backquotes, to say what a run without a budget ends in. *)
      check "D-0200: and no runtime abort" (not (m6_says ("\n" ^ e) "\nFatal error"));
      check "D-0200: and no answer printed" (not (m6_says o "=========="));
      if rc <> 5 then Printf.printf "  stderr:\n%s" e;
      List.iter
        (fun f -> Sys.remove (Filename.concat dir f))
        (Array.to_list (Sys.readdir dir));
      Sys.rmdir dir

(* ===================================== D-0263: wide domains, the time limit, the memory ====

   Three obligations, none of which may declare a wide domain (CLAUDE.md): the widths here
   are at most 999, and a model that is refused allocates nothing.

   (1) --time-limit before the search ([Deadline]). In-process, with [Deadline.every] set to
       1 so that the first tick reads the clock, and a clock that always says "past":
       the compile is stopped with [Deadline.Reached]; and a stop inside
       [Encoding.start_proof], ended with [Writer.conclude_interrupted] as bin/main.ml
       does, leaves a proof veripb accepts as NO CONCLUSION. Disarmed, nothing is raised.
   (2) The estimate is a LOWER bound ([Encoding.reserve]): the live words a direct
       encoding and a case split really cost, per value, measured here by the difference
       of two widths after a full major collection, are at least the coefficients
       reserved. A future representation cheaper than the coefficient fails this, and the
       coefficient must come down with it, or the refusal could refuse a run that fits.
   (3) The refusal, by the binary: exit 5, its wording, the variable and the position, and
       no runtime abort; the same model without a budget is answered. *)

let d0263_alldiff w =
  Printf.sprintf
    "var 0..%d: x :: output_var;\n\
     var 0..%d: y :: output_var;\n\
     constraint all_different_int([x, y]);\n\
     solve satisfy;\n"
    w w

let d0263_times w =
  Printf.sprintf
    "var 0..%d: x :: output_var;\n\
     var 0..%d: y :: output_var;\n\
     constraint int_times(y, x, 0);\n\
     solve satisfy;\n"
    w w

let d0263_max w =
  Printf.sprintf
    "var 0..%d: x :: output_var;\n\
     var 0..%d: y :: output_var;\n\
     var 0..%d: m :: output_var;\n\
     constraint array_int_maximum(m, [x, y]);\n\
     solve satisfy;\n"
    w w w

let d0263_with ~every f =
  let saved = !Baguette_proof.Deadline.every in
  Baguette_proof.Deadline.every := every;
  Baguette_proof.Deadline.arm (fun () -> true);
  Fun.protect
    ~finally:(fun () ->
      Baguette_proof.Deadline.disarm ();
      Baguette_proof.Deadline.every := saved)
    f

let test_d0263_deadline () =
  let module D = Baguette_proof.Deadline in
  let raised f = match f () with _ -> false | exception D.Reached -> true in
  check "D-0263: disarmed, a tick past [every] raises nothing"
    (not (raised (fun () -> D.tick (2 * !D.every))));
  check "D-0263: armed with a clock that says no, nothing either"
    (let saved = !D.every in
     D.every := 1;
     D.arm (fun () -> false);
     let r = raised (fun () -> D.tick 10) in
     D.disarm ();
     D.every := saved;
     not r);
  check "D-0263: armed and past, the compile is stopped (Deadline.Reached)"
    (d0263_with ~every:1 (fun () ->
         raised (fun () ->
             Baguette_flatzinc.Compile.compile
               (Baguette_flatzinc.Builder.of_string ~file:"d0263.fzn" (d0263_alldiff 3)))));
  match veripb_path () with
  | None ->
      incr failures;
      print_endline "FAIL D-0263: no veripb, so the ended proof was NOT checked"
  | Some veripb ->
      let dir = Filename.temp_file "baguette_d0263" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let opb = Filename.concat dir "p.opb" and pbp = Filename.concat dir "p.pbp" in
      let m = Baguette_flatzinc.Builder.of_string ~file:"d0263.fzn" (d0263_alldiff 3) in
      let compiled = Baguette_flatzinc.Compile.compile m in
      let enc = compiled.Baguette_flatzinc.Compile.encoding in
      let oc = open_out opb in
      Encoding.write_opb enc oc;
      close_out oc;
      let oc = open_out pbp in
      let writer = Writer.create oc in
      let stopped =
        d0263_with ~every:1 (fun () ->
            match Encoding.start_proof enc writer with
            | () -> false
            | exception D.Reached ->
                Writer.conclude_interrupted writer;
                true)
      in
      close_out oc;
      check "D-0263: armed and past, start_proof is stopped" stopped;
      let proof = read_file pbp in
      check "D-0263: before every direct-encoding line (the first proof line ticks)"
        (not (m6_says proof "red "));
      check "D-0263: and the proof is ended, conclusion NONE"
        (m6_says proof "conclusion NONE");
      let rc, out = m6_veripb veripb dir opb pbp in
      check "D-0263: veripb accepts it as NO CONCLUSION"
        (rc = 0 && m6_says out "VERIFIED NO CONCLUSION");
      if rc <> 0 then print_endline out;
      List.iter
        (fun f -> Sys.remove (Filename.concat dir f))
        (Array.to_list (Sys.readdir dir));
      Sys.rmdir dir

(* The live words of what [build] returns, kept alive across the second collection. *)
let d0263_live build =
  Gc.full_major ();
  let before = (Gc.stat ()).Gc.live_words in
  let kept = build () in
  Gc.full_major ();
  let after = (Gc.stat ()).Gc.live_words in
  ignore (Sys.opaque_identity kept);
  after - before

(* What bin/main.ml builds before the search, with the proof (rows streamed, a writer on
   a file) or without (rows discarded, a null writer). *)
let d0263_build ?(bits = Some 0) ~proof dir src () =
  let saved_sink = (Encoding.For_tests.default ()).Encoding.row_sink
  and saved_bits = (Encoding.For_tests.default ()).Encoding.bits_above in
  Encoding.For_tests.update_default (fun c ->
      {
        c with
        Encoding.row_sink =
          (if proof then Encoding.Stream_rows_to (Filename.concat dir "p.opb.rows")
           else Encoding.Discard_rows);
      });
  (* the binary's default, unless asked; this file runs at `none` (its header) *)
  Encoding.For_tests.update_default (fun c -> { c with Encoding.bits_above = bits });
  Fun.protect
    ~finally:(fun () ->
      Encoding.For_tests.update_default (fun c ->
          { c with Encoding.row_sink = saved_sink });
      Encoding.For_tests.update_default (fun c ->
          { c with Encoding.bits_above = saved_bits }))
    (fun () ->
      let m = Baguette_flatzinc.Builder.of_string ~file:"d0263.fzn" src in
      let compiled = Baguette_flatzinc.Compile.compile m in
      let enc = compiled.Baguette_flatzinc.Compile.encoding in
      let oc = open_out (Filename.concat dir "p.opb") in
      if proof then Encoding.write_opb enc oc;
      close_out oc;
      let oc = open_out (Filename.concat dir "p.pbp") in
      let writer = Writer.create ~null:(not proof) oc in
      if not proof then Explanation.set_hashcons false;
      Encoding.start_proof enc writer;
      (* bin/main.ml's [proofopen] ends with the justification context *)
      let ctx = mk_ctx writer enc in
      close_out oc;
      Explanation.set_hashcons true;
      (m, compiled, writer, ctx))

let test_d0263_estimate_is_a_lower_bound () =
  let dir = Filename.temp_file "baguette_d0263lb" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let slope ?bits ~proof model ~units w1 w2 =
    let a = d0263_live (d0263_build ?bits ~proof dir (model w1)) in
    let b = d0263_live (d0263_build ?bits ~proof dir (model w2)) in
    (b - a) / (units w2 - units w1)
  in
  let values w = 2 * (w + 1) and cases w = w + 1 in
  List.iter
    (fun (what, proof, model, units, coeff) ->
      (* maximum's per-value shape needs an order-encoded scope *)
      let bits = if model == d0263_max then None else Some 0 in
      let s = slope ~bits ~proof model ~units 200 999 in
      check
        (Printf.sprintf
           "D-0263: %s costs %d live words per unit, at least the %d reserved" what s
           coeff)
        (s >= coeff))
    [
      ( "a direct encoding, with the proof",
        true,
        d0263_alldiff,
        values,
        Encoding.For_tests.words_per_direct_value ~proof:true );
      ( "a direct encoding, --no-proof",
        false,
        d0263_alldiff,
        values,
        Encoding.For_tests.words_per_direct_value ~proof:false );
      ( "int_times' case split, with the proof",
        true,
        d0263_times,
        cases,
        Encoding.words_per_arith_case );
      ( "int_times' case split, --no-proof",
        false,
        d0263_times,
        cases,
        Encoding.words_per_arith_case );
      ( "maximum's per-value rows, with the proof",
        true,
        d0263_max,
        cases,
        Encoding.words_per_maxmin_value );
      ( "maximum's per-value rows, --no-proof",
        false,
        d0263_max,
        cases,
        Encoding.words_per_maxmin_value );
    ];
  List.iter
    (fun f -> Sys.remove (Filename.concat dir f))
    (Array.to_list (Sys.readdir dir));
  Sys.rmdir dir

let test_d0263_will_not_fit () =
  (* In-process, the direct encoding's reservation: refused at the request, before
     [start_proof] materialises anything, against a budget of 0 MB set after the
     declarations (a budget set before them is the reactive guard's to enforce). *)
  let enc = Encoding.create () in
  Encoding.declare_int enc "x" ~lo:0 ~hi:9;
  let saved = !Encoding.heap_limit_mb in
  Encoding.heap_limit_mb := Some 0;
  let r =
    Fun.protect
      ~finally:(fun () -> Encoding.heap_limit_mb := saved)
      (fun () ->
        match Encoding.request_direct ~where:(fun () -> "d0263.fzn:3:12") enc "x" with
        | () -> None
        | exception Encoding.Will_not_fit f -> Some f)
  in
  check "D-0263: a direct encoding past the budget is refused at its request"
    (match r with
    | Some f ->
        f.Encoding.f_what = "x" && f.Encoding.f_units = 10
        && m6_says (Encoding.fit_message f) "`x` (d0263.fzn:3:12), declared over 0..9"
        && m6_says (Encoding.fit_message f) "the --max-heap-mb budget of 0 MB"
    | None -> false);
  check "D-0263: and nothing was requested" (Encoding.For_tests.direct_requested enc = []);
  (* The binary: the case split, refused in the parse. *)
  match m9_binary () with
  | None ->
      incr failures;
      print_endline "FAIL D-0263: bin/main.exe was not found, the refusal was NOT run"
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0263cli" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let fzn = Filename.concat dir "times.fzn" in
      let oc = open_out fzn in
      output_string oc (d0263_times 999);
      close_out oc;
      let file f = Filename.concat dir f in
      let run flags =
        let rc =
          Sys.command
            (Printf.sprintf "timeout 120 %s %s %s > %s 2> %s" (Filename.quote binary)
               (Filename.quote fzn) flags
               (Filename.quote (file "out"))
               (Filename.quote (file "err")))
        in
        (rc, read_file (file "out"), read_file (file "err"))
      in
      (* 1000 cases at 300 words: 2.3 MB reserved, past a budget of 1 MB. *)
      let rc, o, e = run (Printf.sprintf "--proof %s --max-heap-mb 1" (file "p")) in
      check (Printf.sprintf "D-0263: the binary refuses it, exit 5 (got %d)" rc) (rc = 5);
      check "D-0263: with the refusal's wording, the variable and the position"
        (m6_says e "cannot fit in the memory this run has"
        && m6_says e "`x` (" && m6_says e "times.fzn:3:"
        && m6_says e "the case split of an int_times"
        && m6_says e "the --max-heap-mb budget of 1 MB");
      check "D-0263: before the .opb, and with no runtime abort"
        ((not (Sys.file_exists (file "p.opb")))
        && (not (m6_says ("\n" ^ e) "\nFatal error"))
        && not (m6_says o "=========="));
      if rc <> 5 then Printf.printf "  stderr:\n%s" e;
      let rc, o, _ = run "--no-proof" in
      check
        (Printf.sprintf "D-0263: without a budget the same model is answered (exit %d)" rc)
        (rc = 0 && m6_says o "----------");
      List.iter
        (fun f -> Sys.remove (Filename.concat dir f))
        (Array.to_list (Sys.readdir dir));
      Sys.rmdir dir

(* ===================================== D-0278: --time-limit inside one search step ====

   [Deadline.poll] asks the search's stop inside a 1UIP walk and inside a propagator's own
   loop, and a stop there must end the run as a stop between two nodes does: exit 0, a
   `limit: reached` line naming where it landed (`at=analysis`, `at=propagation`), nothing
   claimed on stdout (`=====UNKNOWN=====` here, no `==========`, no UNSATISFIABLE), and,
   with the proof, a proof veripb accepts as NO CONCLUSION. No clock can stop a model this
   small inside one step, so the binary's test knob BAGUETTE_TEST_POLL=K makes the K-th ask
   say the limit has passed (bin/main.ml, [test_poll]). Without --time-limit the knob
   changes nothing, and a value that is not a positive count is refused (exit 2). *)
let d0278_src =
  "var 1..4: k :: output_var;\n\
   var 1..4: x1 :: output_var;\n\
   var 1..4: x2 :: output_var;\n\
   var 1..4: x3 :: output_var;\n\
   constraint int_le(x1,k);\n\
   constraint int_le(x2,k);\n\
   constraint int_le(x3,k);\n\
   constraint all_different_int([x1,x2,x3]);\n\
   solve :: int_search([k,x1,x2,x3], input_order, indomain_min, complete) satisfy;\n"

(* D-0278, the row estimate: a row over an order-encoded variable is built as a list of
   one (coefficient, literal) per value before it is written, and [Encoding.check_row]
   estimates it at [words_per_row_literal] words per literal. That figure must stay a
   LOWER bound of what the built row holds (reachable words, the variable's name shared),
   in both of [expand_int_lin_le]'s paths and in [linear_terms_int_lin_le]; and past the
   memory the run has, the row is refused before it is built, naming the variable. Widths
   at most 999 (CLAUDE.md): the check's floor is lowered for the refusal. *)
let test_d0278_row_estimate () =
  let module Opb = Baguette_proof.Opb in
  let enc = Encoding.create () in
  Encoding.declare_int enc "x" ~lo:0 ~hi:999;
  Encoding.declare_int enc "y" ~lo:0 ~hi:9;
  let units = 999 + 9 and coeff = Encoding.For_tests.words_per_row_literal in
  let holds what v =
    let w = Obj.reachable_words (Obj.repr v) in
    check
      (Printf.sprintf "D-0278: %s holds %d words per literal, at least the %d estimated"
         what (w / units) coeff)
      (w >= coeff * units)
  in
  holds "a row (one pass)"
    (Opb.terms (Encoding.For_tests.expand_int_lin_le enc [ (1, "x"); (2, "y") ] 5));
  holds "a row naming x twice (the three steps)"
    (Opb.terms
       (Encoding.For_tests.expand_int_lin_le enc [ (1, "x"); (2, "y"); (1, "x") ] 5));
  holds "the terms of linear_terms_int_lin_le (the objective's line)"
    (fst (Encoding.linear_terms_int_lin_le enc [ (1, "x"); (2, "y") ]));
  let saved_floor = !Encoding.For_tests.row_check_floor
  and saved = !Encoding.heap_limit_mb in
  Encoding.For_tests.row_check_floor := 0;
  Encoding.heap_limit_mb := Some 0;
  let r =
    Fun.protect
      ~finally:(fun () ->
        Encoding.For_tests.row_check_floor := saved_floor;
        Encoding.heap_limit_mb := saved)
      (fun () ->
        match Encoding.For_tests.expand_int_lin_le enc [ (1, "x") ] 5 with
        | _ -> None
        | exception Encoding.Will_not_fit f -> Some f)
  in
  check "D-0278: a row past the budget is refused before it is built, naming the variable"
    (match r with
    | Some f ->
        f.Encoding.f_what = "x" && f.Encoding.f_units = 999
        && m6_says (Encoding.fit_message f) "one row over it on the order encoding"
        && m6_says (Encoding.fit_message f) "the --max-heap-mb budget of 0 MB"
    | None -> false)

(* D-0278, the heap budget under a tight address space: a model whose heap grows with its
   size (2 000 variables over 0..9, 40 000 three-term rows; 77 MB of RSS answered) run under
   `ulimit -v` 1 GB with a 16 MB budget must be refused cleanly, exit 5 with the budget's
   wording and no runtime abort, with and without the proof; and answered without a
   budget. The reading that crosswords 19 slipped past (D-0277 section 8) needs gigabytes
   to show; this is the contract's shape at a size the suite affords. *)
let d0278_heap_src =
  let b = Buffer.create (1 lsl 21) in
  for i = 0 to 1999 do
    Buffer.add_string b (Printf.sprintf "var 0..9: x%d;\n" i)
  done;
  for j = 0 to 39999 do
    Buffer.add_string b
      (Printf.sprintf "constraint int_lin_le([1,2,3],[x%d,x%d,x%d],%d);\n" (j mod 2000)
         (((j * 7) + 1) mod 2000)
         (((j * 13) + 2) mod 2000)
         (30 + (j mod 7)))
  done;
  Buffer.add_string b "solve satisfy;\n";
  Buffer.contents b

let test_d0278_heap_budget () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline "FAIL D-0278: bin/main.exe was not found, the heap budget was NOT run"
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0278h" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let file f = Filename.concat dir f in
      let fzn = file "m.fzn" in
      let oc = open_out fzn in
      output_string oc d0278_heap_src;
      close_out oc;
      let run flags =
        let rc =
          Sys.command
            (Printf.sprintf "(ulimit -v 1000000; timeout 120 %s %s %s > %s 2> %s)"
               (Filename.quote binary) flags (Filename.quote fzn)
               (Filename.quote (file "out"))
               (Filename.quote (file "err")))
        in
        (rc, read_file (file "out"), read_file (file "err"))
      in
      List.iter
        (fun (what, flags) ->
          let rc, _, e = run ("--max-heap-mb 16 " ^ flags) in
          check
            (Printf.sprintf
               "D-0278: under ulimit -v 1 GB a 16 MB budget refuses it, %s (exit %d)" what
               rc)
            (rc = 5
            && m6_says e "the heap budget is exhausted"
            && not (m6_says ("\n" ^ e) "\nFatal error"));
          if rc <> 5 then Printf.printf "  stderr:\n%s" e)
        [
          ("with the proof", Printf.sprintf "--proof %s" (Filename.quote (file "p")));
          ("--no-proof", "--no-proof");
        ];
      let rc, o, _ = run "--no-proof" in
      check
        (Printf.sprintf "D-0278: without a budget the same model is answered (exit %d)" rc)
        (rc = 0 && m6_says o "----------");
      List.iter
        (fun f -> Sys.remove (Filename.concat dir f))
        (Array.to_list (Sys.readdir dir));
      Sys.rmdir dir

(* ===================================== D-0285: a stopped run over an EMPTY database ====

   veripb checks an unhinted `conclusion BOUNDS <floor> ...` by looking for a constraint of
   the database that syntactically implies `obj >= floor`. The floor is the objective's
   declared bound, so that constraint is trivial and any row implies it, but no row exists
   when the model has none (a constant objective and free Booleans, or a two-value
   objective alone: no ladder clause). Stopped at its first node, such a run ended
   `conclusion BOUNDS 4 INF` and was REJECTED (the fuzz `limit` stream, D-0278 section 6).
   Now the floor cites a trivial `rup >= 0` of its own when there is no model row. Checked:
   the binary stopped at its first and second node entry (node limits 0 and 1) on three
   such models, with and without --fixed-search, veripb accepting each stopped proof as BOUNDS; and the writer's own
   ending at node 0 (before the search, [conclude_interrupted]) over `min: +4 ;` alone. *)
let d0285_models =
  [
    ( "constant objective",
      "var bool: b0;\nvar bool: b2;\nvar 4..4: X;\nsolve minimize X;\n" );
    ("constant objective, maximised", "var bool: b;\nvar -3..-3: X;\nsolve maximize X;\n");
    ("two-value objective alone", "var 4..5: X :: output_var;\nsolve maximize X;\n");
  ]

(* ===================================== D-0299: the stop between a derivation's lines ====

   Since D-0299 [Justify] polls before each node it writes, so a stop can land between two
   lines of a derivation written ahead of a trace line, or of a conflict line. The binary's
   knob BAGUETTE_TEST_POLL=K makes the K-th ask of the search's stop say yes; K = 1, 2, ...
   up to the first run that is not stopped therefore lands a stop at EVERY ask of one run,
   each point of each derivation among them. On alldiff_search_unsat (four variables,
   Hall derivations ahead of its trace lines): every run exits 0, a stopped one claims
   nothing, every proof is accepted by veripb (NO CONCLUSION when stopped, UNSATISFIABLE
   when not), and some stops land in the trace (`at=trace`, D-0278 had none there). *)
let d0299_src =
  "var 1..4: a :: output_var;\n\
   var 1..4: b :: output_var;\n\
   var 1..4: c :: output_var;\n\
   var 1..4: d :: output_var;\n\
   constraint int_lin_le([1,1,1,1],[a,b,c,d],9);\n\
   constraint all_different_int([a, b, c, d]);\n\
   solve satisfy;\n"

let test_d0299_stop_inside_derivation () =
  match (m9_binary (), veripb_path ()) with
  | None, _ ->
      incr failures;
      print_endline "FAIL D-0299: bin/main.exe was not found, the stops were NOT run"
  | _, None ->
      incr failures;
      print_endline "FAIL D-0299: no veripb, the stopped proofs were NOT checked"
  | Some binary, Some veripb ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0299" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let file f = Filename.concat dir f in
      let oc = open_out (file "m.fzn") in
      output_string oc d0299_src;
      close_out oc;
      let stopped = ref 0
      and in_trace = ref 0
      and bad = ref []
      and finished = ref false in
      let k = ref 1 in
      while (not !finished) && !k <= 2000 do
        let rc =
          Sys.command
            (Printf.sprintf
               "BAGUETTE_TEST_POLL=%d timeout 60 %s --time-limit 1000 --proof %s %s > %s \
                2> %s"
               !k (Filename.quote binary)
               (Filename.quote (file "p"))
               (Filename.quote (file "m.fzn"))
               (Filename.quote (file "out"))
               (Filename.quote (file "err")))
        in
        let o = read_file (file "out") and e = read_file (file "err") in
        let is_stopped = m6_says e "limit: reached" in
        let vrc, vout = m6_veripb veripb dir (file "p.opb") (file "p.pbp") in
        let ok =
          rc = 0 && vrc = 0
          &&
          if is_stopped then
            m6_says o "=====UNKNOWN====="
            && (not (m6_says o "UNSATISFIABLE"))
            && m6_says vout "VERIFIED NO CONCLUSION"
          else
            m6_says o "=====UNSATISFIABLE=====" && m6_says vout "VERIFIED UNSATISFIABLE"
        in
        if not ok then bad := !k :: !bad;
        if is_stopped then (
          incr stopped;
          if m6_says e " at=trace " then incr in_trace)
        else finished := true;
        incr k
      done;
      check
        (Printf.sprintf
           "D-0299: a stop at every ask of one run (%d stopped runs), then one unstopped"
           !stopped)
        (!finished && !stopped > 0);
      check
        (Printf.sprintf
           "D-0299: every proof accepted, stopped ones as NO CONCLUSION and claiming \
            nothing (bad K: %s)"
           (String.concat "," (List.rev_map string_of_int !bad)))
        (!bad = []);
      check
        (Printf.sprintf "D-0299: stops land inside the trace's lines (%d at=trace)"
           !in_trace)
        (!in_trace > 0);
      List.iter
        (fun f -> Sys.remove (Filename.concat dir f))
        (Array.to_list (Sys.readdir dir));
      Sys.rmdir dir

let test_d0285_empty_database () =
  match (m9_binary (), veripb_path ()) with
  | None, _ ->
      incr failures;
      print_endline
        "FAIL D-0285: bin/main.exe was not found, the stopped runs were NOT run"
  | _, None ->
      incr failures;
      print_endline "FAIL D-0285: no veripb, the stopped proofs were NOT checked"
  | Some binary, Some veripb ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0285" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let file f = Filename.concat dir f in
      List.iter
        (fun (what, src) ->
          let oc = open_out (file "m.fzn") in
          output_string oc src;
          close_out oc;
          List.iter
            (fun (nodes, search) ->
              let rc =
                Sys.command
                  (Printf.sprintf
                     "BAGUETTE_NODE_LIMIT=%d timeout 60 %s %s --proof %s %s > %s 2> %s"
                     nodes (Filename.quote binary) search
                     (Filename.quote (file "p"))
                     (Filename.quote (file "m.fzn"))
                     (Filename.quote (file "out"))
                     (Filename.quote (file "err")))
              in
              let o = read_file (file "out") and e = read_file (file "err") in
              let opb = read_file (file "p.opb") in
              let tag =
                Printf.sprintf "D-0285 (%s, node limit %d%s)" what nodes
                  (if search = "" then "" else ", " ^ search)
              in
              check
                (Printf.sprintf "%s: stopped, exit 0, nothing claimed" tag)
                (rc = 0 && m6_says e "limit: reached" && not (m6_says o "=========="));
              check
                (Printf.sprintf "%s: the .opb has no row" tag)
                (m6_says opb "#constraint= 0");
              let vrc, vout = m6_veripb veripb dir (file "p.opb") (file "p.pbp") in
              check
                (Printf.sprintf "%s: veripb accepts the stopped proof as BOUNDS" tag)
                (vrc = 0 && m6_says vout "s VERIFIED BOUNDS");
              if vrc <> 0 then print_endline vout)
            [ (0, ""); (1, "--fixed-search"); (1, "") ])
        d0285_models;
      (* Node 0: the writer ends a proof before the search ([conclude_interrupted], the
         D-0263 stop) over an .opb with no row. *)
      let oc = open_out (file "w.opb") in
      output_string oc "* #variable= 0 #constraint= 0\nmin: +4 ;\n";
      close_out oc;
      let poc = open_out (file "w.pbp") in
      let w = Writer.create ~audit:true poc in
      Writer.header w ~n_model_constraints:0;
      Writer.set_stop_verdict w (fun () ->
          Writer.Floor_and_incumbent { floor = 4; incumbent = None });
      Writer.conclude_interrupted w;
      close_out poc;
      let pbp = read_file (file "w.pbp") in
      check "D-0285 (node 0): the floor cites its own trivial line"
        (m6_says pbp "@c1 rup >= 0 ;" && m6_says pbp "conclusion BOUNDS 4 : @c1 INF ;");
      let vrc, vout = m6_veripb veripb dir (file "w.opb") (file "w.pbp") in
      check "D-0285 (node 0): veripb accepts it, BOUNDS 4 <= obj <= INF"
        (vrc = 0 && m6_says vout "BOUNDS 4 <= obj <= INF");
      if vrc <> 0 then print_endline vout;
      (* And a model WITH a row writes what it always wrote: no extra line. *)
      let poc = open_out (file "x.pbp") in
      let w = Writer.create ~audit:true poc in
      Writer.header w ~n_model_constraints:1;
      Writer.set_stop_verdict w (fun () ->
          Writer.Floor_and_incumbent { floor = 4; incumbent = None });
      Writer.conclude_interrupted w;
      close_out poc;
      let pbp = read_file (file "x.pbp") in
      check "D-0285: with a model row the floor cites nothing, as before"
        (m6_says pbp "conclusion BOUNDS 4 INF ;" && not (m6_says pbp "rup"));
      List.iter
        (fun f -> Sys.remove (Filename.concat dir f))
        (Array.to_list (Sys.readdir dir));
      Sys.rmdir dir

let test_d0278_poll () =
  match (m9_binary (), veripb_path ()) with
  | None, _ ->
      incr failures;
      print_endline "FAIL D-0278: bin/main.exe was not found, the stop was NOT run"
  | _, None ->
      incr failures;
      print_endline "FAIL D-0278: no veripb, the stopped proofs were NOT checked"
  | Some binary, Some veripb ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0278" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let file f = Filename.concat dir f in
      let fzn = file "m.fzn" in
      let oc = open_out fzn in
      output_string oc d0278_src;
      close_out oc;
      let run env flags =
        List.iter
          (fun f -> if Sys.file_exists (file f) then Sys.remove (file f))
          [ "p.opb"; "p.pbp" ];
        let rc =
          Sys.command
            (Printf.sprintf "%s timeout 120 %s %s %s > %s 2> %s" env
               (Filename.quote binary) flags (Filename.quote fzn)
               (Filename.quote (file "out"))
               (Filename.quote (file "err")))
        in
        (rc, read_file (file "out"), read_file (file "err"))
      in
      (* K = 1: the first ask, inside the root's first propagator loop that polls. For the
         first conflict's 1UIP walk, the smallest K whose stop lands there: how many asks
         come before the walk depends on every polling site (D-0299 added the lines of a
         derivation and of a trace entry, under the proof only), so it is searched for,
         in each mode, rather than pinned. *)
      List.iter
        (fun (k_fixed, at) ->
          List.iter
            (fun proof ->
              let flags =
                if proof then Printf.sprintf "--time-limit 1000 --proof %s" (file "p")
                else "--time-limit 1000 --no-proof"
              in
              let attempt k = (k, run (Printf.sprintf "BAGUETTE_TEST_POLL=%d" k) flags) in
              let k, (rc, o, e) =
                match k_fixed with
                | Some k -> attempt k
                | None ->
                    let rec find k =
                      let ((_, (_, _, e)) as r) = attempt k in
                      if k >= 64 || m6_says e (Printf.sprintf " at=%s " at) then r
                      else find (k + 1)
                    in
                    find 1
              in
              let what =
                Printf.sprintf "D-0278 (K=%d, %s)" k
                  (if proof then "proof" else "no proof")
              in
              check (Printf.sprintf "%s: exit 0 (got %d)" what rc) (rc = 0);
              check
                (Printf.sprintf "%s: a `limit: reached` line, at=%s" what at)
                (m6_says e "limit: reached time-limit=1000s"
                && m6_says e (Printf.sprintf " at=%s " at));
              check
                (Printf.sprintf "%s: stdout claims nothing (=====UNKNOWN=====)" what)
                (m6_says o "=====UNKNOWN====="
                && (not (m6_says o "=========="))
                && not (m6_says o "UNSATISFIABLE"));
              if not (m6_says e (Printf.sprintf " at=%s " at)) then
                Printf.printf "  stderr:\n%s" e;
              if proof then (
                let vrc, vout = m6_veripb veripb dir (file "p.opb") (file "p.pbp") in
                check
                  (Printf.sprintf "%s: veripb accepts the ended proof as NO CONCLUSION"
                     what)
                  (vrc = 0 && m6_says vout "VERIFIED NO CONCLUSION");
                if vrc <> 0 then print_endline vout))
            [ true; false ])
        [ (Some 1, "propagation"); (None, "analysis") ];
      (* Without --time-limit the knob stops nothing: the run answers as it always did. *)
      let rc, o, e = run "BAGUETTE_TEST_POLL=1" "--no-proof" in
      let rc0, o0, _ = run "" "--no-proof" in
      check "D-0278: without --time-limit the knob changes nothing"
        (rc = 0 && rc0 = 0 && o = o0 && m6_says o "----------" && not (m6_says e "limit:"));
      let rc, _, _ = run "BAGUETTE_TEST_POLL=0" "--time-limit 1000 --no-proof" in
      check
        (Printf.sprintf "D-0278: a knob that is not a positive count is refused (exit %d)"
           rc)
        (rc = 2);
      List.iter
        (fun f -> Sys.remove (Filename.concat dir f))
        (Array.to_list (Sys.readdir dir));
      Sys.rmdir dir

(* M11-complexity-T18 (D-0216): an all_different's Hall derivations are rebuilt per
   pruning, and on 2011_black-hole_10 under native `table` 156 removals under a 47-variable
   Hall set rebuilt 8.3 M pairwise at-most-one nodes at the root, nearly all of them
   hash-consing hits (55 G instructions; the element decomposition before it, 12.7 G).
   [Alldiff.reuse] hands a node back when building it again would return it. The scene: six
   variables confined to 1..6 (the Hall set) and four more over 1..7, each pushed to 7 by a
   derivation over the six plus itself, so the four meet on 7 and the root is refuted, and
   every derivation is forced. With reuse the Hall set's pairs are built once, without it
   every pruning rebuilds them; the proof must be the same bytes either way, and veripb
   must accept it. The scope is compiled with the PAIRWISE rows ([Encoding.Pairs]), the form
   whose at-most-one inductions this counts: under the per-value rows (the default since
   D-0385) the at-most-one over the Hall set is the per-value line narrowed by axioms, no
   pair is built either way, and the count would be 0 against 0. *)
let d0216_src =
  let b = Buffer.create 512 in
  for i = 1 to 6 do
    Buffer.add_string b (Printf.sprintf "var 1..6: h%d;\n" i)
  done;
  for i = 1 to 4 do
    Buffer.add_string b (Printf.sprintf "var 1..7: y%d;\n" i)
  done;
  Buffer.add_string b
    "constraint all_different_int([h1,h2,h3,h4,h5,h6,y1,y2,y3,y4]);\nsolve satisfy;\n";
  Buffer.contents b

let test_d0216_amo_reuse () =
  let dir = Filename.temp_file "baguette_d0216" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o755;
  let saved_hc = !Explanation.hashcons and saved_reuse = !Alldiff.amo_reuse in
  let run reuse =
    Explanation.set_hashcons true;
    Alldiff.amo_reuse := reuse;
    Counters.c.pair_builds <- 0;
    let name = if reuse then "reuse" else "rebuild" in
    let opb, proof, outcome =
      Encoding.For_tests.with_default
        (fun c -> { c with Encoding.alldiff_rows = Encoding.Pairs })
        (fun () -> el_solve dir name d0216_src)
    in
    (opb, proof, outcome, Counters.c.pair_builds)
  in
  Fun.protect
    ~finally:(fun () ->
      Explanation.set_hashcons saved_hc;
      Alldiff.amo_reuse := saved_reuse)
    (fun () ->
      let _, proof_off, out_off, pairs_off = run false in
      let opb, proof_on, out_on, pairs_on = run true in
      let unsat = function Search.Unsat -> true | _ -> false in
      check "D-0216: the scene is refuted at the root, both ways"
        (unsat out_off && unsat out_on);
      check "D-0216: the proof is the same bytes with and without reuse"
        (String.equal proof_off proof_on);
      (* The three prunings after the first find the Hall set's own pairs, C(6,2) per
         value over six values, instead of building them: 3 * 6 * 15 = 270 fewer builds
         (673 against 403 when written; the rest is the first pruning and the conflict,
         built once either way). *)
      check
        (Printf.sprintf
           "D-0216: reuse skips the Hall set's pairs in the three later prunings (%d \
            against %d, want at least 270 fewer)"
           pairs_on pairs_off)
        (pairs_off - pairs_on >= 3 * 6 * 15);
      match veripb_path () with
      | None ->
          incr failures;
          Printf.printf "FAIL D-0216: veripb not found -- the proof was NOT checked.\n"
      | Some veripb ->
          let pbp = Filename.concat dir "reuse.pbp" in
          let rc, log = m6_veripb veripb dir opb pbp in
          check "D-0216: veripb accepts the proof" (rc = 0);
          if rc <> 0 then Printf.printf "  veripb said:\n%s\n" log);
  List.iter
    (fun f -> Sys.remove (Filename.concat dir f))
    (Array.to_list (Sys.readdir dir));
  Sys.rmdir dir

(* M20-pernode-T4 (D-0242): the removals one Regin set justifies share its at-least-one
   lines ([Alldiff.alo_lines]), handed back when building them again would return them.
   The scene: h1..h3 over 1..5 lose 2 and 4 at the root, so they are a Hall set over the
   value SET {1, 3, 5}, which no interval states (stage 1 sees [1, 5] with three
   variables); y1..y3 over 1..6 lose 1, 3 and 5 to Regin under that one set. Their sum
   at most 8 then leaves them {2, 4} between three, and the root conflict cites the
   removals of 1 and 3 from each, which forces their derivations. The proof must be the
   same bytes with and without the memo, the memo must be what the later removals used,
   and veripb must accept the proof. *)
let d0242_src =
  "var 1..5: h1;\n\
   var 1..5: h2;\n\
   var 1..5: h3;\n\
   var 1..6: y1;\n\
   var 1..6: y2;\n\
   var 1..6: y3;\n\
   constraint int_ne(h1, 2);\n\
   constraint int_ne(h1, 4);\n\
   constraint int_ne(h2, 2);\n\
   constraint int_ne(h2, 4);\n\
   constraint int_ne(h3, 2);\n\
   constraint int_ne(h3, 4);\n\
   constraint int_lin_le([1,1,1],[y1,y2,y3],8);\n\
   constraint all_different_int([h1,h2,h3,y1,y2,y3]);\n\
   solve satisfy;\n"

let test_d0242_alo_reuse () =
  let dir = Filename.temp_file "baguette_d0242" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o755;
  let saved_hc = !Explanation.hashcons and saved_reuse = !Alldiff.amo_reuse in
  let run reuse =
    Explanation.set_hashcons true;
    Alldiff.amo_reuse := reuse;
    Counters.c.memo_hits <- 0;
    let name = if reuse then "reuse" else "rebuild" in
    let opb, proof, outcome = el_solve dir name d0242_src in
    (opb, proof, outcome, Counters.c.memo_hits)
  in
  Fun.protect
    ~finally:(fun () ->
      Explanation.set_hashcons saved_hc;
      Alldiff.amo_reuse := saved_reuse)
    (fun () ->
      let _, proof_off, out_off, hits_off = run false in
      let opb, proof_on, out_on, hits_on = run true in
      let unsat = function Search.Unsat -> true | _ -> false in
      check "D-0242: the scene is refuted at the root, both ways"
        (unsat out_off && unsat out_on);
      check "D-0242: the proof is the same bytes with and without the memo"
        (String.equal proof_off proof_on);
      check
        (Printf.sprintf
           "D-0242: the eight removals after the first reuse the set's at-least-one \
            lines (%d hits with the memo, %d without)"
           hits_on hits_off)
        (hits_on >= 8 && hits_off = 0);
      match veripb_path () with
      | None ->
          incr failures;
          Printf.printf "FAIL D-0242: veripb not found -- the proof was NOT checked.\n"
      | Some veripb ->
          let pbp = Filename.concat dir "reuse.pbp" in
          let rc, log = m6_veripb veripb dir opb pbp in
          check "D-0242: veripb accepts the proof" (rc = 0);
          if rc <> 0 then Printf.printf "  veripb said:\n%s\n" log);
  List.iter
    (fun f -> Sys.remove (Filename.concat dir f))
    (Array.to_list (Sys.readdir dir));
  Sys.rmdir dir

(* M22-review-T5 (D-0248): a proof that cannot be written. The proof's directory does not
   exist, or the .pbp or the .opb is /dev/full (a symlink to it, since the CLI appends the
   suffixes). Each run must end with exit 6 and ONE line on stderr naming the failure and
   saying the proof is incomplete, print no verdict on stdout, and not die on the
   runtime's `Fatal error: exception Sys_error`, which is what it did before (exit 2,
   usage's status). *)
let m22t5_model =
  "var 1..3: x :: output_var;\n\
   var 1..3: y :: output_var;\n\
   constraint int_lin_le([1, 1], [x, y], 3);\n\
   solve satisfy;\n"

let test_m22t5_write_failure_cli () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline
        "FAIL M22-review-T5: bin/main.exe was not found above the test's cwd, so the \
         write-failure lane was NOT run. Build bin/ first (`dune build bin/`)."
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_m22t5" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let fzn = Filename.concat dir "m.fzn" in
      let oc = open_out fzn in
      output_string oc m22t5_model;
      close_out oc;
      let starts_with ~prefix str =
        String.length str >= String.length prefix
        && String.sub str 0 (String.length prefix) = prefix
      in
      let contains str ~needle =
        let n = String.length needle and l = String.length str in
        let rec go i = i + n <= l && (String.sub str i n = needle || go (i + 1)) in
        go 0
      in
      let case name prefix =
        let rc, o, e =
          m9_run binary ~cwd:dir
            (Printf.sprintf "%s --proof %s" (Filename.quote fzn) prefix)
        in
        let lines = List.filter (fun l -> l <> "") (String.split_on_char '\n' e) in
        check ("M22-T5 " ^ name ^ ": exit 6") (rc = 6);
        check
          ("M22-T5 " ^ name
         ^ ": one line on stderr, the write failure, the proof INCOMPLETE")
          (match lines with
          | [ l ] ->
              starts_with ~prefix:"baguette: a write failed (" l
              && contains l ~needle:"INCOMPLETE"
          | _ -> false);
        check
          ("M22-T5 " ^ name ^ ": no uncaught exception")
          (not (contains e ~needle:"Fatal error"));
        check ("M22-T5 " ^ name ^ ": no verdict on stdout") (o = "");
        if rc <> 6 || List.length lines <> 1 then
          Printf.printf "  rc=%d stderr:\n%s\n" rc e
      in
      case "missing directory" "nodir/p";
      let full name =
        Sys.command
          (Printf.sprintf "ln -s /dev/full %s"
             (Filename.quote (Filename.concat dir name)))
        = 0
      in
      if Sys.file_exists "/dev/full" && full "q.pbp" && full "r.opb" then (
        case ".pbp on a full disk" "q";
        case ".opb on a full disk" "r")
      else
        print_endline
          "note M22-review-T5: /dev/full does not exist here, the two full-disk cases \
           did not run";
      m9_rm_rf dir

(* D-0295 (M22-review-T10): the command line as a table ([cli_options] in bin/main.ml).
   Two checks. (a) Every command line below exits as origin/main's binary did when the
   table was written, with the same first stderr line (the refusal's own message; a
   `limit:` line up to its clock readings) and the usage text exactly when it printed it:
   options alone, with a bad or a missing value, repeated, the contradictions in both
   orders, unknown options, two models, no model, and the environment variables with good
   and bad values. Expected values were taken from that base binary (D-0295 section 3),
   on this lane's own two models. (b) The table and the hand-written usage text name the
   same options: every name in the table but `-h` and `--help` is in the usage text, and
   every option the usage text names is in the table. *)
let d0295_sat_src = m7t32_sat_src
let d0295_opt_src = fz_optimisation_model

let d0295_cli_cases =
  [
    ("", "--proof-comments --proof pp s.fzn", 0, "", false);
    ("", "--proof-comments --proof pp o.fzn", 0, "", false);
    ("", "--proof-comments", 2, "", true);
    ( "",
      "--all s.fzn",
      3,
      "baguette: every solution (-a, --all) on a satisfaction model is not implemented: \
       the search stops at the first solution, and the proof has no shape yet for \"no \
       other solution\" (VeriPB's solx needs a preserved set; M7-T32, D-0150). Re-run \
       without it.",
      false );
    ("", "--all o.fzn", 0, "", false);
    ("", "--all", 2, "", true);
    ("", "--no-proof s.fzn", 0, "", false);
    ("", "--no-proof o.fzn", 0, "", false);
    ("", "--no-proof", 2, "", true);
    ("", "--e2e --proof pp s.fzn", 0, "", false);
    ("", "--e2e --proof pp o.fzn", 0, "", false);
    ( "",
      "--e2e",
      2,
      "baguette: --e2e writes a proof to be checked against cake_pb_cp's .opb, so it \
       needs --proof PREFIX.",
      false );
    ("", "--fixed-search s.fzn", 0, "", false);
    ("", "--fixed-search o.fzn", 0, "", false);
    ("", "--fixed-search", 2, "", true);
    ("", "--phase-saving s.fzn", 0, "", false);
    ("", "--phase-saving o.fzn", 0, "", false);
    ("", "--phase-saving", 2, "", true);
    ("", "--reuse-trail s.fzn", 0, "", false);
    ("", "--reuse-trail", 2, "", true);
    ("", "--cdcl", 2, "", true);
    ( "",
      "-a s.fzn",
      3,
      "baguette: every solution (-a, --all) on a satisfaction model is not implemented: \
       the search stops at the first solution, and the proof has no shape yet for \"no \
       other solution\" (VeriPB's solx needs a preserved set; M7-T32, D-0150). Re-run \
       without it.",
      false );
    ("", "-a", 2, "", true);
    ("", "-i", 2, "", true);
    ("", "-f", 2, "", true);
    ( "",
      "-v s.fzn",
      0,
      "baguette: -v: search=alternate restarts=luby:100 phase-saving=true \
       time-limit=none threads=1 improving-solutions=every-one (printed anyway)",
      false );
    ( "",
      "-v o.fzn",
      0,
      "baguette: -v: search=alternate restarts=luby:100 phase-saving=true \
       time-limit=none threads=1 improving-solutions=every-one (printed anyway)",
      false );
    ("", "-v", 2, "", true);
    ("", "-h s.fzn", 2, "", true);
    ("", "-h o.fzn", 2, "", true);
    ("", "-h", 2, "", true);
    ("", "--help s.fzn", 2, "", true);
    ("", "--help o.fzn", 2, "", true);
    ("", "--help", 2, "", true);
    ("", "s.fzn --proof", 2, "", true);
    ( "",
      "--max-order-width abc s.fzn",
      2,
      "--max-order-width: \"abc\" is not a limit. Give a non-negative integer, or `none` \
       for no limit.",
      true );
    ( "",
      "--max-order-width -1 s.fzn",
      2,
      "--max-order-width: \"-1\" is not a limit. Give a non-negative integer, or `none` \
       for no limit.",
      true );
    ("", "s.fzn --max-order-width", 2, "", true);
    ( "",
      "--max-direct-values x s.fzn",
      2,
      "--max-direct-values: \"x\" is not a limit. Give a non-negative integer, or `none` \
       for no limit.",
      true );
    ("", "s.fzn --max-direct-values", 2, "", true);
    ( "",
      "--width-warn 1e3 s.fzn",
      2,
      "--width-warn: \"1e3\" is not a limit. Give a non-negative integer, or `none` for \
       no limit.",
      true );
    ("", "s.fzn --width-warn", 2, "", true);
    ( "",
      "--max-encoding-clauses many s.fzn",
      2,
      "--max-encoding-clauses: \"many\" is not a limit. Give a non-negative integer, or \
       `none` for no limit.",
      true );
    ("", "s.fzn --max-encoding-clauses", 2, "", true);
    ( "",
      "--max-heap-mb -5 s.fzn",
      2,
      "--max-heap-mb: \"-5\" is not a limit. Give a non-negative integer, or `none` for \
       no limit.",
      true );
    ("", "s.fzn --max-heap-mb", 2, "", true);
    ( "",
      "--bits-above w s.fzn",
      2,
      "--bits-above: \"w\" is not a limit. Give a non-negative integer, or `none` for no \
       limit.",
      true );
    ("", "s.fzn --bits-above", 2, "", true);
    ("", "--time-limit 0 s.fzn", 0, "limit: reached time-limit=0s", false);
    ( "",
      "--time-limit -1 s.fzn",
      2,
      "--time-limit: \"-1\" is not a number of seconds. Give a non-negative number.",
      true );
    ( "",
      "--time-limit inf s.fzn",
      2,
      "--time-limit: \"inf\" is not a number of seconds. Give a non-negative number.",
      true );
    ( "",
      "--time-limit nan s.fzn",
      2,
      "--time-limit: \"nan\" is not a number of seconds. Give a non-negative number.",
      true );
    ( "",
      "--time-limit abc s.fzn",
      2,
      "--time-limit: \"abc\" is not a number of seconds. Give a non-negative number.",
      true );
    ("", "s.fzn --time-limit", 2, "", true);
    ( "",
      "--restarts bogus s.fzn",
      2,
      "--restarts: \"bogus\" is not a restart policy: none | luby[:U] | geom[:U[:F]] | \
       lbd[:W[:K]] | stable[:U]",
      true );
    ( "",
      "--restarts luby:x s.fzn",
      2,
      "--restarts: the Luby unit \"x\" is not an integer >= 1",
      true );
    ("", "s.fzn --restarts", 2, "", true);
    ( "",
      "--search random s.fzn",
      2,
      "--search: \"random\" is not annotation, activity or alternate",
      true );
    ("", "s.fzn --search", 2, "", true);
    ("", "--cdcl --chrono -1 s.fzn", 2, "--chrono: \"-1\" is not a level count >= 0", true);
    ("", "--cdcl --chrono x s.fzn", 2, "--chrono: \"x\" is not a level count >= 0", true);
    ("", "s.fzn --chrono", 2, "", true);
    (* D-0328: the free search is the CDCL loop by default, so --chrono is refused only
       where the loop is off: under --fixed-search, and under --no-cdcl. *)
    ( "",
      "--fixed-search --chrono 0 --chrono 0 s.fzn",
      2,
      "baguette: --chrono (or BAGUETTE_CHRONO) sets how far the CDCL loop backjumps, and \
       needs --cdcl (or BAGUETTE_CDCL=1).",
      false );
    ( "",
      "--no-cdcl --chrono 0 s.fzn",
      2,
      "baguette: --chrono (or BAGUETTE_CHRONO) sets how far the CDCL loop backjumps, and \
       needs --cdcl (or BAGUETTE_CDCL=1).",
      false );
    ("", "--chrono 0 s.fzn", 0, "", false);
    ( "",
      "-n 3 s.fzn",
      3,
      "baguette: -n 3 on a satisfaction model is not implemented: the search stops at \
       the first solution, and the proof has no shape yet for \"no other solution\" \
       (VeriPB's solx needs a preserved set; M7-T32, D-0150). Re-run without it.",
      false );
    ("", "-n 0 s.fzn", 2, "-n: \"0\" is not a positive integer.", true);
    ("", "-n x s.fzn", 2, "-n: \"x\" is not a positive integer.", true);
    ("", "s.fzn -n", 2, "", true);
    ("", "-t 0 s.fzn", 0, "limit: reached time-limit=0s", false);
    ( "",
      "-t -5 s.fzn",
      2,
      "-t: \"-5\" is not a time limit in milliseconds (a non-negative integer).",
      true );
    ( "",
      "-t 1.5 s.fzn",
      2,
      "-t: \"1.5\" is not a time limit in milliseconds (a non-negative integer).",
      true );
    ("", "s.fzn -t", 2, "", true);
    ("", "-r x s.fzn", 2, "-r: \"x\" is not an integer seed.", true);
    ("", "s.fzn -r", 2, "", true);
    ("", "-p 0 s.fzn", 2, "-p: \"0\" is not a positive integer.", true);
    ("", "-p x s.fzn", 2, "-p: \"x\" is not a positive integer.", true);
    ("", "s.fzn -p", 2, "", true);
    ( "",
      "--no-proof --proof pp s.fzn",
      2,
      "baguette: --no-proof and --proof PREFIX contradict each other: one asks for no \
       proof and the other for where to write it. Give one of them.",
      false );
    ( "",
      "--proof pp --no-proof s.fzn",
      2,
      "baguette: --no-proof and --proof PREFIX contradict each other: one asks for no \
       proof and the other for where to write it. Give one of them.",
      false );
    ( "",
      "--no-proof --proof pp o.fzn",
      2,
      "baguette: --no-proof and --proof PREFIX contradict each other: one asks for no \
       proof and the other for where to write it. Give one of them.",
      false );
    ( "",
      "--proof pp --no-proof o.fzn",
      2,
      "baguette: --no-proof and --proof PREFIX contradict each other: one asks for no \
       proof and the other for where to write it. Give one of them.",
      false );
    ( "",
      "-f --fixed-search s.fzn",
      2,
      "baguette: -f (the free search) and --fixed-search (the fixed search) contradict \
       each other. Give one.",
      false );
    ( "",
      "--fixed-search -f s.fzn",
      2,
      "baguette: -f (the free search) and --fixed-search (the fixed search) contradict \
       each other. Give one.",
      false );
    ( "",
      "-f --fixed-search o.fzn",
      2,
      "baguette: -f (the free search) and --fixed-search (the fixed search) contradict \
       each other. Give one.",
      false );
    ( "",
      "--fixed-search -f o.fzn",
      2,
      "baguette: -f (the free search) and --fixed-search (the fixed search) contradict \
       each other. Give one.",
      false );
    ( "",
      "--e2e --no-proof s.fzn",
      2,
      "baguette: --e2e writes a proof to be checked against cake_pb_cp's .opb, so it \
       needs --proof PREFIX.",
      false );
    ( "",
      "--no-proof --e2e s.fzn",
      2,
      "baguette: --e2e writes a proof to be checked against cake_pb_cp's .opb, so it \
       needs --proof PREFIX.",
      false );
    ( "",
      "--e2e --no-proof o.fzn",
      2,
      "baguette: --e2e writes a proof to be checked against cake_pb_cp's .opb, so it \
       needs --proof PREFIX.",
      false );
    ( "",
      "--no-proof --e2e o.fzn",
      2,
      "baguette: --e2e writes a proof to be checked against cake_pb_cp's .opb, so it \
       needs --proof PREFIX.",
      false );
    ( "",
      "-a -n 2 s.fzn",
      3,
      "baguette: every solution (-a, --all) on a satisfaction model is not implemented: \
       the search stops at the first solution, and the proof has no shape yet for \"no \
       other solution\" (VeriPB's solx needs a preserved set; M7-T32, D-0150). Re-run \
       without it.",
      false );
    ( "",
      "-n 2 -a s.fzn",
      3,
      "baguette: every solution (-a, --all) on a satisfaction model is not implemented: \
       the search stops at the first solution, and the proof has no shape yet for \"no \
       other solution\" (VeriPB's solx needs a preserved set; M7-T32, D-0150). Re-run \
       without it.",
      false );
    ( "",
      "-i -a s.fzn",
      3,
      "baguette: every solution (-a, --all) on a satisfaction model is not implemented: \
       the search stops at the first solution, and the proof has no shape yet for \"no \
       other solution\" (VeriPB's solx needs a preserved set; M7-T32, D-0150). Re-run \
       without it.",
      false );
    ( "",
      "-a -i s.fzn",
      3,
      "baguette: every solution (-a, --all) on a satisfaction model is not implemented: \
       the search stops at the first solution, and the proof has no shape yet for \"no \
       other solution\" (VeriPB's solx needs a preserved set; M7-T32, D-0150). Re-run \
       without it.",
      false );
    ( "",
      "--all -i s.fzn",
      3,
      "baguette: every solution (-a, --all) on a satisfaction model is not implemented: \
       the search stops at the first solution, and the proof has no shape yet for \"no \
       other solution\" (VeriPB's solx needs a preserved set; M7-T32, D-0150). Re-run \
       without it.",
      false );
    ( "",
      "-i --all s.fzn",
      3,
      "baguette: every solution (-a, --all) on a satisfaction model is not implemented: \
       the search stops at the first solution, and the proof has no shape yet for \"no \
       other solution\" (VeriPB's solx needs a preserved set; M7-T32, D-0150). Re-run \
       without it.",
      false );
    ( "",
      "--max-order-width 2 --bits-above none s.fzn",
      3,
      "s.fzn:1:1: error: variable `a` is declared over 1..4, a width of 3, and \
       baguette's limit is 2. Every integer variable is given the order encoding \
       eagerly, so a declared width of w costs w-1 ladder clauses in the .opb before any \
       constraint is posted, and makes every justification that cancels this variable's \
       contribution Theta(w) literals long. Measured: two variables declared 0..999999 \
       produce a 156 MB .opb and a single 29.8 MB proof line, for a model that is \
       infeasible by inspection -- a proof the checker accepts and nobody can store or \
       review. This model is legal FlatZinc; the limit is baguette's, and refusing is \
       deliberate rather than a defect. Narrow the declared domain, or rescale the model \
       so the same question fits a smaller one. M7-T1: this refusal is OFF by default; \
       you are seeing it because a width limit was asked for with --max-order-width or \
       BAGUETTE_MAX_ORDER_WIDTH.",
      false );
    ( "",
      "--bits-above none --max-order-width 2 s.fzn",
      3,
      "s.fzn:1:1: error: variable `a` is declared over 1..4, a width of 3, and \
       baguette's limit is 2. Every integer variable is given the order encoding \
       eagerly, so a declared width of w costs w-1 ladder clauses in the .opb before any \
       constraint is posted, and makes every justification that cancels this variable's \
       contribution Theta(w) literals long. Measured: two variables declared 0..999999 \
       produce a 156 MB .opb and a single 29.8 MB proof line, for a model that is \
       infeasible by inspection -- a proof the checker accepts and nobody can store or \
       review. This model is legal FlatZinc; the limit is baguette's, and refusing is \
       deliberate rather than a defect. Narrow the declared domain, or rescale the model \
       so the same question fits a smaller one. M7-T1: this refusal is OFF by default; \
       you are seeing it because a width limit was asked for with --max-order-width or \
       BAGUETTE_MAX_ORDER_WIDTH.",
      false );
    ( "",
      "--max-order-width 2 --bits-above none o.fzn",
      3,
      "o.fzn:1:1: error: variable `x` is declared over 0..5, a width of 5, and \
       baguette's limit is 2. Every integer variable is given the order encoding \
       eagerly, so a declared width of w costs w-1 ladder clauses in the .opb before any \
       constraint is posted, and makes every justification that cancels this variable's \
       contribution Theta(w) literals long. Measured: two variables declared 0..999999 \
       produce a 156 MB .opb and a single 29.8 MB proof line, for a model that is \
       infeasible by inspection -- a proof the checker accepts and nobody can store or \
       review. This model is legal FlatZinc; the limit is baguette's, and refusing is \
       deliberate rather than a defect. Narrow the declared domain, or rescale the model \
       so the same question fits a smaller one. M7-T1: this refusal is OFF by default; \
       you are seeing it because a width limit was asked for with --max-order-width or \
       BAGUETTE_MAX_ORDER_WIDTH.",
      false );
    ( "",
      "--bits-above none --max-order-width 2 o.fzn",
      3,
      "o.fzn:1:1: error: variable `x` is declared over 0..5, a width of 5, and \
       baguette's limit is 2. Every integer variable is given the order encoding \
       eagerly, so a declared width of w costs w-1 ladder clauses in the .opb before any \
       constraint is posted, and makes every justification that cancels this variable's \
       contribution Theta(w) literals long. Measured: two variables declared 0..999999 \
       produce a 156 MB .opb and a single 29.8 MB proof line, for a model that is \
       infeasible by inspection -- a proof the checker accepts and nobody can store or \
       review. This model is legal FlatZinc; the limit is baguette's, and refusing is \
       deliberate rather than a defect. Narrow the declared domain, or rescale the model \
       so the same question fits a smaller one. M7-T1: this refusal is OFF by default; \
       you are seeing it because a width limit was asked for with --max-order-width or \
       BAGUETTE_MAX_ORDER_WIDTH.",
      false );
    ( "",
      "-v -f s.fzn",
      0,
      "baguette: -v: search=alternate restarts=luby:100 phase-saving=true \
       time-limit=none threads=1 improving-solutions=every-one (printed anyway)",
      false );
    ( "",
      "-f -v s.fzn",
      0,
      "baguette: -v: search=alternate restarts=luby:100 phase-saving=true \
       time-limit=none threads=1 improving-solutions=every-one (printed anyway)",
      false );
    ( "",
      "-v -f o.fzn",
      0,
      "baguette: -v: search=alternate restarts=luby:100 phase-saving=true \
       time-limit=none threads=1 improving-solutions=every-one (printed anyway)",
      false );
    ( "",
      "-f -v o.fzn",
      0,
      "baguette: -v: search=alternate restarts=luby:100 phase-saving=true \
       time-limit=none threads=1 improving-solutions=every-one (printed anyway)",
      false );
    ("", "--bogus s.fzn", 2, "unknown option: --bogus", true);
    ("", "-x s.fzn", 2, "unknown option: -x", true);
    ("", "- s.fzn", 2, "unknown option: -", true);
    ("", "-- s.fzn", 2, "unknown option: --", true);
    ("", "--PROOF pp s.fzn", 2, "unknown option: --PROOF", true);
    ("", "--proof=pp s.fzn", 2, "unknown option: --proof=pp", true);
    ("", "s.fzn o.fzn", 2, "", true);
    ("", "s.fzn extra", 2, "", true);
    ("", "", 2, "", true);
    ("", "nosuch.fzn", 2, "no such file: nosuch.fzn", false);
    ("", "-q", 2, "unknown option: -q", true);
    ("", "'' s.fzn", 2, "", true);
    ("", "--time-limit", 2, "", true);
    ("", "-n", 2, "", true);
    ( "BAGUETTE_MAX_ORDER_WIDTH=abc",
      "s.fzn",
      2,
      "BAGUETTE_MAX_ORDER_WIDTH: \"abc\" is not a limit. Give a non-negative integer, or \
       `none` for no limit.",
      true );
    ( "BAGUETTE_MAX_ORDER_WIDTH=abc",
      "o.fzn",
      2,
      "BAGUETTE_MAX_ORDER_WIDTH: \"abc\" is not a limit. Give a non-negative integer, or \
       `none` for no limit.",
      true );
    ( "BAGUETTE_MAX_DIRECT_VALUES=x",
      "s.fzn",
      2,
      "BAGUETTE_MAX_DIRECT_VALUES: \"x\" is not a limit. Give a non-negative integer, or \
       `none` for no limit.",
      true );
    ( "BAGUETTE_MAX_DIRECT_VALUES=x",
      "o.fzn",
      2,
      "BAGUETTE_MAX_DIRECT_VALUES: \"x\" is not a limit. Give a non-negative integer, or \
       `none` for no limit.",
      true );
    ( "BAGUETTE_WIDTH_WARN=bad",
      "s.fzn",
      2,
      "BAGUETTE_WIDTH_WARN: \"bad\" is not a limit. Give a non-negative integer, or \
       `none` for no limit.",
      true );
    ( "BAGUETTE_WIDTH_WARN=bad",
      "o.fzn",
      2,
      "BAGUETTE_WIDTH_WARN: \"bad\" is not a limit. Give a non-negative integer, or \
       `none` for no limit.",
      true );
    ( "BAGUETTE_BITS_ABOVE=q",
      "s.fzn",
      2,
      "BAGUETTE_BITS_ABOVE: \"q\" is not a limit. Give a non-negative integer, or `none` \
       for no limit.",
      true );
    ( "BAGUETTE_BITS_ABOVE=q",
      "o.fzn",
      2,
      "BAGUETTE_BITS_ABOVE: \"q\" is not a limit. Give a non-negative integer, or `none` \
       for no limit.",
      true );
    ( "BAGUETTE_MAX_ENCODING_CLAUSES=1",
      "s.fzn",
      5,
      "baguette: the encoding budget is exhausted, and nothing further was allocated \
       (M7-T8).",
      false );
    ( "BAGUETTE_MAX_ENCODING_CLAUSES=1",
      "o.fzn",
      5,
      "baguette: the encoding budget is exhausted, and nothing further was allocated \
       (M7-T8).",
      false );
    ( "BAGUETTE_MAX_ENCODING_CLAUSES=zz",
      "s.fzn",
      2,
      "BAGUETTE_MAX_ENCODING_CLAUSES: \"zz\" is not a limit. Give a non-negative \
       integer, or `none` for no limit.",
      true );
    ( "BAGUETTE_MAX_ENCODING_CLAUSES=zz",
      "o.fzn",
      2,
      "BAGUETTE_MAX_ENCODING_CLAUSES: \"zz\" is not a limit. Give a non-negative \
       integer, or `none` for no limit.",
      true );
    ( "BAGUETTE_MAX_HEAP_MB=-1",
      "s.fzn",
      2,
      "BAGUETTE_MAX_HEAP_MB: \"-1\" is not a limit. Give a non-negative integer, or \
       `none` for no limit.",
      true );
    ( "BAGUETTE_MAX_HEAP_MB=-1",
      "o.fzn",
      2,
      "BAGUETTE_MAX_HEAP_MB: \"-1\" is not a limit. Give a non-negative integer, or \
       `none` for no limit.",
      true );
    ( "BAGUETTE_CDCL=yes",
      "s.fzn",
      2,
      "baguette: BAGUETTE_CDCL=\"yes\" is not a setting. Use 1 or 0.",
      false );
    ( "BAGUETTE_CDCL=yes",
      "o.fzn",
      2,
      "baguette: BAGUETTE_CDCL=\"yes\" is not a setting. Use 1 or 0.",
      false );
    ( "BAGUETTE_CHRONO=2",
      "--fixed-search s.fzn",
      2,
      "baguette: --chrono (or BAGUETTE_CHRONO) sets how far the CDCL loop backjumps, and \
       needs --cdcl (or BAGUETTE_CDCL=1).",
      false );
    ( "BAGUETTE_CHRONO=2",
      "--fixed-search o.fzn",
      2,
      "baguette: --chrono (or BAGUETTE_CHRONO) sets how far the CDCL loop backjumps, and \
       needs --cdcl (or BAGUETTE_CDCL=1).",
      false );
    ( "BAGUETTE_CHRONO=x",
      "s.fzn",
      2,
      "baguette: BAGUETTE_CHRONO=\"x\" is not a setting. Use a level count >= 0 or off.",
      false );
    ( "BAGUETTE_CHRONO=x",
      "o.fzn",
      2,
      "baguette: BAGUETTE_CHRONO=\"x\" is not a setting. Use a level count >= 0 or off.",
      false );
    ( "BAGUETTE_PRIORITY=bogus",
      "s.fzn",
      2,
      "Fatal error: exception Failure(\"BAGUETTE_PRIORITY=bogus: expected off, classes \
       or two (D-0246, D-0287)\")",
      false );
    ( "BAGUETTE_PRIORITY=bogus",
      "o.fzn",
      2,
      "Fatal error: exception Failure(\"BAGUETTE_PRIORITY=bogus: expected off, classes \
       or two (D-0246, D-0287)\")",
      false );
    ( "BAGUETTE_MINIMISE=bogus",
      "s.fzn",
      2,
      "baguette: BAGUETTE_MINIMISE=\"bogus\" is not a setting. Use off, root, local, rec \
       or rec-nofilter.",
      false );
    ( "BAGUETTE_MINIMISE=bogus",
      "o.fzn",
      2,
      "baguette: BAGUETTE_MINIMISE=\"bogus\" is not a setting. Use off, root, local, rec \
       or rec-nofilter.",
      false );
    ( "BAGUETTE_MAX_ORDER_WIDTH=abc",
      "--max-order-width 50 s.fzn",
      2,
      "BAGUETTE_MAX_ORDER_WIDTH: \"abc\" is not a limit. Give a non-negative integer, or \
       `none` for no limit.",
      true );
    ( "BAGUETTE_MAX_ORDER_WIDTH=5",
      "--max-order-width abc s.fzn",
      2,
      "--max-order-width: \"abc\" is not a limit. Give a non-negative integer, or `none` \
       for no limit.",
      true );
  ]

let test_d0295_cli_table () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline "FAIL D-0295: bin/main.exe was not found above the test's cwd"
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0295" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let write name src =
        let oc = open_out (Filename.concat dir name) in
        output_string oc src;
        close_out oc
      in
      write "s.fzn" d0295_sat_src;
      write "o.fzn" d0295_opt_src;
      let out = Filename.concat dir "out" and err = Filename.concat dir "err" in
      let bad = ref 0 in
      List.iter
        (fun (env, args, rc_ref, first_ref, usage_ref) ->
          let rc =
            Sys.command
              (Printf.sprintf "cd %s && env %s %s %s > %s 2> %s" (Filename.quote dir) env
                 (Filename.quote binary) args (Filename.quote out) (Filename.quote err))
          in
          let e = read_file err in
          let first =
            match String.index_opt e '\n' with Some i -> String.sub e 0 i | None -> e
          in
          let first_ok =
            if first_ref = "" then
              if usage_ref then String.starts_with ~prefix:"usage: " first else first = ""
            else if String.starts_with ~prefix:"limit: " first_ref then
              String.starts_with ~prefix:first_ref first
            else first = first_ref
          in
          let usage = count_substring ("\n" ^ e) "\nusage: baguette " > 0 in
          if not (rc = rc_ref && first_ok && usage = usage_ref) then (
            incr bad;
            Printf.printf
              "  D-0295: [%s] %s: exit %d (want %d), stderr's first line %S (want %S), \
               usage %b (want %b)\n"
              env args rc rc_ref first first_ref usage usage_ref))
        d0295_cli_cases;
      Array.iter (fun f -> Sys.remove (Filename.concat dir f)) (Sys.readdir dir);
      Sys.rmdir dir;
      check
        (Printf.sprintf
           "D-0295: %d command lines exit and refuse as origin/main's binary did"
           (List.length d0295_cli_cases))
        (!bad = 0);
      (* (b) bin/main.ml beside the binary: dune copies the source next to it. *)
      let src = Filename.concat (Filename.dirname binary) "main.ml" in
      if not (Sys.file_exists src) then (
        incr failures;
        Printf.printf "FAIL D-0295: %s not found, the table was NOT checked\n" src)
      else
        let text = read_file src in
        let rec find sub i =
          if i + String.length sub > String.length text then raise Not_found
          else if String.sub text i (String.length sub) = sub then i
          else find sub (i + 1)
        in
        let between a b =
          let i = find a 0 in
          String.sub text i (find b i - i)
        in
        let usage = between "let usage () =" "exit exit_usage" in
        let table = between "let cli_options =" "let cli_option_named" in
        let is_name_char c =
          (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c = '-'
        in
        let is_letter c = c >= 'a' && c <= 'z' in
        (* The option starting at [k] (`-x` or `--word`), if one does. *)
        let option_at s k =
          let n = String.length s in
          let start = if k + 1 < n && s.[k + 1] = '-' then k + 2 else k + 1 in
          if s.[k] <> '-' || start >= n || not (is_letter s.[start]) then None
          else
            let j = ref start in
            while !j < n && is_name_char s.[!j] do
              incr j
            done;
            Some (String.sub s k (!j - k), !j)
        in
        let collect s ~before ~after =
          let acc = ref [] in
          for k = 1 to String.length s - 1 do
            if before s.[k - 1] then
              match option_at s k with
              | Some (o, j) when after s j -> acc := o :: !acc
              | _ -> ()
          done;
          List.sort_uniq compare !acc
        in
        (* In the usage text, an option is `-x` or `--word` after a space or a `[`, and a
           single-dash one is one letter. In the table, a name is a whole string literal. *)
        let in_usage =
          List.filter
            (fun o -> String.length o = 2 || o.[1] = '-')
            (collect usage ~before:(fun c -> c = ' ' || c = '[') ~after:(fun _ _ -> true))
        in
        let in_table =
          collect table
            ~before:(fun c -> c = '"')
            ~after:(fun s j -> j < String.length s && s.[j] = '"')
        in
        let missing = List.filter (fun o -> not (List.mem o in_usage)) in_table in
        let missing = List.filter (fun o -> o <> "-h" && o <> "--help") missing in
        let extra = List.filter (fun o -> not (List.mem o in_table)) in_usage in
        check
          (Printf.sprintf
             "D-0295: the table's %d names and the usage text's %d options agree"
             (List.length in_table) (List.length in_usage))
          (missing = [] && extra = [] && List.length in_table >= 30);
        if missing <> [] || extra <> [] then
          Printf.printf
            "  in the table, not the usage: %s\n  in the usage, not the table: %s\n"
            (String.concat " " missing) (String.concat " " extra)

(* D-0313: the proof of a SATISFIABLE answer is its solution, through the CLI.

   - A satisfiable model that needs search (four pairwise different variables and one
     linear equation): by default the .pbp is the header, `sol`, and the three end lines,
     and the checker says VERIFIED SATISFIABLE. Under BAGUETTE_SAT_PROOF=full the search's
     lines are there, the proof verifies too, stdout is the same, and the two files agree
     on their header and on their last four lines, so the short proof is the full one
     with the derivation cut out.
   - THE JUDGEMENT IS STILL MADE. The short proof with the first literal of its `sol`
     line flipped is REFUSED at that line with the checker's own wording for a wrong
     solution. Flipping one bit moves one variable by one, which the linear equation
     (every coefficient non-zero) does not survive, so the flipped line is a wrong
     solution whichever one the search found.
   - What must NOT be cut is not cut: a refutation, an optimisation, a run stopped before
     a solution (BAGUETTE_NODE_LIMIT) and --e2e each write the same .pbp under both
     settings, and the first two hold a derivation line.
   - A value that is not a setting is refused with exit 2. *)
let test_d0313_sat_solution_only () =
  match m9_binary () with
  | None ->
      incr failures;
      print_endline "FAIL D-0313: bin/main.exe was not found above the test's cwd"
  | Some binary ->
      let binary =
        if Filename.is_relative binary then Filename.concat (Sys.getcwd ()) binary
        else binary
      in
      let dir = Filename.temp_file "baguette_d0313" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let write name text =
        let oc = open_out (Filename.concat dir name) in
        output_string oc text;
        close_out oc
      in
      let decls =
        "var 1..4: a :: output_var;\n\
         var 1..4: b :: output_var;\n\
         var 1..4: c :: output_var;\n\
         var 1..4: d :: output_var;\n\
         constraint int_ne(a, b);\n\
         constraint int_ne(a, c);\n\
         constraint int_ne(a, d);\n\
         constraint int_ne(b, c);\n\
         constraint int_ne(b, d);\n\
         constraint int_ne(c, d);\n"
      in
      write "sat.fzn"
        (decls
       ^ "constraint int_lin_eq([1, 2, 3, 4], [a, b, c, d], 24);\nsolve satisfy;\n");
      write "unsat.fzn"
        (decls
       ^ "constraint int_lin_eq([1, 2, 3, 4], [a, b, c, d], 31);\nsolve satisfy;\n");
      write "opt.fzn"
        (decls
       ^ "var 10..40: o :: output_var;\n\
          constraint int_lin_eq([1, 2, 3, 4, -1], [a, b, c, d, o], 0);\n\
          solve minimize o;\n");
      let run ?(env = "") model flags pre =
        let rc =
          Sys.command
            (Printf.sprintf "cd %s && %s %s %s %s --proof %s > %s.out 2> %s.err"
               (Filename.quote dir) env (Filename.quote binary) model flags pre pre pre)
        in
        let file ext = read_file (Filename.concat dir (pre ^ ext)) in
        (rc, file ".out", file ".pbp")
      in
      let lines s = List.filter (fun l -> l <> "") (String.split_on_char '\n' s) in
      let full = "BAGUETTE_SAT_PROOF=full" in
      let derives pbp =
        List.exists
          (fun l ->
            let has k = m6_says l k in
            has " rup " || has " pol " || String.starts_with ~prefix:"rup " l)
          (lines pbp)
      in
      let verify what name expect =
        match veripb_path () with
        | Some v ->
            let vrc, log =
              m6_veripb v dir
                (Filename.concat dir (name ^ ".opb"))
                (Filename.concat dir (name ^ ".pbp"))
            in
            check (what ^ ": veripb says " ^ expect) (vrc = 0 && m6_says log expect);
            if vrc <> 0 then print_endline log
        | None ->
            incr failures;
            print_endline
              ("FAIL " ^ what ^ ": veripb not found, the proof was NOT checked")
      in
      (* the satisfiable model, short and full *)
      let rc_s, out_s, pbp_s = run "sat.fzn" "" "s" in
      let rc_f, out_f, pbp_f = run ~env:full "sat.fzn" "" "f" in
      check "D-0313: both runs of the satisfiable model exit 0" (rc_s = 0 && rc_f = 0);
      check "D-0313: the same stdout under both settings" (out_s = out_f);
      let ls = lines pbp_s and lf = lines pbp_f in
      check "D-0313: the default proof is the header, sol and the three end lines"
        (match ls with
        | [ v; f; sol; "output NONE ;"; "conclusion SAT ;"; "end pseudo-Boolean proof ;" ]
          ->
            String.starts_with ~prefix:"pseudo-Boolean proof version" v
            && String.starts_with ~prefix:"f " f
            && String.starts_with ~prefix:"sol " sol
        | _ -> false);
      check "D-0313: the full proof holds the search's derivation"
        (derives pbp_f && List.length lf > List.length ls);
      check "D-0313: the default proof holds no derivation line" (not (derives pbp_s));
      let rec last4 = function
        | [ _; _; _; _ ] as l -> l
        | _ :: r -> last4 r
        | [] -> []
      in
      check "D-0313: the short proof is the full one with the derivation cut out"
        (List.length ls = 6
        && List.filteri (fun i _ -> i < 2) lf = List.filteri (fun i _ -> i < 2) ls
        && last4 lf = last4 ls);
      check "D-0313: the file ends where the proof ends (nothing left of the longer one)"
        (String.ends_with ~suffix:"end pseudo-Boolean proof ;\n" pbp_s);
      verify "D-0313 solution-only" "s" "s VERIFIED SATISFIABLE";
      verify "D-0313 full" "f" "s VERIFIED SATISFIABLE";
      (* the wrong solution *)
      let flipped =
        String.concat "\n"
          (List.map
             (fun l ->
               if String.starts_with ~prefix:"sol " l then
                 match String.split_on_char ' ' l with
                 | "sol" :: first :: rest ->
                     let first =
                       if String.starts_with ~prefix:"~" first then
                         String.sub first 1 (String.length first - 1)
                       else "~" ^ first
                     in
                     String.concat " " ("sol" :: first :: rest)
                 | _ -> l
               else l)
             ls)
        ^ "\n"
      in
      check "D-0313 wrong solution: the flip changed the sol line, and only it"
        (flipped <> pbp_s && String.length flipped - String.length pbp_s |> abs = 1);
      write "w.pbp" flipped;
      write "w.opb" (read_file (Filename.concat dir "s.opb"));
      (match veripb_path () with
      | Some v ->
          let vrc, log =
            m6_veripb v dir (Filename.concat dir "w.opb") (Filename.concat dir "w.pbp")
          in
          check "D-0313 wrong solution: veripb REFUSES the proof" (vrc <> 0);
          check "D-0313 wrong solution: refused at the sol line (line 3)"
            (m6_says log "Checking error at" && m6_says log "w.pbp:3");
          check
            "D-0313 wrong solution: on the checker's wording for a solution that breaks \
             a row"
            (m6_says log "The given solution is conflicting with constraint");
          if vrc = 0 then print_endline log
      | None ->
          incr failures;
          print_endline "FAIL D-0313: veripb not found, the wrong solution was NOT judged");
      (* what is never cut *)
      let same what model ?(env = "") flags pre want_derivation expect =
        let rc_a, out_a, pbp_a = run ~env model flags (pre ^ "a") in
        let rc_b, out_b, pbp_b = run ~env:(env ^ " " ^ full) model flags (pre ^ "b") in
        check
          ("D-0313 " ^ what ^ ": the same exit, stdout and .pbp under both settings")
          (rc_a = rc_b && out_a = out_b && pbp_a = pbp_b);
        if want_derivation then
          check ("D-0313 " ^ what ^ ": its derivation is in the proof") (derives pbp_a);
        match expect with Some e -> verify ("D-0313 " ^ what) (pre ^ "a") e | None -> ()
      in
      same "UNSAT" "unsat.fzn" "" "u" true (Some "s VERIFIED UNSATISFIABLE");
      same "optimisation" "opt.fzn" "" "o" true (Some "s VERIFIED BOUNDS");
      same "a run stopped before a solution" "sat.fzn" ~env:"BAGUETTE_NODE_LIMIT=2" "" "n"
        false None;
      check
        "D-0313 a run stopped before a solution: it concludes NONE and keeps its lines"
        (let stopped = read_file (Filename.concat dir "na.pbp") in
         m6_says stopped "conclusion NONE ;" && List.length (lines stopped) > 6);
      same "--e2e" "sat.fzn" "--e2e" "e" false None;
      check "D-0313 --e2e: the prefix and the search's lines are kept"
        (List.length (lines (read_file (Filename.concat dir "ea.pbp"))) > 6);
      let rc_bad, _, _ = run ~env:"BAGUETTE_SAT_PROOF=short" "sat.fzn" "" "x" in
      check "D-0313: a value that is not a setting is refused with exit 2" (rc_bad = 2);
      (* D-0323: --full-proof is BAGUETTE_SAT_PROOF=full on the command line. On the
         satisfiable model it writes the full proof byte for byte, with the search's
         derivation, and the checker verifies it. The flag beats the variable's
         `solution`, a variable that is not a setting is still refused beside it, and
         with --no-proof it is a contradiction, refused with exit 2. *)
      let rc_o, out_o, pbp_o = run "sat.fzn" "--full-proof" "g" in
      check "D-0323: --full-proof exits 0 with the default's stdout"
        (rc_o = 0 && out_o = out_s);
      check "D-0323: --full-proof writes BAGUETTE_SAT_PROOF=full's proof, byte for byte"
        (pbp_o = pbp_f);
      check "D-0323: --full-proof keeps the search's derivation lines"
        (derives pbp_o && List.length (lines pbp_o) > List.length ls);
      verify "D-0323 --full-proof" "g" "s VERIFIED SATISFIABLE";
      let rc_w, _, pbp_w =
        run ~env:"BAGUETTE_SAT_PROOF=solution" "sat.fzn" "--full-proof" "h"
      in
      check "D-0323: --full-proof beats BAGUETTE_SAT_PROOF=solution"
        (rc_w = 0 && pbp_w = pbp_f);
      let rc_wb, _, _ =
        run ~env:"BAGUETTE_SAT_PROOF=short" "sat.fzn" "--full-proof" "k"
      in
      check "D-0323: BAGUETTE_SAT_PROOF=short is refused beside --full-proof too"
        (rc_wb = 2);
      let rc_np =
        Sys.command
          (Printf.sprintf "cd %s && %s sat.fzn --no-proof --full-proof > np.out 2> np.err"
             (Filename.quote dir) (Filename.quote binary))
      in
      check "D-0323: --full-proof with --no-proof is refused with exit 2" (rc_np = 2);
      check "D-0323: ... and the refusal names both flags"
        (let e = read_file (Filename.concat dir "np.err") in
         m6_says e "--full-proof" && m6_says e "--no-proof");
      m9_rm_rf dir

(* D-0313, the writer's side without a file descriptor: [Writer.solution_only] hands its
   [truncate] the offset of the byte after the `f` line, and when [truncate] answers that
   it could not cut (a pipe, a device), the proof is the one a writer that was never asked
   writes, byte for byte, the search's line still in front of `sol`. *)
let test_d0313_cut_refused () =
  let write ask =
    let path = Filename.temp_file "baguette_d0313" ".pbp" in
    let oc = open_out path in
    let w = Writer.create ~audit:false oc in
    Writer.header w ~n_model_constraints:0;
    let asked = ref (-1) in
    if ask then
      Writer.solution_only w ~truncate:(fun n ->
          asked := n;
          false);
    ignore (Writer.rup_clause_lazy w ~origin:(fun () -> "D-0313") []);
    Writer.conclusion ~audit:false w (Writer.Sat []);
    close_out oc;
    let bytes = read_file path in
    Sys.remove path;
    (bytes, !asked)
  in
  let plain, _ = write false in
  let refused, at = write true in
  let header_len =
    match String.index_opt plain '\n' with
    | None -> -1
    | Some i -> (
        match String.index_from_opt plain (i + 1) '\n' with None -> -1 | Some j -> j + 1)
  in
  check "D-0313 writer: the cut is asked at the byte after the f line"
    (at = header_len && at > 0 && String.sub plain 0 at |> String.ends_with ~suffix:" ;\n");
  check "D-0313 writer: a cut that is refused leaves the full proof, byte for byte"
    (refused = plain);
  check "D-0313 writer: the full proof holds its rup line before sol"
    (match List.filter (fun l -> l <> "") (String.split_on_char '\n' plain) with
    | [
     _; _; rup; sol; "output NONE ;"; "conclusion SAT ;"; "end pseudo-Boolean proof ;";
    ] ->
        m6_says rup "rup" && String.starts_with ~prefix:"sol" sol
    | _ -> false)

let () =
  print_endline "";
  List.iter run_model models;
  test_proof_comments_noop ();
  test_m5_branch_and_bound ();
  test_m5_derivation_is_load_bearing ();
  test_element_derivation_is_load_bearing ();
  test_gcc_cover_ties_are_load_bearing ();
  test_m6_time_limit ();
  test_m6_t21_stop_in_propagation ();
  test_m7t27_streamed_proof_verifies ();
  test_m9_no_proof_in_process ();
  test_m9_no_proof_cli ();
  test_d0272_e2e_takes_pairs ();
  test_d0290_opb_comments_cli ();
  test_d0272_auto_boundary ();
  test_d0396_inverse_amo_exact ();
  test_d0276_arith_split ();
  test_m7t32_std_flags ();
  test_m9t5_default_keeps_proof ();
  test_d0200_heap_budget_cli ();
  test_m6_t24_interrupt_cli ();
  test_d0216_amo_reuse ();
  test_d0242_alo_reuse ();
  test_m22t5_write_failure_cli ();
  test_d0263_deadline ();
  test_d0263_estimate_is_a_lower_bound ();
  test_d0263_will_not_fit ();
  test_d0278_row_estimate ();
  test_d0278_poll ();
  test_d0278_heap_budget ();
  test_d0285_empty_database ();
  test_d0299_stop_inside_derivation ();
  test_d0313_sat_solution_only ();
  test_d0313_cut_refused ();
  test_d0295_cli_table ();
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "\nend-to-end tests passed"
