(* M1-T15: the proof-mutation gate. Corrupt one emitted step, and assert that veripb
   REJECTS it.

   Why this exists, verbatim from the Glasgow Constraint Solver's own harness
   (`run_test_and_expect_verify_failure.bash`), which `scripts/mutate_proof.sh` is
   modelled on:

     A propagator whose derivation has slack in it writes proofs that verify even when
     one step is deliberately corrupted -- so "veripb accepts" on its own says little
     about whether the honest derivation is load-bearing. A test binary run under this
     harness emits a knowingly wrong proof, and the run passes only if veripb says no.
     If veripb accepts, the honest derivation was slack, and that is a finding about the
     propagator, not about the harness.

   Five findings in this project so far were invisible on the instance chosen to test
   the thing they broke (D-0018's closing paragraph counts them), and the recurring
   shape is a derivation that verifies for the wrong reason. Every `ok` line below says
   that one specific step of one specific derivation is load-bearing -- a different
   claim from anything test_proof.ml, test_justify.ml or test_endtoend.ml make, all of
   which only ever ask veripb to say yes.

   Three traps decide which instance each lane runs on. They are GCS's, learned the
   expensive way, and they are why this file builds its own instances rather than
   pointing at whatever proof happens to be lying around:

   1. Mutate on an instance whose margin is ONE. Corrupt a proof of a conflict that had
      three units of slack and the contradiction survives anyway; the lane is then green
      for the wrong reason. [triple_unsat] below closes at `0 >= 1` and is the instance
      the `pol` lanes gate on. [lin_unsat] closes at `0 >= 2` and is registered as
      known-slack for exactly this reason -- see [known_slack] and the comment there.

   1b. AND ON AN INSTANCE THAT NEEDS ITS DERIVATION AT ALL (M1-T38, from D-0030). A
      margin of one in the derivation does not help if a single MODEL ROW is already
      infeasible: the model is then refuted by that row and everything above it is
      decoration, which is what [root_unsat] turned out to be. Trap 1 is a property of
      the `pol`; this is a property of the .opb, and the two are independent.
      [rows_that_refute_alone] puts the question to the checker -- a derivation-free
      proof per model row, each of which must be REJECTED -- and it is run on
      [triple_unsat] before its lanes, and on [root_unsat], which it must still catch.
   2. A mutation that only removes energy from a `pol` is usually not a test: a `pol`
      only has to get *close enough* that unit propagation finishes the job, so slack
      rows still close the proof. Hence `pol-coeff` perturbs a coefficient rather than
      deleting a summand, and hence `pol-cite` (a different live id, so a different
      constraint entirely) and `drop-line` (no step at all) run alongside it.
   3. Mutating a *reason* is only a corruption when the dropped literal traces back to a
      SEARCH DECISION (GCS `dev_docs/constraints.md:1085`). Anything a propagator derived
      is in the proof as a clause in its own right, so the checker has it whether or not
      the reason repeats it: a rule that fired during root propagation has a reason that
      merely restates the database, and dropping from it changes nothing veripb can see.
      Such a lane goes green on an empty corruption. So `rup-drop-lit` and `rhs-const`
      run on [chain] and [branch_trace] below, where the fact arrives UNDER a decision,
      and
      `mutate_proof.sh` itself refuses a unit clause and prefers a clause emitted inside
      a decision level.

   And the control lane, which is as important as the mutations: the same instances,
   uncorrupted, must verify. A mutation lane whose instance does not verify honestly is
   green for no reason at all. GCS registers a `*_mutation_control` next to each
   mutation lane; [control_lane] is that, and it runs first for every instance -- if it
   fails, the instance's mutation lanes are not run and not counted, because their
   result would mean nothing.

   ------------------------------------------------------------------------------
   M1-T26. Three things changed, and the reason for all three is the same one.

   (a) THE KNOBS MOVED INTO THE EMITTER. Corrupting proof *text* means re-deriving
   from the output what [Writer] already knew, and one of those re-derivations was
   structurally impossible to get right. Under format 3.0 every derived constraint
   carries a label and is cited by it, so `drop-line` -- delete a step -- un-defines
   that step's label and the later citation fails to PARSE. veripb rejects, the lane
   goes green, and not one thing about the derivation was tested. Measured on both
   instances that carried the lane, in both formats:

     root_unsat/drop-line  3.0: "The label `@c3` is not assigned to a constraint ID"
     lin_unsat/drop-line   3.0: "The label `@c13` is not assigned to a constraint ID"
     root_unsat/drop-line  2.0: "Accessing the database out of bound with index 3"

   [Writer.Mutation] is the replacement: typed corruptions applied next to the
   derivation, selected by the [~origin] every rule emission already carries. In
   particular [Truncate_derivation] is what `drop-line` was trying to be -- the step
   is emitted with its derivation thrown away but its label still BOUND, so every
   later citation parses and the checker has to judge the step rather than the
   grammar.

   (b) A REJECTION IS CLASSIFIED. "veripb said no" is not one answer. A rejection that
   never reached the derivation says only that the file is malformed, which any
   corruption of a text file achieves. mutate_proof.sh now exits 5 for that case and
   the lanes below assert which class they expect, so `drop-line` stays registered and
   runs -- as an assertion that it tests the GRAMMAR. It is not counted as if it
   tested a derivation, and it is not quietly deleted either: dropping coverage while
   the lane count stays flat is the same failure mode in a new costume.

   (c) THE CONTROL IS NOT SKIPPABLE. It used to be a lane the caller ran first and a
   convention that it must. Now it is enforced twice over: mutate_proof.sh verifies
   the uncorrupted proof inside every lane before it will report anything, and here
   [mutation_lane] and [emitter_lane] take a [controlled] token that only [gated] can
   make and only after the control has passed. A mutation lane that has not had its
   control run is not something this file can express. [gated] also fails every
   declared lane by name when the control fails, and asserts afterwards that the lanes
   run are exactly the lanes declared -- so coverage cannot quietly shrink either.
   [waiting_lanes] is gone with it: a control that fails is red, not "waiting".
   ------------------------------------------------------------------------------

   M1-T13 and the two branch instances. [chain] is the real thing: it branches, fails a
   branch and backtracks, which D-0018 says is the only shape that can catch a
   regression in this area ("a root-level UNSAT model cannot catch a regression here").
   Its clause lanes run against the trace line D-0018 point 1 specifies, and the literal
   `rup-drop-lit` removes from it is the negated decision -- the one case trap 3 says is
   a real corruption.

   [branch_trace] is the hand-built stand-in for that: a decision level, a fact derived
   under it, and the reason that carries the decision, written straight through [Writer]
   and [Encoding]. It was built when no proof the solver emitted both verified and
   contained a branch-level clause, and it stays because it pins the two clause lanes to
   an instance whose margin is one by construction, independently of whatever the search
   currently emits. [chain]'s own lanes are guarded on its control lane -- which since
   M1-T26 means they FAIL if that control fails, rather than reporting as waiting. A
   lane that is allowed to stand down on its own is a lane that can disappear without
   anyone noticing. *)

module Lit = Baguette_proof.Lit
module Opb = Baguette_proof.Opb
module Writer = Baguette_proof.Writer
module Checker = Baguette_proof.Checker
module Encoding = Baguette_proof.Encoding
module Var = Baguette_core.Var
module Domain = Baguette_core.Domain
module Store = Baguette_core.Store
module Propagator = Baguette_core.Propagator
module Linear = Baguette_core.Linear
module Engine = Baguette_core.Engine
module Search = Baguette_core.Search
module Justify = Baguette_core.Justify

(* M1-T53: the inner heap guard. test_prop.exe is the binary that reached 14.9 GB RSS on
   2026-09-16 and had to be killed by hand, so a guard that covered only test_output and
   test_compile would have missed the one incident it exists to prevent. `ulimit -v` stays
   the outer backstop -- see mem_guard.ml's header for what this cannot see. *)
let () = Mem_guard.install ()

(* D-0201: this suite was written against the ORDER encoding -- its scenes name x_ge_v
   rungs, ladder rows and order-encoding counts -- which stopped being the default when
   D-0199 made it `--bits-above 0`. Pinned before any test runs, so every scene keeps the
   encoding it was measured on; a bits test sets its own W and restores this one. *)
let () = Baguette_proof.Encoding.bits_above := None
let failures = ref 0
let checks = ref 0

let check name cond =
  incr checks;
  if cond then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n" name)

let fail fmt =
  incr failures;
  Printf.ksprintf (fun s -> Printf.printf "FAIL %s\n" s) fmt

let read_file path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let indent s =
  String.split_on_char '\n' s
  |> List.filter (fun l -> String.trim l <> "")
  |> List.map (fun l -> "       " ^ l)
  |> String.concat "\n"

let show s = if String.trim s <> "" then print_endline (indent s)

(* mutate_proof.sh says "corrupted proof kept at DIR" when it keeps its working copy.
   Remove that directory again -- used only where the acceptance was expected and the
   files are therefore not evidence of anything. The basename guard is so that a
   garbled line can never turn this into a delete of something else. *)
let discard_kept_files out =
  let marker = "corrupted proof kept at " in
  let n = String.length marker in
  let after_marker line =
    let rec find i =
      if i + n > String.length line then None
      else if String.sub line i n = marker then
        Some (String.trim (String.sub line (i + n) (String.length line - i - n)))
      else find (i + 1)
    in
    find 0
  in
  let remove_dir dir =
    let base = Filename.basename dir in
    let prefix = "baguette-mutate-" in
    if
      String.length base > String.length prefix
      && String.sub base 0 (String.length prefix) = prefix
      && Sys.file_exists dir
    then (
      Array.iter
        (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ())
        (Sys.readdir dir);
      try Sys.rmdir dir with _ -> ())
  in
  String.split_on_char '\n' out
  |> List.iter (fun line ->
         match after_marker (String.trim line) with
         | Some dir -> remove_dir dir
         | None -> ())

(* ------------------------------------------------------------------ *)
(* Finding scripts/mutate_proof.sh                                     *)
(*                                                                     *)
(* dune runs a test with its cwd inside the build directory and does   *)
(* not copy scripts/ there, so the script has to be found in the       *)
(* source tree. Walking up from the cwd finds it for the in-tree       *)
(* `_build/` that `make test` uses; a --build-dir elsewhere (which is  *)
(* how concurrent sessions build, see CLAUDE.md) has no path back to   *)
(* the source, so BAGUETTE_ROOT is the override for that case.         *)
(*                                                                     *)
(* Not finding it is a loud failure and never a quiet pass: a mutation *)
(* lane that does not run is the exact failure mode this file exists   *)
(* to prevent.                                                         *)
(* ------------------------------------------------------------------ *)

let rec ancestors dir =
  let parent = Filename.dirname dir in
  if parent = dir then [ dir ] else dir :: ancestors parent

let script =
  let candidates =
    (match Sys.getenv_opt "BAGUETTE_ROOT" with Some r -> [ r ] | None -> [])
    @ ancestors (Sys.getcwd ())
    @ ancestors (Filename.dirname Sys.executable_name)
  in
  List.find_opt Sys.file_exists
    (List.map (fun d -> Filename.concat d "scripts/mutate_proof.sh") candidates)

(* ------------------------------------------------------------------ *)
(* Running one lane                                                    *)
(* ------------------------------------------------------------------ *)

(* The exit codes mutate_proof.sh documents. "The lane did nothing" is deliberately
   not the same value as "the lane passed". *)
type lane_result =
  | Held (* veripb rejected the corruption ON THE DERIVATION, or accepted the control *)
  | Slack (* veripb ACCEPTED a corrupted proof, or rejected the control *)
  | Not_applicable (* no site for this mutation in this proof *)
  | Unevaluated
    (* veripb rejected without ever judging the derivation: the proof did not parse, or
       a rule cited an id that is no longer defined. NOT a pass -- the lane tested the
       grammar. This is what `drop-line` does under 3.0; see (a) in the header. *)
  | No_checker (* veripb (or the script) missing: nothing was checked *)
  | Broken of int (* usage or internal error in the harness *)

let lane_result_name = function
  | Held -> "rejected-on-the-derivation"
  | Slack -> "ACCEPTED"
  | Not_applicable -> "no-site"
  | Unevaluated -> "rejected-without-judging-the-derivation"
  | No_checker -> "no-checker"
  | Broken n -> Printf.sprintf "harness-error(%d)" n

let run_lane ?nth ~proof mutation =
  match script with
  | None ->
      ( No_checker,
        "scripts/mutate_proof.sh was not found from the cwd, the executable path or \
         $BAGUETTE_ROOT" )
  | Some sh ->
      let log = Filename.temp_file "baguette_mutation" ".log" in
      let rc =
        Sys.command
          (Printf.sprintf "bash %s %s %s %s > %s 2>&1" (Filename.quote sh)
             (match nth with None -> "" | Some n -> Printf.sprintf "--nth %d" n)
             (Filename.quote mutation) (Filename.quote proof) (Filename.quote log))
      in
      let out = read_file log in
      (try Sys.remove log with _ -> ());
      ( (match rc with
        | 0 -> Held
        | 1 -> Slack
        | 3 -> Not_applicable
        | 4 -> No_checker
        | 5 -> Unevaluated
        | n -> Broken n),
        out )

(* ------------------------------------------------------------------ *)
(* The control gate                                                    *)
(*                                                                     *)
(* A mutation lane whose instance does not verify honestly is green    *)
(* for no reason at all. Making that a rule the caller follows is not  *)
(* making it a rule, so it is a TYPE here: [mutation_lane] and         *)
(* [emitter_lane] take a [controlled], and [gated] is the only thing   *)
(* that builds one -- after the control has passed. A lane without a   *)
(* control is not an expression this file has.                         *)
(* ------------------------------------------------------------------ *)

type controlled = {
  c_tag : string;
  c_declared : string list; (* the lanes this instance promises to run *)
  mutable c_run : string list; (* the lanes it actually ran *)
}

(* The control lane itself. Returns whether it held. *)
let control_holds ~tag ~proof =
  let r, out = run_lane ~proof "control" in
  match r with
  | Held ->
      check (Printf.sprintf "%s/control: veripb accepts the honest proof" tag) true;
      true
  | No_checker ->
      fail "%s/control: NOTHING was checked -- do not read this as a pass" tag;
      show out;
      false
  | _ ->
      fail
        "%s/control: the uncorrupted proof does not verify, so every mutation lane on \
         this instance would be green for no reason at all"
        tag;
      show out;
      false

(* Run an instance's lanes behind its control.

   [declares] is the list of lane names the instance promises. Two things depend on it,
   and both are about coverage not being allowed to shrink quietly:

   - if the control FAILS, every declared lane is failed BY NAME. The run is red and
     says which lanes did not run. It does not merely become shorter.
   - if the control passes, the lanes actually run are checked against [declares]
     afterwards. A lane deleted from the body while its name stays in the list -- or
     the reverse -- is a failure, not a silently different suite. *)
let gated ~tag ~declares ~control body =
  if control () then (
    let c = { c_tag = tag; c_declared = declares; c_run = [] } in
    body c;
    let sort = List.sort compare in
    check
      (Printf.sprintf "%s: every lane this instance declares was run (%d)" tag
         (List.length c.c_declared))
      (sort c.c_run = sort c.c_declared))
  else
    List.iter
      (fun m ->
        fail
          "%s/%s: NOT RUN. The control lane on this instance failed, so this lane was \
           not attempted -- and a lane that did not run is not a lane that passed."
          tag m)
      declares

let ran c name = c.c_run <- name :: c.c_run

(* ------------------------------------------------------------------ *)
(* A lane through the text harness, scripts/mutate_proof.sh            *)
(* ------------------------------------------------------------------ *)

(* [expect] says which outcome this lane is asserting:

   [`Rejects]          veripb must reject the corruption ON THE DERIVATION. The only
                       expectation that means "this step is load-bearing".
   [`Known_slack why]  veripb is known to ACCEPT the corruption. Recorded the way
                       test/models/PENDING records a known failure: reported on every
                       run so it cannot be forgotten, and if it starts holding the suite
                       goes red telling you to delete the marker. Not a weakened test --
                       the lane runs and its result is asserted, against the outcome
                       that was measured.
   [`Unevaluated why]  veripb rejects, but without ever judging the derivation. The lane
                       tests the GRAMMAR. Registered so that it keeps running and keeps
                       saying so, and so that the day it starts judging a derivation the
                       suite says that too. It is NOT counted as derivation coverage;
                       the emitter knob named in [why] is what covers that. *)
let mutation_lane c ?nth ~proof ~expect mutation =
  let tag = c.c_tag in
  let name = Printf.sprintf "%s/%s" tag mutation in
  ran c mutation;
  let r, out = run_lane ?nth ~proof mutation in
  let wrong_class got =
    incr checks;
    fail
      "%s: this lane is registered as %s but veripb answered %s. The lane has found \
       something: say what, do not re-register it to match (CLAUDE.md)."
      name
      (match expect with
      | `Rejects -> "rejecting on the derivation"
      | `Known_slack _ -> "accepting (known slack)"
      | `Unevaluated _ -> "rejecting without judging the derivation")
      (lane_result_name got);
    show out
  in
  match (r, expect) with
  | Held, `Rejects ->
      check (Printf.sprintf "%s: veripb rejects the corrupted proof" name) true
  | Held, `Known_slack _ ->
      incr checks;
      fail
        "XPASS %s: veripb now REJECTS this corruption. The derivation is tighter than it \
         was, or the instance stopped exercising it -- find out which, then delete this \
         lane's entry from [known_slack] below."
        name
  | Unevaluated, `Unevaluated why ->
      check
        (Printf.sprintf
           "%s: veripb rejects, and rejects on the GRAMMAR rather than the derivation -- \
            %s"
           name why)
        true
  | Slack, `Rejects ->
      incr checks;
      fail
        "%s: veripb ACCEPTED a deliberately corrupted proof. The honest derivation has \
         slack in it -- the corrupted step is not load-bearing, so 'veripb accepts' says \
         nothing about it. This is a finding about the propagator, not about the \
         harness: record it in docs/DECISIONS.md. Do not weaken the lane to make it \
         pass."
        name;
      show out
  | Slack, `Known_slack why ->
      Printf.printf "xslack %s: veripb accepts this corruption -- %s\n" name why;
      (* mutate_proof.sh keeps the corrupted proof whenever veripb accepts, which is
         right when that is news. On a lane already registered as slack it is not news,
         and keeping one directory per run would litter /tmp forever, so tidy it up. *)
      discard_kept_files out
  | Not_applicable, _ ->
      incr checks;
      fail
        "%s: the mutation found no site to corrupt, so nothing was tested. A registered \
         lane whose instance has no such step is not a pass; fix the instance."
        name;
      show out
  | No_checker, _ ->
      incr checks;
      fail "%s: NOTHING was checked -- do not read this as a pass" name;
      show out
  | Broken n, _ ->
      incr checks;
      fail "%s: mutate_proof.sh itself failed (exit %d)" name n;
      show out
  | (Held | Slack | Unevaluated), _ -> wrong_class r

(* ------------------------------------------------------------------ *)
(* Instances                                                           *)
(* ------------------------------------------------------------------ *)

let tmpdir () =
  let d = Filename.temp_file "baguette_mutation" "" in
  Sys.remove d;
  Sys.mkdir d 0o700;
  d

(* A model as this file needs it: named integer variables, and rows `sum a_i x_i <= r`
   over their indices. An equality is its two rows, written out (D-0011). *)
type model = { vars : (string * int * int) array; rows : ((int * int) list * int) list }

let evaluate m assign =
  List.for_all
    (fun (terms, rhs) ->
      List.fold_left (fun acc (a, i) -> acc + (a * assign.(i))) 0 terms <= rhs)
    m.rows

(* I-S1 in miniature: re-check a solution against the model rather than trusting the
   propagators that produced it. *)
let independent_check m (assignment : Search.assignment) =
  let assign = Array.make (Array.length m.vars) 0 in
  List.iter (fun (v, value) -> assign.(Var.to_int v) <- value) assignment;
  evaluate m assign

(* What a builder hands back. [fired] is [false] for an honest build and says, for a
   mutated one, whether the knob found a site it could corrupt. A lane must check it:
   a knob that did not fire leaves an honest proof, veripb accepts it, and reading that
   acceptance as "the step was not load-bearing" would be a finding about a corruption
   that never happened. It is the emitter's [Not_applicable]. *)
type built = { pbp : string; opb : string; fired : bool }

(* The .opb side of an instance: declare its variables, post its rows, hand back the
   encoding and the row ids. Factored out of [solve_to_proof] because
   [rows_that_refute_alone] must certify the SAME .opb the lanes are run against -- a
   second copy of this that drifted would certify a model nothing tests. *)
let encoding_of ?(bits = false) m =
  let enc = Encoding.create () in
  Array.iter
    (fun (n, lo, hi) ->
      (* M8-bits-encoding-T2: [~bits] puts every variable of width >= 2 on the bits
         encoding, which is what `--bits-above 0` does through [Compile] for a model of
         linear rows; width 0 and 1 stay order by rule. *)
      if bits && hi - lo >= 2 then Encoding.declare_int_bits enc n ~lo ~hi
      else Encoding.declare_int enc n ~lo ~hi)
    m.vars;
  let named terms =
    List.map
      (fun (a, i) ->
        let n, _, _ = m.vars.(i) in
        (a, n))
      terms
  in
  let row_ids =
    List.map (fun (terms, rhs) -> Encoding.add_int_lin_le enc (named terms) rhs) m.rows
  in
  (enc, row_ids)

(* Solve [m] through the real pipeline -- the same one test_endtoend.ml drives -- and
   leave the .opb/.pbp pair behind for the harness to corrupt. These are the solver's
   own proofs, not transcriptions of them, so a lane cannot go stale against a
   derivation that changed underneath it.

   [?mutation] arms one of the emitter's typed knobs for this build. A build without it
   goes through [Writer.create], which cannot corrupt anything. *)
let solve_to_proof ?mutation ?(bits = false) ~dir ~name m =
  let opb = Filename.concat dir (name ^ ".opb") in
  let pbp = Filename.concat dir (name ^ ".pbp") in
  let store =
    Store.create
      ~names:(Array.map (fun (n, _, _) -> n) m.vars)
      ~domains:(Array.map (fun (_, lo, hi) -> Domain.make lo hi) m.vars)
  in
  let enc, row_ids = encoding_of ~bits m in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] enc oc;
  close_out oc;
  let oc = open_out pbp in
  let writer =
    match mutation with
    | None -> Writer.create ~comments:false ~audit:true oc
    | Some mutation -> Writer.create_mutated ~comments:false ~audit:true ~mutation oc
  in
  Encoding.start_proof enc writer;
  (* M1-T31: no ambient row to install, so no thunk to fail. *)
  let ctx = Justify.create ~writer ~encoding:enc in
  let instances =
    List.map2
      (fun (terms, rhs) row_id ->
        Linear.make ~row_id store (List.map (fun (a, i) -> (a, Var.of_int i)) terms) rhs)
      m.rows row_ids
  in
  let engine =
    Engine.create
      (List.mapi
         (fun id lin ->
           Propagator.pack ~id (module Linear : Propagator.S with type t = Linear.t) lin)
         instances)
  in
  let outcome = Search.solve ~engine ~store ~ctx ~check:(independent_check m) () in
  close_out oc;
  ({ pbp; opb; fired = Writer.mutation_fired writer }, outcome)

(* -- root_unsat -----------------------------------------------------------------
   test/models/trivial_unsat.fzn's model: x in 1..3 with x <= 0. Propagation refutes
   it at level 0 and the whole proof is one `pol` over the model row plus two order-
   encoding axioms, closing at `0 >= 1`.

   Its margin is one, and that used to be the whole reason it carried the `pol` lanes.
   M1-T26 found that the margin is not sufficient: its .opb row

       @c2  +1 ~x_ge_2 +1 ~x_ge_3 >= 3

   asks two coefficient-1 literals to sum to 3 and is INFEASIBLE ON ITS OWN, so the
   model is refuted by a single row and the `pol` above it restates a contradiction the
   checker already had. See D-0030.

   THE LANES HAVE MOVED to [triple_unsat] below (M1-T38). This instance stays, and is
   still built and still put to the checker, as the CONTROL for
   [rows_that_refute_alone]: the procedure that certifies a candidate instance is only
   evidence if it can be seen finding the defect, and this is the row known to have it.
   If it ever stops being found, the certification of every other instance in this file
   means nothing, and the check below says so rather than going quietly green. *)
let root_unsat = { vars = [| ("x", 1, 3) |]; rows = [ ([ (1, 0) ], 0) ] }

(* -- triple_unsat ---------------------------------------------------------------
   M1-T38's replacement for [root_unsat] on the `pol` lanes.

       x, y, z in 0..3,   x + y + z <= 3,   x >= 2,   y >= 2

   Four properties, and the instance was chosen for all four at once. The first is the
   one D-0030 says root_unsat cannot have; the fourth is what made a first, smaller
   candidate (the same thing without z) unusable, and is recorded so it is not
   rediscovered.

   1. NO SINGLE ROW REFUTES IT, and neither does any pair. The .opb is

        @c1..@c6  the three ladders
        @c7  +1 ~x_ge_1 .. +1 ~z_ge_3 >= 6      (nine literals)
        @c8  +1 x_ge_1 +1 x_ge_2 +1 x_ge_3 >= 2
        @c9  +1 y_ge_1 +1 y_ge_2 +1 y_ge_3 >= 2

      Every one of those is satisfiable on its own -- nine literals asked for six,
      three asked for two, three asked for two -- and so is every pair: @c7 with @c8
      leaves `sum ~y + sum ~z >= 3`, and @c8 and @c9 share no variable. Only all three
      together close, so refuting this model genuinely REQUIRES the derivation.
      Asserted two ways by [no_single_row_refutes] below, the second of which is the
      checker's answer rather than our arithmetic.

   2. THE MARGIN IS ONE (trap 1). The derivation's left-hand side is nine
      complementary pairs collapsing to 3 + 3 + 3 = 9, against 6 + 2 + 2 = 10 on the
      right: `0 >= 1`, exactly. A unit of energy taken out of, or put into, the `pol`
      and it stops being a contradiction.

   3. TRUNCATING THE DERIVATION LOSES IT. The step the `conclusion` cites is a
      three-way combine whose first operand is @c7, which is satisfiable, so the
      corruption is judged rather than absorbed. That is the lane root_unsat could not
      carry. Emitted:

        @c10 pol @c8 ;
        @c11 pol @c9 ;
        @c12 pol @c7 @c10 + @c11 + z_ge_1 z_ge_2 + z_ge_3 + + ;
        conclusion UNSAT : @c12 ;

   4. z IS IN NO OTHER ROW, AND THAT IS THE POINT. Nothing pins z, so its whole
      contribution to @c7 has to be weakened away by literal axioms
      (Order_reason.weaken_declared, D-0013) -- the `z_ge_1 z_ge_2 + z_ge_3 +` tail
      above. Without a spectator variable the derivation is all constraint ids and no
      coefficients, and `pol-coeff` / `perturb-coefficient` have NO SITE: they report
      not-applicable and the lane fails saying nothing was tested. Measured on the
      two-variable version of this instance before z was added. A `pol` lane needs a
      `pol` with arithmetic in it, which is a requirement on the instance that neither
      trap 1 nor D-0030 implies.

   Deliberately NOT a bigger gap: at a gap of more than one the sum closes at
   `0 >= k` with k > 1 and trap 1 bites, which is what lin_unsat is and why its
   `pol-coeff` lane is registered known-slack. *)
let triple_unsat =
  {
    vars = [| ("x", 0, 3); ("y", 0, 3); ("z", 0, 3) |];
    rows = [ ([ (1, 0); (1, 1); (1, 2) ], 3); ([ (-1, 0) ], -2); ([ (-1, 1) ], -2) ];
  }

(* ------------------------------------------------------------------ *)
(* Certifying an instance: does refuting it need the derivation?       *)
(*                                                                     *)
(* D-0030's finding, as a procedure a lane's instance must pass before *)
(* the lane means anything. The technique is M2-T1/M2-T2's, in         *)
(* test/unit/test_prop.ml [test_no_single_row_refutes]; it is reused   *)
(* here against this file's own [model] values rather than against     *)
(* .fzn files, because these instances have no .fzn.                   *)
(* ------------------------------------------------------------------ *)

(* The largest value a row's left-hand side can take. A variable occurring at both
   polarities can only contribute once, which is the trap a plain sum of positive
   coefficients falls into -- and it is exactly the shape the order encoding produces.
   Same function as test_prop.ml's; that file is another session's and neither may
   depend on the other's internals, so it is written out rather than shared. *)
let max_attainable_lhs (c : Opb.constr) =
  let tbl = Hashtbl.create 16 in
  List.iter
    (fun (a, (l : Lit.t)) ->
      let key = Lit.var_name l.Lit.v in
      let p, n = try Hashtbl.find tbl key with Not_found -> (0, 0) in
      if l.Lit.positive then Hashtbl.replace tbl key (p + a, n)
      else Hashtbl.replace tbl key (p, n + a))
    (Opb.terms c);
  Hashtbl.fold (fun _ (p, n) acc -> acc + max (max p n) 0) tbl 0

(* Which of [m]'s .opb rows refute the model ALL BY THEMSELVES, put to the checker
   rather than to our own arithmetic: for each row id in turn, a proof that derives
   NOTHING and concludes `UNSAT : @ci`. veripb accepting one means row i is already a
   contradiction, so every derivation above it is decoration and no mutation lane on
   this instance can show a step to be load-bearing.

   [Error msg] rather than an empty list when nothing could be run: a certification
   that did not happen is never a pass. *)
type certification = Refuted_alone of int list | Cannot_certify of string

let rows_that_refute_alone ~dir ~name m =
  match Checker.find () with
  | None -> Cannot_certify Checker.not_found_message
  | Some veripb ->
      let enc, _ = encoding_of m in
      let rows = Encoding.constraints enc in
      let n = Opb.n_checker_constraints rows in
      let opb = Filename.concat dir (name ^ "_cert.opb") in
      let accepted = ref [] in
      for i = 1 to n do
        (* M2-T14. Both files go through [Writer]/[Encoding] so that they cannot
           disagree about the grammar. They did: the .opb came from [write_opb], which
           followed a format switch, while the proof was literal text hardcoded to 3.0
           with `;` terminators and an `@c<i>` citation. Set the switch the other way and
           that wrote an UNLABELLED .opb and then cited a label in it, so every row was
           refused on the grammar, [accepted] came back empty for every instance, and
           [no_single_row_refutes] reported "no row refutes alone" about a procedure that
           could not have found one.

           That is D-0030's own guard against a hollow instance, passing for exactly the
           reason D-0030 exists. It was caught by [certification_finds_root_unsat], the
           control that asserts the procedure can still find the row it is known to have
           -- which is why that control is not optional. The switch is gone (D-0046) and
           the two files cannot differ any more, but the .pbp below is still literal text
           and would drift from the .opb the same way if the grammar ever moved. *)
        let pbp = Filename.concat dir (name ^ "_cert.pbp") in
        let oc = open_out pbp in
        let w = Writer.create ~comments:false ~audit:false oc in
        let opb_oc = open_out opb in
        Encoding.write_opb ~comments:[ "test_mutation: certifying " ^ name ] enc opb_oc;
        close_out opb_oc;
        Encoding.start_proof enc w;
        (* Derives NOTHING: the conclusion names a model row directly. *)
        Writer.conclusion w (Writer.Unsat (Some i));
        close_out oc;
        let log = Filename.concat dir (name ^ "_cert.log") in
        let rc =
          Sys.command
            (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
               (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
        in
        if rc = 0 then accepted := i :: !accepted;
        (try Sys.remove pbp with _ -> ());
        try Sys.remove log with _ -> ()
      done;
      (try Sys.remove opb with _ -> ());
      Refuted_alone (List.rev !accepted)

(* The arithmetic half of the same question, on our own reading of the rows. Kept
   beside the checker's answer rather than instead of it: this one names the row in
   terms a reader can check by eye, and the checker's is the one that cannot be wrong
   about what veripb will do. *)
let rows_infeasible_by_arithmetic m =
  let enc, _ = encoding_of m in
  List.filter
    (fun c -> Opb.relation c = Opb.Ge && max_attainable_lhs c < Opb.rhs c)
    (Encoding.constraints enc)

(* Assert that no single row of [m] refutes it, i.e. that an instance is fit to carry a
   mutation lane at all. Both halves must agree that there is nothing to find. *)
let no_single_row_refutes ~dir ~name m =
  let bad = rows_infeasible_by_arithmetic m in
  check
    (Printf.sprintf "%s: no .opb row is infeasible on its own, by arithmetic (D-0030)"
       name)
    (bad = []);
  List.iter
    (fun c -> Printf.printf "       infeasible alone: %s\n" (Opb.constr_to_string c))
    bad;
  match rows_that_refute_alone ~dir ~name m with
  | Cannot_certify why ->
      fail
        "%s: the D-0030 certification did NOT run (%s), so nothing below it is evidence"
        name why
  | Refuted_alone [] ->
      check
        (Printf.sprintf
           "%s: veripb rejects a derivation-free proof against every model row, so \
            refuting this instance needs the derivation (D-0030)"
           name)
        true
  | Refuted_alone ids ->
      fail
        "%s: veripb ACCEPTS a proof that derives nothing and concludes `UNSAT : %s`. \
         This instance is as hollow as root_unsat and cannot carry a mutation lane -- \
         fix the instance, do not re-register the lane."
        name
        (String.concat ", " (List.map (fun i -> Printf.sprintf "@c%d" i) ids))

(* The control for that procedure, and it is not optional. D-0030 was found because an
   instance nobody had certified turned out to be hollow; a certification nobody has
   watched find a defect is the same mistake one level up. [root_unsat] is the row
   known to be bad, so the procedure must report it -- both halves of it. *)
let certification_finds_root_unsat ~dir =
  let bad = rows_infeasible_by_arithmetic root_unsat in
  check "D-0030 control: the arithmetic half DOES find root_unsat's infeasible row"
    (List.exists (fun c -> Opb.constr_to_string c = "+1 ~x_ge_2 +1 ~x_ge_3 >= 3 ;") bad);
  (* The over-counting trap, and it needs its own control because root_unsat's bad row
     does NOT exercise it: its two literals are different variables, so summing the two
     polarities and taking their maximum give the same answer. Replacing [max p n] with
     [p + n] leaves every check above green -- measured. A row mentioning one variable
     at both polarities can only reach 1. *)
  let both = Opb.ge [ (1, Lit.bool_true "a"); (1, Lit.bool_false "a") ] 2 in
  check
    "D-0030 control: a variable at both polarities is counted once, not twice, so the \
     arithmetic half finds this row infeasible too"
    (max_attainable_lhs both = 1 && max_attainable_lhs both < Opb.rhs both);
  let ok = Opb.clause [ Lit.bool_true "a"; Lit.bool_false "b" ] in
  check "D-0030 control: ... and it does not fire on an ordinary clause"
    (max_attainable_lhs ok >= Opb.rhs ok);
  match rows_that_refute_alone ~dir ~name:"root_unsat_control" root_unsat with
  | Cannot_certify why -> fail "D-0030 control: the certification did NOT run (%s)" why
  | Refuted_alone ids ->
      check
        "D-0030 control: the checker half DOES find that root_unsat is refuted by one \
         row alone (@c2), so the procedure can be seen working"
        (List.mem 2 ids)

(* -- lin_unsat ------------------------------------------------------------------
   test/models/lin_unsat.fzn: x + y <= 3 against x + y >= 8, over x, y in 0..5. The
   D-0015 Combine derivation: two weakenings of the <= row, then one addition against
   the >= row. It closes at `0 >= 2`, so it has a unit of slack, which is exactly what
   trap 1 warns about and exactly why its `pol-coeff` lane is registered known-slack
   rather than green. *)
let lin_unsat =
  {
    vars = [| ("x", 0, 5); ("y", 0, 5) |];
    rows = [ ([ (1, 0); (1, 1) ], 3); ([ (-1, 0); (-1, 1) ], -8) ];
  }

(* -- chain ----------------------------------------------------------------------
   test/models/chain_sat.fzn's model, as six `<=` rows: a + b + c = 6, b = a + 1,
   c = b + 1, over 0..9. Root propagation does not settle it, so the search branches;
   the first branch fails and is backtracked. D-0018's testing note says this is the
   only shape that can catch a regression in the branch-level derivation -- "a
   root-level UNSAT model cannot catch a regression here".

   Whether its proof verifies is M1-T13's business, not this file's, so the lanes below
   are guarded on its control lane: they run when the branch-level proof verifies and
   are printed as waiting when it does not. *)
let chain =
  {
    vars = [| ("a", 0, 9); ("b", 0, 9); ("c", 0, 9) |];
    rows =
      [
        ([ (1, 0); (1, 1); (1, 2) ], 6);
        ([ (-1, 0); (-1, 1); (-1, 2) ], -6);
        ([ (1, 1); (-1, 0) ], 1);
        ([ (-1, 1); (1, 0) ], -1);
        ([ (1, 2); (-1, 1) ], 1);
        ([ (-1, 2); (1, 1) ], -1);
      ];
  }

(* -- branch_trace ---------------------------------------------------------------
   The stand-in for a D-0018 branch proof, hand-built because the solver does not emit
   one that verifies yet.

   Model: x, y in 0..2 with x + y >= 3. Under the decision x <= 1, y >= 2 follows, and
   the trace line that says so is

       rup +1 y_ge_2 +1 x_ge_2 >= 1 ;

   the claim disjoined with the negation of its reason -- which here is the decision
   itself. That is D-0018 point 1's shape exactly.

   The instance is chosen so that BOTH halves are load-bearing, which makes the lane
   independent of the order Opb happens to print the literals in: `y_ge_2` alone is not
   RUP (x = 2, y = 1 satisfies the model), and `x_ge_2` alone is not RUP either
   (x = 1, y = 2 does). Drop either literal and the checker must reject. That is the
   margin-one property of trap 1 carried over to a clause.

   It is also why this is not a root-level reason: at the root the claim would restate
   what the checker already has, the corruption would be empty, and the lane would go
   green having tested nothing (trap 3). *)
let branch_trace ?mutation ?(name = "branch_trace") ~dir () =
  let opb = Filename.concat dir (name ^ ".opb") in
  let pbp = Filename.concat dir (name ^ ".pbp") in
  let enc = Encoding.create () in
  Encoding.declare_int enc "x" ~lo:0 ~hi:2;
  Encoding.declare_int enc "y" ~lo:0 ~hi:2;
  let _row = Encoding.add_int_lin_le enc [ (-1, "x"); (-1, "y") ] (-3) in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "test_mutation: branch_trace (M1-T15)" ] enc oc;
  close_out oc;
  let oc = open_out pbp in
  let w =
    match mutation with
    | None -> Writer.create ~comments:false ~audit:true oc
    | Some mutation -> Writer.create_mutated ~comments:false ~audit:true ~mutation oc
  in
  Encoding.start_proof enc w;
  (* The decision level, and the fact that arrives under it. *)
  Writer.set_level w 1;
  let _trace =
    Writer.rup_clause w ~origin:"branch_trace: y >= 2 under the decision x <= 1"
      (* Both are real order literals on 0..2, so [Lit.ge] is what [Encoding.ge]
         would hand back: no [Holds]/[Fails] case to thread through here. *)
      [ Lit.ge "y" 2; Lit.ge "x" 2 ]
  in
  (* Backtrack the way search.ml does: re-set the level, then wipe it. Emitting the
     nogood BEFORE the wipe is D-0018 point 4; there is no nogood here because this
     branch does not fail -- supplying one is M1-T13's job, on [chain] above. *)
  Writer.set_level w 1;
  Writer.wipe_level w 1;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits enc [ ("x", 2); ("y", 1) ]));
  close_out oc;
  { pbp; opb; fired = Writer.mutation_fired w }

(* ------------------------------------------------------------------ *)
(* Lanes through the emitter (M1-T26)                                  *)
(* ------------------------------------------------------------------ *)

let contains hay needle =
  let n = String.length needle and h = String.length hay in
  let rec go i = i + n <= h && (String.sub hay i n = needle || go (i + 1)) in
  n = 0 || go 0

(* Why veripb said no. The distinction is the whole of M1-T26 (b): a rejection that
   never reached the derivation says only that the file is malformed. The markers are
   VeriPB 3.0.2's, taken from runs; scripts/mutate_proof.sh classifies on the same list
   and exits 5 where this returns [Rejected_unevaluated], so the two halves of the
   harness agree about what a lane has shown. *)
type verdict = Accepted | Rejected_on_derivation | Rejected_unevaluated | Unchecked

let unevaluated_markers =
  [
    "Syntax error while parsing";
    "is not assigned to a constraint ID";
    "Accessing the database out of bound";
    "has already been deleted";
    "Unsupported version";
  ]

(* An emitter lane has no file to corrupt -- the corruption happened as the proof was
   written -- so it runs the checker itself, through the same [Checker.find] the rest
   of the tree resolves with. D-0023 put the choice of checker in exactly two places;
   this is not a third. A missing checker is a FAILURE, never a skip. *)
let check_proof { pbp; opb; _ } =
  match Checker.find () with
  | None -> (Unchecked, Checker.not_found_message)
  | Some veripb ->
      let log = Filename.temp_file "baguette_mutation_veripb" ".log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
      in
      let out = read_file log in
      (try Sys.remove log with _ -> ());
      let v =
        if rc = 0 then Accepted
        else if List.exists (contains out) unevaluated_markers then Rejected_unevaluated
        else Rejected_on_derivation
      in
      (v, out)

let verdict_name = function
  | Accepted -> "ACCEPTED"
  | Rejected_on_derivation -> "rejected-on-the-derivation"
  | Rejected_unevaluated -> "rejected-without-judging-the-derivation"
  | Unchecked -> "NOTHING CHECKED"

(* The banner [Writer.header] stamps on any proof built by [create_mutated]. Asserted
   on every emitter lane: a corrupted proof that did not say so could be mistaken for a
   real one, and a clean proof that did would mean the stamp had stopped meaning
   anything. *)
let corruption_banner = "DELIBERATELY CORRUPTED PROOF"

(* One emitter lane.

   [build ~name ~mutation] emits the instance with the knob armed and returns the
   [built] record. Four assertions, in order, and the first three are all about the
   ways a lane can be green having tested nothing:

     1. the knob FIRED -- otherwise the proof is honest and its acceptance says
        nothing (see [built]);
     2. the proof carries the corruption banner;
     3. the control has already passed, which the [controlled] token witnesses;
     4. the checker's verdict is the expected one, CLASS INCLUDED. *)
let emitter_lane c ~build ~expect ~knob name =
  let tag = c.c_tag in
  let lane = Printf.sprintf "%s/%s" tag name in
  ran c name;
  let b = build ~name:(Printf.sprintf "%s_%s" tag name) ~mutation:knob in
  if not b.fired then (
    incr checks;
    fail
      "%s: the knob %s found no site it could corrupt, so the proof this lane checked is \
       HONEST. Nothing was tested -- fix the site, do not read the checker's answer."
      lane
      (Writer.Mutation.describe knob))
  else if not (contains (read_file b.pbp) corruption_banner) then (
    incr checks;
    fail "%s: a corrupted proof was emitted without the %S banner" lane corruption_banner)
  else
    let v, out = check_proof b in
    match (v, expect) with
    | Rejected_on_derivation, `Rejects ->
        check
          (Printf.sprintf "%s: veripb rejects the corrupted step, on the derivation" lane)
          true
    | Accepted, `Known_slack why ->
        Printf.printf "xslack %s: veripb accepts this corruption -- %s\n" lane why
    | Accepted, `Rejects ->
        incr checks;
        fail
          "%s: veripb ACCEPTED a deliberately corrupted proof. The honest derivation has \
           slack in it -- the corrupted step is not load-bearing. That is a finding \
           about the propagator, not about this harness: record it in docs/DECISIONS.md. \
           Do not weaken the lane to make it pass."
          lane;
        Printf.printf "       knob: %s\n" (Writer.Mutation.describe knob);
        show out
    | Rejected_on_derivation, `Known_slack _ ->
        incr checks;
        fail
          "XPASS %s: veripb now REJECTS this corruption. The derivation is tighter than \
           it was, or the instance stopped exercising it -- find out which, then delete \
           this lane's known-slack entry."
          lane
    | Unchecked, _ ->
        incr checks;
        fail "%s: %s -- do not read this as a pass" lane (verdict_name Unchecked);
        show out
    | Rejected_unevaluated, _ ->
        incr checks;
        fail
          "%s: veripb answered %s -- the proof did not parse, or a rule cited an id that \
           is gone. An EMITTER knob must never do that: it is the failure the text knobs \
           were moved here to escape. The lane tested the grammar and nothing else."
          lane
          (verdict_name Rejected_unevaluated);
        show out

(* ------------------------------------------------------------------ *)
(* The registry                                                        *)
(*                                                                     *)
(* Known slack: a mutation veripb ACCEPTS today. Each entry is a       *)
(* finding about the derivation, not a licence to ignore the lane.     *)
(* ------------------------------------------------------------------ *)

(* GONE with the `pol` it was about (M8-bits-encoding-T5, D-0131), recorded as the
   measurement it was: lin_unsat's refutation closed at `0 >= 2`, one unit wider than a
   contradiction needs to be, so a one-unit coefficient perturbation of either weakening
   step still closed it (`y_ge_1 >= 2` is still infeasible) -- trap 1 in this file's
   header, measured rather than assumed, and registered as `lin_unsat/pol-coeff`'s
   known slack so it was reported on every run. The root no longer writes that `pol`
   (its close is the trace and `rup >= 1`), so there is no step for the slack to be in. *)

(* GONE (M1-T38), and worth recording why rather than just deleting it.

   M1-T26 registered `root_unsat/truncate-derivation` as known-slack. The reason was not
   slack in the derivation at all: root_unsat's model row

       @c2  +1 ~x_ge_2 +1 ~x_ge_3 >= 3

   asks two coefficient-1 literals to sum to 3 and is ALREADY a contradiction, so
   truncating the `pol` above it to its first operand leaves @c2, which still refutes the
   model. Its sibling `pol-coeff` / `pol-cite` lanes rejected only because
   `conclusion UNSAT : @c3` names @c3 by hint and the corruption makes THAT row
   non-contradicting -- a strictly weaker claim than "the derivation was load-bearing".
   D-0030 has the measurement.

   The registration is not deleted to tidy the table: the lanes moved to
   [triple_unsat], whose rows are each individually satisfiable, and the truncation lane
   there REJECTS. root_unsat itself stays in this file as the control for
   [rows_that_refute_alone] -- the defect is still measured on every run, it is simply
   no longer being mistaken for a lane. *)

(* Registered the way [known_slack] is, and for the same reason: the lane keeps running
   and keeps saying what it is. `drop-line` deletes a derivation step, and a derivation
   step is deleted precisely because something later cites it -- so the checker stops at
   the citation and never judges the derivation. Measured in both formats; see (a) in
   this file's header for the messages. The lane is kept because asserting the CLASS of
   the rejection is worth doing (if it ever starts judging a derivation, that is news),
   and the derivation coverage it never had is now carried by the emitter's
   [Truncate_derivation], which corrupts the same step with its label still bound. *)
let drop_line_is_a_grammar_lane =
  "deleting a step un-defines the label every later citation names, so veripb stops at \
   the grammar; Writer.Mutation.Truncate_derivation is the lane that judges this step's \
   derivation"

(* ------------------------------------------------------------------ *)
(* The root lane (M8-bits-encoding-T5, D-0131)                          *)
(* ------------------------------------------------------------------ *)

(* Since D-0131 a root refutation is the root's TRACE -- one `rup` per root pruning, its
   claim disjoined with the negation of its facts -- then the conflict's own
   `rup ~facts >= 1`, then the empty clause `rup >= 1`, which `conclusion UNSAT` cites.
   The empty clause is RUP because the lines before it put every root bound one unit
   propagation away from the model rows. So the corruption that tests THAT takes those
   lines away and keeps the close: every `rup` but the last is replaced by a tautology
   (`+1 l +1 ~l >= 1`, which RUP accepts anywhere) WITH ITS LABEL KEPT, so every later
   `del` and the conclusion still parse and the checker has to judge the empty clause
   rather than stumble on a dangling name. The instance's rows must not refute it on
   their own ([rows_that_refute_alone] certifies that, and is why the lane sits on
   triple_unsat and lin_unsat), or `rup >= 1` would be accepted whatever stood above it:
   CLAUDE.md's "rup is vacuous over a contradictory database".

   Three corruptions this lane is deliberately NOT, each measured on triple_unsat before
   it was written. A knob on ONE trace line is not a test: the conflict line
   `rup +1 ~x_ge_2 +1 ~y_ge_2 >= 1` and the other unit rebuild the missing bound by unit
   propagation (D-0021's "blanking half a trace proves nothing"). A knob on the conflict
   line is not one either: once the two units are on the page the database is already
   contradictory and any `rup` passes. And raising the empty clause's degree tests the
   parser. Blanking everything but the close is the one corruption the close cannot
   survive, and the checker's wording for it is the RUP one, asserted at full strength. *)
let rup_wording =
  "The constraint is not implied by reverse unit propagation (RUP) from core and derived \
   database."

let blank_trace_lane c ~proof ~opb ~taut =
  let tag = c.c_tag in
  let lane = Printf.sprintf "%s/blank-trace" tag in
  ran c "blank-trace";
  let lines = String.split_on_char '\n' (read_file proof) in
  let blanked = ref 0 in
  let is_label w = String.length w > 2 && String.sub w 0 2 = "@c" in
  let lines' =
    List.map
      (fun l ->
        let t = String.trim l in
        match String.index_opt t ' ' with
        | Some i when is_label (String.sub t 0 i) ->
            let lbl = String.sub t 0 i in
            let body = String.trim (String.sub t i (String.length t - i)) in
            if
              String.length body > 4
              && String.sub body 0 4 = "rup "
              && body <> "rup >= 1 ;"
            then (
              incr blanked;
              Printf.sprintf "%s rup +1 %s +1 ~%s >= 1 ;" lbl taut taut)
            else l
        | _ -> l)
      lines
  in
  if !blanked = 0 then (
    incr checks;
    fail "%s: the proof has no trace line to blank, so nothing was tested" lane)
  else
    let pbp = proof ^ ".blank-trace.pbp" in
    let oc = open_out pbp in
    output_string oc (String.concat "\n" lines');
    close_out oc;
    let v, out = check_proof { pbp; opb; fired = true } in
    match v with
    | Rejected_on_derivation ->
        check
          (Printf.sprintf
             "%s: with every trace line blanked (%d of them) the empty clause is REFUSED \
              -- the root's trace is what the close rests on"
             lane !blanked)
          true;
        check
          (Printf.sprintf "%s: ... at the checker's RUP wording" lane)
          (contains out rup_wording);
        if not (contains out rup_wording) then show out
    | Accepted ->
        incr checks;
        fail
          "%s: veripb ACCEPTED the proof with its whole trace blanked. Either the rows \
           refute the instance alone (then [rows_that_refute_alone] should have said so) \
           or the close no longer rests on the trace. A finding, not a lane to weaken."
          lane;
        show out
    | Rejected_unevaluated ->
        incr checks;
        fail "%s: refused on the GRAMMAR -- the blanking broke a label, not the reasoning"
          lane;
        show out
    | Unchecked ->
        incr checks;
        fail "%s: %s -- do not read this as a pass" lane (verdict_name Unchecked);
        show out

(* ------------------------------------------------------------------ *)

(* ================================================================== *)
(* M7-T5 / D-VACNUM: the `rup` vacuity census                          *)
(*                                                                    *)
(* D-0066 measured that a `rup` line of an UNSAT model's proof can be  *)
(* corrupted -- a literal dropped, a literal's polarity flipped -- and *)
(* the checker still says `s VERIFIED UNSATISFIABLE`, because over a   *)
(* contradictory database everything is RUP. It drew from that the     *)
(* rule that had worked for `red` (D-0053): verify over a SATISFIABLE  *)
(* model. M7-T5 put that rule to the checker rather than believing it, *)
(* and it is WRONG for `rup`. On chain_sat -- satisfiable, answered    *)
(* SAT, nine-wide domains -- a polarity flip is accepted on some of    *)
(* its `rup` lines and refused on others. Satisfiability is not the    *)
(* discriminator; being LOAD-BEARING FOR A LATER LINE is, which is     *)
(* trap 3 in this file's own header stated one level up.               *)
(*                                                                    *)
(* So this census asserts four things on each of two models, one UNSAT *)
(* and one SAT, and the pair is the point:                             *)
(*                                                                    *)
(*   1. the honest proof verifies (without this the rest is noise);     *)
(*   2. SOME `rup` line tolerates a polarity flip -- the D-0066        *)
(*      exposure, on the page and re-measured on every run rather than *)
(*      remembered from a decision record;                             *)
(*   3. SOME `rup` line does NOT -- so a lane pinned to such a line is *)
(*      a real test;                                                   *)
(*   4. and that refusal is the RUP JUDGEMENT at the checker's full    *)
(*      wording, not a parse error and not an exit status.             *)
(*                                                                    *)
(* (2) holding on the SAT model is the correction to D-0066: a lane    *)
(* rebuilt over a satisfiable model on that advice alone would have    *)
(* been just as vacuous, and this check is what says so.               *)
(*                                                                    *)
(* The mutation is the POLARITY FLIP and not the dropped literal, on   *)
(* purpose. Dropping a literal can leave a claim that is genuinely     *)
(* stronger and genuinely implied, so its acceptance is ambiguous --   *)
(* trap 2 in this file's header, again. A flip yields a DIFFERENT      *)
(* claim, which the database owes nothing to; accepting it is          *)
(* vacuity and nothing else.                                           *)
(* ================================================================== *)

module F = Baguette_flatzinc
module Compile = Baguette_flatzinc.Compile

let rup_judgement_sentence =
  "The constraint is not implied by reverse unit propagation (RUP) from core and derived \
   database"

(* Solve a FlatZinc source through the real pipeline and leave the .opb/.pbp pair
   behind. [fired] is true because the census corrupts the TEXT afterwards -- no
   emitter knob is armed here, so the banner check that guards [emitter_lane] does not
   apply and the record is used only to carry the two paths to [check_proof]. *)
let solve_fzn ~dir ~name src =
  let m = F.Builder.of_string ~file:"census" src in
  let c = Compile.compile m in
  let opb = Filename.concat dir (name ^ ".opb")
  and pbp = Filename.concat dir (name ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "M7-T5 census: " ^ name ] c.Compile.encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof c.Compile.encoding writer;
  let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
  let stats = Search.stats_create () in
  let outcome =
    Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
      ~check:(fun _ -> true)
      ~stats ()
  in
  close_out oc;
  ({ pbp; opb; fired = true }, outcome)

(* A `rup` line with at least one literal on it. The rule name may be preceded by a
   label (`@c5 rup ...`), and `rup >= 1 ;` -- the empty clause D-0022 closes with -- has
   no literal to flip and is not eligible. *)
let is_rup_with_a_literal l =
  let ws = List.filter (fun w -> w <> "") (String.split_on_char ' ' (String.trim l)) in
  let rec rule = function
    | w :: rest when String.length w > 1 && w.[0] = '@' -> rule rest
    | w :: _ -> w
    | [] -> ""
  in
  rule ws = "rup" && List.exists (fun w -> w = "+1") ws

let flip_polarity lit =
  if String.length lit > 0 && lit.[0] = '~' then String.sub lit 1 (String.length lit - 1)
  else "~" ^ lit

(* Flip the FIRST literal's polarity on the [n]th eligible `rup` line, 1-based.
   Returns the path written, or [None] when there is no such line. *)
let flip_nth_rup ~proof ~out ~n =
  let lines = String.split_on_char '\n' (read_file proof) in
  let seen = ref 0 and hit = ref false in
  let rewrite l =
    let ws = Array.of_list (String.split_on_char ' ' l) in
    let len = Array.length ws in
    let rec go i =
      if i + 1 >= len then false
      else if ws.(i) = "+1" then (
        ws.(i + 1) <- flip_polarity ws.(i + 1);
        true)
      else go (i + 1)
    in
    if go 0 then (
      hit := true;
      String.concat " " (Array.to_list ws))
    else l
  in
  let out_lines =
    List.map
      (fun l ->
        if is_rup_with_a_literal l then (
          incr seen;
          if !seen = n then rewrite l else l)
        else l)
      lines
  in
  if not !hit then None
  else
    let oc = open_out out in
    output_string oc (String.concat "\n" out_lines);
    close_out oc;
    Some out

type census = { n_rup : int; accepted : int; judged : int; judgement : bool; other : int }

let census_of ~dir ~name ~src =
  let b, outcome = solve_fzn ~dir ~name src in
  let v, out = check_proof b in
  check
    (Printf.sprintf
       "census/%s CONTROL: the honest proof is accepted (a census over a proof that does \
        not verify measures nothing)"
       name)
    (v = Accepted);
  if v <> Accepted then show out;
  let n_rup =
    List.length
      (List.filter is_rup_with_a_literal (String.split_on_char '\n' (read_file b.pbp)))
  in
  let accepted = ref 0 and judged = ref 0 and other = ref 0 and judgement = ref false in
  for i = 1 to n_rup do
    let mpbp = Filename.concat dir (Printf.sprintf "%s_flip%d.pbp" name i) in
    match flip_nth_rup ~proof:b.pbp ~out:mpbp ~n:i with
    | None -> ()
    | Some _ -> (
        let v, out = check_proof { b with pbp = mpbp } in
        (match v with
        | Accepted -> incr accepted
        | Rejected_on_derivation ->
            incr judged;
            if contains out rup_judgement_sentence then judgement := true
        | _ -> incr other);
        try Sys.remove mpbp with _ -> ())
  done;
  ( outcome,
    {
      n_rup;
      accepted = !accepted;
      judged = !judged;
      judgement = !judgement;
      other = !other;
    } )

(* D-0066's own model, verbatim from test/models/ne_eq_unsat.fzn: x <> y and x = y over
   1..2. The refutation rests on clauses, so the file is `rup`-heavy, and the database
   is contradictory well before the end. *)
let census_unsat_src =
  "var 1..2: x :: output_var;\n\
   var 1..2: y :: output_var;\n\
   constraint int_ne(x, y);\n\
   constraint int_eq(x, y);\n\
   solve satisfy;\n"

(* test/models/chain_sat.fzn: a + b + c = 6, b = a + 1, c = b + 1 over 0..9. SATISFIABLE,
   and it branches -- the shape D-0018 says is the only one that can catch a regression
   in the branch-level derivation. Domains are single-digit; see CLAUDE.md on width. *)
let census_sat_src =
  "array [1..3] of int: ones = [1, 1, 1];\n\
   array [1..2] of int: diff = [1, -1];\n\
   var 0..9: a :: output_var;\n\
   var 0..9: b :: output_var;\n\
   var 0..9: c :: output_var;\n\
   constraint int_lin_eq(ones, [a, b, c], 6);\n\
   constraint int_lin_eq(diff, [b, a], 1);\n\
   constraint int_lin_eq(diff, [c, b], 1);\n\
   solve satisfy;\n"

let census ~dir =
  print_endline "";
  let outcome_u, u = census_of ~dir ~name:"census_unsat" ~src:census_unsat_src in
  check "census/census_unsat: the model really is UNSAT" (outcome_u = Search.Unsat);
  Printf.printf
    "note: census_unsat -- %d eligible `rup` lines, %d polarity flips ACCEPTED, %d \
     refused on the judgement, %d refused without one\n"
    u.n_rup u.accepted u.judged u.other;
  check
    "census (UNSAT): D-0066 holds and is re-measured here -- a polarity flip in a `rup` \
     line is ACCEPTED, so a lane pinned to such a line tests nothing"
    (u.accepted > 0);
  check
    (Printf.sprintf
       "census (UNSAT): and it is TOTAL on this model -- all %d of %d flips accepted. \
        Every `rup` line in this proof could say something else and the checker would \
        not notice"
       u.accepted u.n_rup)
    (u.n_rup > 0 && u.accepted = u.n_rup);

  let outcome_s, s = census_of ~dir ~name:"census_sat" ~src:census_sat_src in
  check "census/census_sat: the model really is SAT"
    (match outcome_s with Search.Sat _ -> true | _ -> false);
  Printf.printf
    "note: census_sat -- %d eligible `rup` lines, %d polarity flips ACCEPTED, %d refused \
     on the judgement, %d refused without one\n"
    s.n_rup s.accepted s.judged s.other;
  check
    "census (SAT): THE CORRECTION TO D-0066 -- a polarity flip is ACCEPTED on a \
     SATISFIABLE model too, so `rebuild the lane over a SAT model' is not by itself a \
     cure for `rup' the way it is for `red'"
    (s.accepted > 0);
  check
    "census (SAT): and some `rup` lines ARE load-bearing -- the flip is refused there, \
     which is what a real `rup` break lane has to be pinned to"
    (s.judged > 0);
  check
    "census (SAT): ... at the checker's full wording, so the lane can tell a JUDGEMENT \
     from a parse error"
    s.judgement

(* ------------------------------------------------------------------ M7-T28 *)
(* regular (D-0146): the instance and the two lane shapes its lanes use.   *)
(* ------------------------------------------------------------------ *)

(* D-0146 section 4's instance 2 -- Q = 4 over letters 1..4, F = {4}, two live states in
   layer 1 whatever x0 is -- with the row x2 <= x1 + 1 and a SPLIT on x1 first. The low
   half x1 <= 2 kills state 4 at layer 2 (its only live way in is the letter 4), and that
   forward death is the line the lemmas exist for: x1 keeps TWO values, so unit
   propagation fixes no letter and the forward rows alone do not refute s2_4 (probe q2).
   Then layer 3 needs x2 = 4 > x1 + 1, the branch fails, and its trace is on the page with
   the decision fact x1 <= 2 on that line's tail. The high half finds a word. *)
let regular_src =
  let flags = List.init 16 (fun k -> Printf.sprintf "s%d_%d" (k / 4) ((k mod 4) + 1)) in
  String.concat ""
    ([
       "var 1..4: x0 :: output_var;\n";
       "var 1..4: x1 :: output_var;\n";
       "var 1..4: x2 :: output_var;\n";
     ]
    @ List.map (fun f -> Printf.sprintf "var bool: %s;\n" f) flags
    @ [
        "constraint baguette_regular([x0, x1, x2], 4, 1, [2, 3, 0, 0, 2, 2, 2, 4, 3, 3, \
         3, 4, 4, 4, 4, 4], 1, [4], [";
        String.concat ", " flags;
        "]);\n";
        "constraint int_lin_le([1, -1], [x2, x1], 1);\n";
        "solve :: int_search([x1, x0, x2], input_order, indomain_split, complete) satisfy;\n";
      ])

(* inverse (D-0151 section 2): f and g on 1..3, each the other's inverse, with
   g2 + g3 <= 4 and a split on f1 first. The low half f1 <= 1 takes 2 and 3 out of f1, so
   the CHANNEL removes 1 from g2 and from g3 -- `g2 >= 2` with the decision fact f1 <= 1
   on its tail, the line the `channel-fact` lane corrupts -- and then g2 = g3 = 2 is a
   pigeonhole the stage-2 all_different over g (or the channel) refutes. The high half
   finds f = g = [2, 1, 3]. Both arrays are distinct variables, so compile.ml posts the
   two all_different instances whose pairwise rows are the cited ROOT LEMMAS the
   `lemma-rhs` lane corrupts. *)
let inverse_src =
  String.concat ""
    (List.map
       (fun x -> Printf.sprintf "var 1..3: %s :: output_var;\n" x)
       [ "f1"; "f2"; "f3"; "g1"; "g2"; "g3" ]
    @ [
        "constraint baguette_inverse([f1, f2, f3], 1, [g1, g2, g3], 1);\n";
        "constraint int_lin_le([1, 1], [g2, g3], 4);\n";
        "solve :: int_search([f1, f2, f3, g1, g2, g3], input_order, indomain_min, \
         complete) satisfy;\n";
      ])

(* member (D-0159): x1, x2 over {1, 3} (declared holes), x3 and y over 1..3, x4 over 1..4,
   and w1 w2 w3 a pigeonhole only while x3 = 3. Largest-first: x4 = 4 kills b4 on the one
   fact x4 >= 4 (y never exceeds 3) -- the line the `death-fact` lane corrupts; x3 = 3
   leaves y's value 2 held by no live position, x1 and x2 excluding it by their HOLE only,
   so the removal `y <> 2` is made AHEAD: one lemma per position (b4's is its death line,
   already on the page), the OR row, the sum divided -- the derivation the `gap-lemma` and
   `no-ahead` lanes corrupt and delete. The w branch then fails, so all of it is on the
   page; x3 = 2 solves. *)
let member_src =
  String.concat ""
    [
      "var {1,3}: x1 :: output_var;\n";
      "var {1,3}: x2 :: output_var;\n";
      "var 1..3: x3 :: output_var;\n";
      "var 1..4: x4 :: output_var;\n";
      "var 1..3: y :: output_var;\n";
      "var bool: b1;\nvar bool: b2;\nvar bool: b3;\nvar bool: b4;\n";
      "var 1..2: w1;\nvar 1..2: w2;\nvar 1..3: w3;\n";
      "constraint baguette_member([x1, x2, x3, x4], y, [b1, b2, b3, b4]);\n";
      "constraint int_ne(w1, w2);\n\
       constraint int_ne(w1, w3);\n\
       constraint int_ne(w2, w3);\n";
      "constraint int_lin_le([1, 1], [w3, x3], 5);\n";
      "solve :: int_search([x4, x3, w1, w2, w3, y, x1, x2], input_order, indomain_max, \
       complete) satisfy;\n";
    ]

(* The gap removal's trace line in [member_src]'s proof: `y <> 2` on b4's tail and x3's
   bound. Pinned verbatim, so a change in what member.ml records reddens the lane rather
   than retargeting it. *)
let member_gap_line = "rup +1 ~y_ge_2 +1 y_ge_3 +1 ~x4_ge_4 +1 ~x3_ge_3 >= 1 ;"

(* diffn (D-0213, M18-coverage-T2): a scene written the way mznlib/fzn_diffn.mzn
   flattens it -- four reified disjuncts and a clause per pair, an ORDER copy of every
   coordinate tied by two int_lin_le rows, and the two relaxations as
   baguette_cumulative over the copies. Six rectangles in a 5 x 5 box (area 24 of 25),
   searched in an order that places y before x for half of them: the time-tables push
   with derivations ahead, the first choices fail, and the box is packed after
   backjumps. Found by a search over random scenes for one whose derivations are
   LOAD-BEARING: on most small scenes every push is RUP from its capacity row alone
   (cumulative.ml's header: that takes two tasks in the row that are neither compulsory
   nor the target), so a corrupted derivation is accepted there and the lane would be
   green for no reason. SATISFIABLE, so a refusal below is a judgement on a line. *)
let diffn_lane_src =
  let rs =
    [
      ("a", 0, 3, 0, 4, 2, 1);
      ("b", 0, 4, 0, 2, 1, 3);
      ("c", 0, 4, 0, 3, 1, 2);
      ("d", 0, 2, 0, 3, 3, 2);
      ("e", 0, 2, 0, 4, 3, 1);
      ("f", 0, 3, 0, 2, 2, 3);
    ]
  in
  let b = Buffer.create 4096 in
  let p fmt = Printf.bprintf b fmt in
  p
    "predicate baguette_cumulative(array [int] of var int: s,array [int] of int: d,array \
     [int] of int: r,int: b);\n";
  List.iter
    (fun (n, xl, xu, yl, yu, _, _) ->
      p "var %d..%d: x%s :: output_var;\nvar %d..%d: y%s :: output_var;\n" xl xu n yl yu n)
    rs;
  List.iter
    (fun (n, xl, xu, yl, yu, _, _) ->
      p "var %d..%d: cx%s;\nvar %d..%d: cy%s;\n" xl xu n yl yu n)
    rs;
  let rec pairs = function
    | [] -> []
    | a :: t -> List.map (fun b -> (a, b)) t @ pairs t
  in
  let ps = pairs rs in
  List.iter
    (fun ((i, _, _, _, _, _, _), (j, _, _, _, _, _, _)) ->
      for k = 1 to 4 do
        p "var bool: b%s%s%d;\n" i j k
      done)
    ps;
  List.iter
    (fun ((i, _, _, _, _, wi, hi), (j, _, _, _, _, wj, hj)) ->
      p "constraint int_lin_le_reif([1, -1], [x%s, x%s], %d, b%s%s1);\n" i j (-wi) i j;
      p "constraint int_lin_le_reif([1, -1], [y%s, y%s], %d, b%s%s2);\n" i j (-hi) i j;
      p "constraint int_lin_le_reif([1, -1], [x%s, x%s], %d, b%s%s3);\n" j i (-wj) i j;
      p "constraint int_lin_le_reif([1, -1], [y%s, y%s], %d, b%s%s4);\n" j i (-hj) i j;
      p "constraint bool_clause([b%s%s1, b%s%s2, b%s%s3, b%s%s4], []);\n" i j i j i j i j)
    ps;
  List.iter
    (fun (n, _, _, _, _, _, _) ->
      List.iter
        (fun c ->
          p "constraint int_lin_le([1, -1], [c%s%s, %s%s], 0);\n" c n c n;
          p "constraint int_lin_le([-1, 1], [c%s%s, %s%s], 0);\n" c n c n)
        [ "x"; "y" ])
    rs;
  let col f = String.concat ", " (List.map f rs) in
  p "constraint baguette_cumulative([%s], [%s], [%s], 5);\n"
    (col (fun (n, _, _, _, _, _, _) -> "cx" ^ n))
    (col (fun (_, _, _, _, _, w, _) -> string_of_int w))
    (col (fun (_, _, _, _, _, _, h) -> string_of_int h));
  p "constraint baguette_cumulative([%s], [%s], [%s], 5);\n"
    (col (fun (n, _, _, _, _, _, _) -> "cy" ^ n))
    (col (fun (_, _, _, _, _, _, h) -> string_of_int h))
    (col (fun (_, _, _, _, _, w, _) -> string_of_int w));
  p
    "solve :: int_search([yf, yc, ye, xe, xb, xd, xf, yb, xc, ya, xa, yd], input_order, \
     indomain_min, complete) satisfy;\n";
  Buffer.contents b

(* table (D-0206, M18-coverage-T1): x1 decided first at its minimum. x1 = 1 kills the
   three tuples that need x1 >= 2 (one trace line each, on the bound), sets s1 on their
   tails (C), and s1 fixes x2 = 1 (E), which int_ne(x1, x2) refutes; x1 = 2 then solves.
   SATISFIABLE, so a refusal below is a judgement on a line, not the rup vacuity of a
   contradictory database (CLAUDE.md, proof discipline). *)
let table_src =
  String.concat ""
    [
      "predicate baguette_table(array [int] of var int: x,array [int] of int: t,array \
       [int] of var bool: s);\n";
      "var 1..3: x1 :: output_var;\n\
       var 1..3: x2 :: output_var;\n\
       var 1..3: y :: output_var;\n";
      "var bool: s1;\nvar bool: s2;\nvar bool: s3;\nvar bool: s4;\n";
      "constraint baguette_table([x1, x2], [1, 1, 2, 3, 3, 1, 3, 2], [s1, s2, s3, s4]);\n";
      "constraint int_le(x2, y);\nconstraint int_ne(x1, x2);\n";
      "solve :: int_search([x1, y, x2], input_order, indomain_min, complete) satisfy;\n";
    ]

(* circuit (D-0217, M18-coverage-T3): an eight-city tour whose cost must not exceed the
   optimum (18), as a SATISFACTION problem so that the search meets conflicts and writes
   its trace, and a tour exists (a refusal below is a judgement on a line, not the rup
   vacuity of a contradictory database). Two lines of that trace are the targets:
   - the PREVENT line removing 3 from s5 under s3 = 7 and s7 = 5, a chain that avoids the
     root, so the positions are not pinned and the line rests on the cut written ahead of
     it (three GE rows divided by 8);
   - a POSITION line, p4 >= 6 from s4 = 7 and the pinned p7 >= 7 (END above it).
   The lines are named by their text, as [member_gap_line] is: a change of the search
   that moves them makes the lanes say "not in the proof" rather than test another line. *)
let circuit_src =
  String.concat ""
    [
      "predicate baguette_circuit(array [int] of var int: xs,array [int] of var int: \
       pos,int: root);\n";
      "var 1..8: s1 :: output_var;\n";
      "var 1..8: s2 :: output_var;\n";
      "var 1..8: s3 :: output_var;\n";
      "var 1..8: s4 :: output_var;\n";
      "var 1..8: s5 :: output_var;\n";
      "var 1..8: s6 :: output_var;\n";
      "var 1..8: s7 :: output_var;\n";
      "var 1..8: s8 :: output_var;\n";
      "var 1..7: p2;\n";
      "var 1..7: p3;\n";
      "var 1..7: p4;\n";
      "var 1..7: p5;\n";
      "var 1..7: p6;\n";
      "var 1..7: p7;\n";
      "var 1..7: p8;\n";
      "var 0..9: c1;\n";
      "var 0..9: c2;\n";
      "var 0..9: c3;\n";
      "var 0..9: c4;\n";
      "var 0..9: c5;\n";
      "var 0..9: c6;\n";
      "var 0..9: c7;\n";
      "var 0..9: c8;\n";
      "constraint array_int_element(s1, [0, 4, 5, 2, 7, 8, 3, 2], c1);\n";
      "constraint array_int_element(s2, [2, 0, 1, 7, 9, 5, 1, 4], c2);\n";
      "constraint array_int_element(s3, [9, 9, 0, 6, 5, 3, 2, 5], c3);\n";
      "constraint array_int_element(s4, [4, 1, 5, 0, 5, 4, 3, 5], c4);\n";
      "constraint array_int_element(s5, [5, 6, 2, 6, 0, 7, 9, 4], c5);\n";
      "constraint array_int_element(s6, [3, 4, 8, 5, 2, 0, 9, 5], c6);\n";
      "constraint array_int_element(s7, [1, 5, 5, 9, 4, 7, 0, 7], c7);\n";
      "constraint array_int_element(s8, [5, 7, 8, 3, 4, 5, 5, 0], c8);\n";
      "constraint all_different_int([s1, s2, s3, s4, s5, s6, s7, s8]);\n";
      "constraint baguette_circuit([s1, s2, s3, s4, s5, s6, s7, s8], [p2, p3, p4, p5, \
       p6, p7, p8], 1);\n";
      "constraint int_lin_le([1, 1, 1, 1, 1, 1, 1, 1], [c1, c2, c3, c4, c5, c6, c7, c8], \
       18);\n";
      "solve :: int_search([s1, s2, s3, s4, s5, s6, s7, s8], input_order, indomain_min, \
       complete) satisfy;\n";
    ]

let circuit_prevent_line =
  "rup +1 ~s3_ge_7 +1 s3_ge_8 +1 ~s7_ge_5 +1 s7_ge_6 +1 ~s5_ge_3 +1 s5_ge_4 >= 1 ;"

let circuit_position_line = "rup +1 p4_ge_6 +1 ~s4_ge_7 +1 s4_ge_8 +1 ~p7_ge_7 >= 1 ;"

(* A text lane over the honest circuit proof: [mutate lines i] rewrites the proof around
   line [i], the one whose body is [target], and the result must be refused at the RUP
   wording. Labels stay bound, so the checker judges a derivation, not the grammar. *)
let circuit_text_lane c ~proof ~opb ~target ~mutate name =
  let lane = Printf.sprintf "%s/%s" c.c_tag name in
  ran c name;
  let lines = Array.of_list (String.split_on_char '\n' (read_file proof)) in
  let body l =
    let l = String.trim l in
    if String.length l > 0 && l.[0] = '@' then
      match String.index_opt l ' ' with
      | Some k -> String.sub l (k + 1) (String.length l - k - 1)
      | None -> l
    else l
  in
  let at = ref (-1) in
  Array.iteri (fun i l -> if !at < 0 && body l = target then at := i) lines;
  if !at < 1 then (
    incr checks;
    fail "%s: the target line is not in the proof, so nothing was tested" lane)
  else
    match mutate lines !at with
    | None ->
        incr checks;
        fail "%s: the mutation found nothing to corrupt around the target" lane
    | Some kept ->
        let pbp = proof ^ "." ^ name ^ ".pbp" in
        let oc = open_out pbp in
        output_string oc (String.concat "\n" (Array.to_list kept));
        close_out oc;
        let v, out = check_proof { pbp; opb; fired = true } in
        let rejected = v = Rejected_on_derivation in
        check (Printf.sprintf "%s: veripb rejects the corrupted proof" lane) rejected;
        check
          (Printf.sprintf "%s: ... at the checker's RUP wording" lane)
          (contains out rup_wording);
        if not (rejected && contains out rup_wording) then show out

(* The label of a line and its words after it. *)
let label_and_words l =
  match String.split_on_char ' ' (String.trim l) with
  | lab :: rest when String.length lab > 0 && lab.[0] = '@' -> Some (lab, rest)
  | _ -> None

(* The pol just before line [i] keeps its label and its FIRST operand only. *)
let circuit_truncate_cut lines i =
  match label_and_words lines.(i - 1) with
  | Some (lab, "pol" :: first :: _ :: _) ->
      let kept = Array.copy lines in
      kept.(i - 1) <- Printf.sprintf "%s pol %s ;" lab first;
      Some kept
  | _ -> None

(* Line [i] loses its last literal (a fact the claim rests on). *)
let circuit_drop_last lines i =
  match label_and_words lines.(i) with
  | Some (lab, "rup" :: words) -> (
      let rec split acc = function
        | ">=" :: _ -> List.rev acc
        | w :: rest -> split (w :: acc) rest
        | [] -> List.rev acc
      in
      match List.rev (split [] words) with
      | _lit :: _coef :: (_ :: _ :: _ :: _ as keep_rev) ->
          let kept = Array.copy lines in
          kept.(i) <-
            Printf.sprintf "%s rup %s >= 1 ;" lab (String.concat " " (List.rev keep_rev));
          Some kept
      | _ -> None)
  | _ -> None

(* bin packing (D-0220, M18-coverage-T4): eight items into three bins whose capacities sum
   to the total weight, two disequalities, as a SATISFACTION problem so that the search
   meets conflicts (25) and writes its trace, and a packing exists (a refusal below is a
   judgement on a line, not the rup vacuity of a contradictory database). The indicators
   are written as mznlib writes them, one int_eq_reif per (item, bin). [bp_capa_src] is the
   `bin_packing_capa` shape, one `baguette_bool_lin_le` per bin; [bp_load_src] the
   `bin_packing_load` shape, one `baguette_bool_lin_eq` per bin against a load variable
   bounded by the capacity. The target lines are a bin row's own prunings, named by their
   text as [circuit_prevent_line] is:
   - capa: item 3 (weight 5) kept out of bin 1 (capacity 12) once items 1 and 2 (6 + 5) are in;
   - load: l1 >= 11 once items 1 and 2 are in bin 1. *)
let bp_capa_src =
  String.concat ""
    [
      "predicate baguette_bool_lin_le(array [int] of int: a, array [int] of var bool: x, \
       int: c);\n";
      "var 1..3: x1 :: output_var;\n";
      "var 1..3: x2 :: output_var;\n";
      "var 1..3: x3 :: output_var;\n";
      "var 1..3: x4 :: output_var;\n";
      "var 1..3: x5 :: output_var;\n";
      "var 1..3: x6 :: output_var;\n";
      "var 1..3: x7 :: output_var;\n";
      "var 1..3: x8 :: output_var;\n";
      "var bool: e1_1;\n";
      "var bool: e1_2;\n";
      "var bool: e1_3;\n";
      "var bool: e2_1;\n";
      "var bool: e2_2;\n";
      "var bool: e2_3;\n";
      "var bool: e3_1;\n";
      "var bool: e3_2;\n";
      "var bool: e3_3;\n";
      "var bool: e4_1;\n";
      "var bool: e4_2;\n";
      "var bool: e4_3;\n";
      "var bool: e5_1;\n";
      "var bool: e5_2;\n";
      "var bool: e5_3;\n";
      "var bool: e6_1;\n";
      "var bool: e6_2;\n";
      "var bool: e6_3;\n";
      "var bool: e7_1;\n";
      "var bool: e7_2;\n";
      "var bool: e7_3;\n";
      "var bool: e8_1;\n";
      "var bool: e8_2;\n";
      "var bool: e8_3;\n";
      "constraint int_eq_reif(x1, 1, e1_1);\n";
      "constraint int_eq_reif(x1, 2, e1_2);\n";
      "constraint int_eq_reif(x1, 3, e1_3);\n";
      "constraint int_eq_reif(x2, 1, e2_1);\n";
      "constraint int_eq_reif(x2, 2, e2_2);\n";
      "constraint int_eq_reif(x2, 3, e2_3);\n";
      "constraint int_eq_reif(x3, 1, e3_1);\n";
      "constraint int_eq_reif(x3, 2, e3_2);\n";
      "constraint int_eq_reif(x3, 3, e3_3);\n";
      "constraint int_eq_reif(x4, 1, e4_1);\n";
      "constraint int_eq_reif(x4, 2, e4_2);\n";
      "constraint int_eq_reif(x4, 3, e4_3);\n";
      "constraint int_eq_reif(x5, 1, e5_1);\n";
      "constraint int_eq_reif(x5, 2, e5_2);\n";
      "constraint int_eq_reif(x5, 3, e5_3);\n";
      "constraint int_eq_reif(x6, 1, e6_1);\n";
      "constraint int_eq_reif(x6, 2, e6_2);\n";
      "constraint int_eq_reif(x6, 3, e6_3);\n";
      "constraint int_eq_reif(x7, 1, e7_1);\n";
      "constraint int_eq_reif(x7, 2, e7_2);\n";
      "constraint int_eq_reif(x7, 3, e7_3);\n";
      "constraint int_eq_reif(x8, 1, e8_1);\n";
      "constraint int_eq_reif(x8, 2, e8_2);\n";
      "constraint int_eq_reif(x8, 3, e8_3);\n";
      "constraint baguette_bool_lin_le([6, 5, 5, 5, 4, 4, 3, 2], [e1_1, e2_1, e3_1, \
       e4_1, e5_1, e6_1, e7_1, e8_1], 12);\n";
      "constraint baguette_bool_lin_le([6, 5, 5, 5, 4, 4, 3, 2], [e1_2, e2_2, e3_2, \
       e4_2, e5_2, e6_2, e7_2, e8_2], 11);\n";
      "constraint baguette_bool_lin_le([6, 5, 5, 5, 4, 4, 3, 2], [e1_3, e2_3, e3_3, \
       e4_3, e5_3, e6_3, e7_3, e8_3], 11);\n";
      "constraint int_ne(x2, x3);\n";
      "constraint int_ne(x7, x6);\n";
      "solve :: int_search([x1, x2, x3, x4, x5, x6, x7, x8], input_order, indomain_min, \
       complete) satisfy;\n";
    ]

let bp_load_src =
  String.concat ""
    [
      "predicate baguette_bool_lin_eq(array [int] of int: a, array [int] of var bool: x, \
       var int: y);\n";
      "var 0..12: l1;\n";
      "var 0..12: l2;\n";
      "var 0..12: l3;\n";
      "var 1..3: x1 :: output_var;\n";
      "var 1..3: x2 :: output_var;\n";
      "var 1..3: x3 :: output_var;\n";
      "var 1..3: x4 :: output_var;\n";
      "var 1..3: x5 :: output_var;\n";
      "var 1..3: x6 :: output_var;\n";
      "var 1..3: x7 :: output_var;\n";
      "var 1..3: x8 :: output_var;\n";
      "var bool: e1_1;\n";
      "var bool: e1_2;\n";
      "var bool: e1_3;\n";
      "var bool: e2_1;\n";
      "var bool: e2_2;\n";
      "var bool: e2_3;\n";
      "var bool: e3_1;\n";
      "var bool: e3_2;\n";
      "var bool: e3_3;\n";
      "var bool: e4_1;\n";
      "var bool: e4_2;\n";
      "var bool: e4_3;\n";
      "var bool: e5_1;\n";
      "var bool: e5_2;\n";
      "var bool: e5_3;\n";
      "var bool: e6_1;\n";
      "var bool: e6_2;\n";
      "var bool: e6_3;\n";
      "var bool: e7_1;\n";
      "var bool: e7_2;\n";
      "var bool: e7_3;\n";
      "var bool: e8_1;\n";
      "var bool: e8_2;\n";
      "var bool: e8_3;\n";
      "constraint int_eq_reif(x1, 1, e1_1);\n";
      "constraint int_eq_reif(x1, 2, e1_2);\n";
      "constraint int_eq_reif(x1, 3, e1_3);\n";
      "constraint int_eq_reif(x2, 1, e2_1);\n";
      "constraint int_eq_reif(x2, 2, e2_2);\n";
      "constraint int_eq_reif(x2, 3, e2_3);\n";
      "constraint int_eq_reif(x3, 1, e3_1);\n";
      "constraint int_eq_reif(x3, 2, e3_2);\n";
      "constraint int_eq_reif(x3, 3, e3_3);\n";
      "constraint int_eq_reif(x4, 1, e4_1);\n";
      "constraint int_eq_reif(x4, 2, e4_2);\n";
      "constraint int_eq_reif(x4, 3, e4_3);\n";
      "constraint int_eq_reif(x5, 1, e5_1);\n";
      "constraint int_eq_reif(x5, 2, e5_2);\n";
      "constraint int_eq_reif(x5, 3, e5_3);\n";
      "constraint int_eq_reif(x6, 1, e6_1);\n";
      "constraint int_eq_reif(x6, 2, e6_2);\n";
      "constraint int_eq_reif(x6, 3, e6_3);\n";
      "constraint int_eq_reif(x7, 1, e7_1);\n";
      "constraint int_eq_reif(x7, 2, e7_2);\n";
      "constraint int_eq_reif(x7, 3, e7_3);\n";
      "constraint int_eq_reif(x8, 1, e8_1);\n";
      "constraint int_eq_reif(x8, 2, e8_2);\n";
      "constraint int_eq_reif(x8, 3, e8_3);\n";
      "constraint baguette_bool_lin_eq([6, 5, 5, 5, 4, 4, 3, 2], [e1_1, e2_1, e3_1, \
       e4_1, e5_1, e6_1, e7_1, e8_1], l1);\n";
      "constraint int_le(l1, 12);\n";
      "constraint baguette_bool_lin_eq([6, 5, 5, 5, 4, 4, 3, 2], [e1_2, e2_2, e3_2, \
       e4_2, e5_2, e6_2, e7_2, e8_2], l2);\n";
      "constraint int_le(l2, 11);\n";
      "constraint baguette_bool_lin_eq([6, 5, 5, 5, 4, 4, 3, 2], [e1_3, e2_3, e3_3, \
       e4_3, e5_3, e6_3, e7_3, e8_3], l3);\n";
      "constraint int_le(l3, 11);\n";
      "constraint int_ne(x2, x3);\n";
      "constraint int_ne(x7, x6);\n";
      "solve :: int_search([x1, x2, x3, x4, x5, x6, x7, x8], input_order, indomain_min, \
       complete) satisfy;\n";
    ]

let bp_capa_line = "rup +1 ~e3_1_ge_1 +1 ~e1_1_ge_1 +1 ~e2_1_ge_1 >= 1 ;"
let bp_load_line = "rup +1 l1_ge_11 +1 ~e1_1_ge_1 +1 ~e2_1_ge_1 >= 1 ;"

(* An emitter lane that also asserts the checker's WORDING at full strength: a rejection
   on the grammar would satisfy [Rejected_on_derivation]'s exit status and say nothing
   about the derivation (CLAUDE.md, "assert the checker's wording"). *)
let regular_lane c ~build ~knob name =
  let lane = Printf.sprintf "%s/%s" c.c_tag name in
  ran c name;
  let b = build ~name:(Printf.sprintf "%s_%s" c.c_tag name) ~mutation:knob in
  if not b.fired then (
    incr checks;
    fail "%s: the knob %s found no site it could corrupt -- nothing was tested" lane
      (Writer.Mutation.describe knob))
  else
    let v, out = check_proof b in
    let rejected = v = Rejected_on_derivation in
    check (Printf.sprintf "%s: veripb rejects the corrupted step" lane) rejected;
    check
      (Printf.sprintf "%s: ... at the checker's RUP wording" lane)
      (contains out rup_wording);
    if not (rejected && contains out rup_wording) then show out

(* The text lane: the honest proof with every ROOT LEMMA deleted (their labels taken out
   of the end-of-run `del` too, so the file still parses and the checker has to judge a
   derivation). The lemmas are the block of [n_lemmas] lines after the comment
   [Encoding.emit_root_lemmas] writes. *)
let regular_no_lemmas_lane c ~proof ~opb ~n_lemmas =
  let lane = Printf.sprintf "%s/no-lemmas" c.c_tag in
  ran c "no-lemmas";
  let lines = Array.of_list (String.split_on_char '\n' (read_file proof)) in
  let start = ref (-1) in
  Array.iteri
    (fun i l -> if !start < 0 && contains l "root lemmas (D-0146)" then start := i + 1)
    lines;
  if !start < 0 then (
    incr checks;
    fail "%s: the proof carries no root-lemma block, so nothing was tested" lane)
  else
    let lemma i = i >= !start && i < !start + n_lemmas in
    let label l =
      match String.index_opt l ' ' with Some k -> String.sub l 0 k | None -> l
    in
    let gone = List.init n_lemmas (fun k -> label (String.trim lines.(!start + k))) in
    let strip_del l =
      if String.length l > 7 && String.sub l 0 7 = "del id " then
        let ids =
          List.filter
            (fun w -> w <> "" && not (List.mem w gone))
            (String.split_on_char ' ' (String.sub l 7 (String.length l - 7)))
        in
        if ids = [ ";" ] then "" else "del id " ^ String.concat " " ids
      else l
    in
    let kept =
      List.filteri (fun i _ -> not (lemma i)) (Array.to_list lines) |> List.map strip_del
    in
    let pbp = proof ^ ".no-lemmas.pbp" in
    let oc = open_out pbp in
    output_string oc (String.concat "\n" kept);
    close_out oc;
    let v, out = check_proof { pbp; opb; fired = true } in
    let rejected = v = Rejected_on_derivation in
    check
      (Printf.sprintf
         "%s: with the %d backward chains deleted the proof is REFUSED -- a forward \
          death under a decision rests on them"
         lane n_lemmas)
      rejected;
    check
      (Printf.sprintf "%s: ... at the checker's RUP wording" lane)
      (contains out rup_wording);
    if not (rejected && contains out rup_wording) then show out

(* The text lane for member's derivation ahead: the honest proof with the `pol` just
   before the gap removal's line deleted, and with it every lemma that pol cites (a line
   stating `y <> 2` under a selector; b4's death line is cited too and stays, since it is
   an ordinary trace line), their labels taken out of the `del` lines so the file still
   parses. The line itself must then be refused at the RUP wording: the derivation ahead
   is load-bearing, which is the I-X10 obligation this family carries. *)
let member_no_ahead_lane c ~proof ~opb =
  let lane = Printf.sprintf "%s/no-ahead" c.c_tag in
  ran c "no-ahead";
  let lines = Array.of_list (String.split_on_char '\n' (read_file proof)) in
  let label l =
    match String.index_opt l ' ' with Some k -> String.sub l 0 k | None -> l
  in
  let body l =
    let l = String.trim l in
    if String.length l > 0 && l.[0] = '@' then
      match String.index_opt l ' ' with
      | Some k -> String.sub l (k + 1) (String.length l - k - 1)
      | None -> l
    else l
  in
  let at = ref (-1) in
  Array.iteri (fun i l -> if !at < 0 && body l = member_gap_line then at := i) lines;
  let pol = ref (-1) in
  if !at > 0 then (
    let j = ref (!at - 1) in
    while
      !j >= 0 && (String.trim lines.(!j) = "" || (String.trim lines.(!j)).[0] = '%')
    do
      decr j
    done;
    if
      !j >= 0
      && String.length (body lines.(!j)) > 4
      && String.sub (body lines.(!j)) 0 4 = "pol "
    then pol := !j);
  if !pol < 0 then (
    incr checks;
    fail
      "%s: the gap removal's line or the pol ahead of it is not in the proof, so nothing \
       was tested"
      lane)
  else
    let cited =
      List.filter
        (fun w -> String.length w > 1 && w.[0] = '@')
        (String.split_on_char ' ' (body lines.(!pol)))
    in
    let lemma i =
      List.mem (label (String.trim lines.(i))) cited
      && contains lines.(i) "~y_ge_2 +1 y_ge_3"
    in
    let gone =
      label (String.trim lines.(!pol))
      :: List.filter_map
           (fun i -> if lemma i then Some (label (String.trim lines.(i))) else None)
           (List.init (Array.length lines) Fun.id)
    in
    let strip_del l =
      if String.length l > 7 && String.sub l 0 7 = "del id " then
        let ids =
          List.filter
            (fun w -> w <> "" && not (List.mem w gone))
            (String.split_on_char ' ' (String.sub l 7 (String.length l - 7)))
        in
        if ids = [ ";" ] then "" else "del id " ^ String.concat " " ids
      else l
    in
    let kept =
      List.filteri (fun i _ -> i <> !pol && not (lemma i)) (Array.to_list lines)
      |> List.map strip_del
    in
    check
      (Printf.sprintf "%s: the pol cites %d lemma(s) stating y <> 2 under a selector" lane
         (List.length gone - 1))
      (List.length gone - 1 >= 3);
    let pbp = proof ^ ".no-ahead.pbp" in
    let oc = open_out pbp in
    output_string oc (String.concat "\n" kept);
    close_out oc;
    let v, out = check_proof { pbp; opb; fired = true } in
    let rejected = v = Rejected_on_derivation in
    check
      (Printf.sprintf
         "%s: with the derivation ahead deleted the proof is REFUSED -- the gap removal \
          rests on it"
         lane)
      rejected;
    check
      (Printf.sprintf "%s: ... at the checker's RUP wording" lane)
      (contains out rup_wording);
    if not (rejected && contains out rup_wording) then show out

(* M7-T34 (D-0170): member over big-M rows. [member_chase_src] is
   test/models/member_chase_sat.fzn: indomain_max on w1 w2 w3 punches 1, 3, 5 out of y, so
   b1 dies across the holes of x1 {1,3,5} and y {2,4,6} (the CHASE), and b2's set selector
   carries y's hole 3 onto x2 (a HOLE TRANSFER); the pigeonhole p1 p2 p3 then fails the
   branch, so both lines are on the page, each behind its derivation ahead. SATISFIABLE,
   so the database is never contradictory where these lines are checked (CLAUDE.md, the
   rup vacuity trap). *)
let member_chase_src =
  String.concat ""
    [
      "var {1,3,5}: x1 :: output_var;\nvar 1..6: x2 :: output_var;\n";
      "var 1..6: y :: output_var;\n";
      "var {0,1}: w1;\nvar {0,3}: w2;\nvar {0,5}: w3;\n";
      "var 1..2: p1;\nvar 1..2: p2;\nvar 1..3: p3;\nvar bool: b1;\nvar bool: b2;\n";
      "constraint baguette_member([x1, x2], y, [b1, b2]);\n";
      "constraint int_ne(y, w1);\nconstraint int_ne(y, w2);\nconstraint int_ne(y, w3);\n";
      "constraint int_ne(p1, p2);\n\
       constraint int_ne(p1, p3);\n\
       constraint int_ne(p2, p3);\n";
      "constraint int_lin_le([1, 1], [p3, w3], 7);\n";
      "solve :: int_search([w1, w2, w3, p1, p2, p3, x2, y, x1], input_order, \
       indomain_max, complete) satisfy;\n";
    ]

(* M18-coverage-T9 step 2 (D-0269): test/models/gapline_element_sat.fzn and
   gapline_table_sat.fzn, verbatim but for the comments. In each, a bulk entry removes the
   run 3..8 of c (x) and writes ONE line for it; a second element (table) reads that run,
   and a decision then fails, so the trace is written under a decision over a
   satisfiable model. *)
let gapline_element_src =
  String.concat ""
    [
      "var 1..4: i :: output_var;\nvar 1..10: c :: output_var;\n";
      "var 1..5: r :: output_var;\nvar 0..1: d :: output_var;\n";
      "constraint array_int_element(i, [1, 2, 9, 10], c);\n";
      "constraint array_int_element(c, [1, 1, 3, 3, 3, 3, 3, 3, 5, 5], r);\n";
      "constraint int_lin_le([1, 10], [r, d], 14);\n";
      "constraint int_lin_le([-1, 10], [r, d], 8);\n";
      "solve :: int_search([d, i], input_order, indomain_max, complete) satisfy;\n";
    ]

let gapline_table_src =
  String.concat ""
    [
      "predicate baguette_table(array [int] of var int: x,array [int] of int: t,array \
       [int] of var bool: s);\n";
      "var 1..10: x :: output_var;\nvar 1..3: y :: output_var;\n";
      "var 1..5: z :: output_var;\n";
      "array [1..4] of var bool: s :: output_array([1..4]);\n";
      "array [1..7] of var bool: u :: output_array([1..7]);\n";
      "constraint baguette_table([x, y], [1, 1, 2, 2, 9, 3, 10, 1], s);\n";
      "constraint baguette_table([x, z], [1, 1, 2, 1, 3, 3, 5, 3, 8, 3, 9, 5, 10, 5], u);\n";
      "var 0..1: d :: output_var;\n";
      "constraint int_lin_le([1, 10], [z, d], 14);\n";
      "constraint int_lin_le([-1, 10], [z, d], 8);\n";
      "solve :: int_search([d, x], input_order, indomain_max, complete) satisfy;\n";
    ]

(* M18-coverage-T9 (D-0270): test/models/ladder_mixed_sat.fzn, verbatim but for the
   comments. k and m are on bits, x1..x3 on the order encoding (their all_different), and
   every row mixes them, so every bits-arm line is written on the LADDER RULE: a `pol` over
   the bits terms' atom lines, each order fact's bridge half and the row (a declared order
   term's rungs left in it), pinned by `ia`, the `pol` deleted. [ladder_line] is the root
   line over the wide order fact x2 >= 3, the first citation of B1'(x2, 3). *)
let ladder_mixed_src =
  String.concat ""
    [
      "var 0..30: k :: output_var;\nvar 0..30: m :: output_var;\n";
      "var 1..4: x1 :: output_var;\nvar 1..4: x2 :: output_var;\n";
      "var 1..4: x3 :: output_var;\n";
      "constraint int_lin_le([-1, 3], [k, x1], -1);\n";
      "constraint int_lin_le([1, 1, 1], [k, m, x2], 21);\n";
      "constraint int_lin_le([-1, 3], [m, x3], -5);\n";
      "constraint int_lin_le([-1], [x2], -3);\n";
      "constraint all_different_int([x1, x2, x3]);\n";
      "solve :: int_search([x1, x2, x3, k, m], input_order, indomain_max, complete) \
       satisfy;\n";
    ]

let ladder_line = "+1 ~k_ge_11 +1 ~m_ge_8 +1 ~x2_ge_3 >= 1"

(* The bridge half B1'(x2, 3) the same model mints at its first citation (D-0270), and
   the wording of the `ia` that refuses a pin its hint does not imply. *)
let ladder_bridge = "rup +1 x2_ge_2 +1 x2_ge_3 +1 x2_ge_4 +2 ~x2_ge_3 >= 2 ;"

let ia_wording =
  "Expected constraint is not syntactically implied by the constraint at the hint."

(* b1's death across the holes, and x2 <> 3 from y's hole under b2. Pinned verbatim. *)
let member_chase_line = "rup +1 ~b1_ge_1 +1 ~y_ge_2 +1 ~w2_ge_3 +1 ~w3_ge_5 >= 1 ;"

let member_transfer_line =
  "rup +1 ~x2_ge_3 +1 x2_ge_4 +1 ~y_ge_2 +1 ~w2_ge_3 +1 ~w3_ge_5 >= 1 ;"

(* The text lane for one THRESHOLD LEMMA: in the honest proof, find the `pol` written
   ahead of [line], delete it and the [nth] lemma it weakens back out (a cited id followed
   by bare literal axioms), their labels taken out of the `del` lines. The FIRST
   occurrence of [line] -- the copy the derivation cites, written right after the
   lemmas -- must then be refused at the RUP wording: that lemma is load-bearing, which
   is what writing it ahead claims. *)
let member_lemma_lane c ~proof ~opb ~line ~nth name =
  let lane = Printf.sprintf "%s/%s" c.c_tag name in
  ran c name;
  let lines = Array.of_list (String.split_on_char '\n' (read_file proof)) in
  let label l =
    match String.index_opt l ' ' with Some k -> String.sub l 0 k | None -> l
  in
  let body l =
    let l = String.trim l in
    if String.length l > 0 && l.[0] = '@' then
      match String.index_opt l ' ' with
      | Some k -> String.sub l (k + 1) (String.length l - k - 1)
      | None -> l
    else l
  in
  let is_pol l = String.length (body l) > 4 && String.sub (body l) 0 4 = "pol " in
  let pol = ref (-1) in
  Array.iteri
    (fun i l ->
      if !pol < 0 && is_pol l then (
        let j = ref (i + 1) in
        while
          !j < Array.length lines
          && (String.trim lines.(!j) = "" || (String.trim lines.(!j)).[0] = '%')
        do
          incr j
        done;
        if !j < Array.length lines && body lines.(!j) = line then pol := i))
    lines;
  let weakened =
    if !pol < 0 then []
    else
      let toks =
        List.filter (fun w -> w <> "") (String.split_on_char ' ' (body lines.(!pol)))
      in
      let is_lit w =
        w <> ""
        && w.[0] <> '@'
        && w <> "+" && w <> "*" && w <> "d" && w <> ";"
        && not (w.[0] >= '0' && w.[0] <= '9')
      in
      (* A lemma is cited and then weakened by axioms: `@cN lit ...` for the first
         operand, `@cN + lit ...` for every later one (the running sum is added first). A
         scaled operand (`@cN k *`, the line or the OR row) is not one. *)
      let rec go acc = function
        | a :: b :: rest when String.length a > 1 && a.[0] = '@' && is_lit b ->
            go (a :: acc) (b :: rest)
        | a :: "+" :: b :: rest when String.length a > 1 && a.[0] = '@' && is_lit b ->
            go (a :: acc) (b :: rest)
        | _ :: rest -> go acc rest
        | [] -> List.rev acc
      in
      go [] (List.tl toks)
  in
  match List.nth_opt weakened nth with
  | None ->
      incr checks;
      fail "%s: no pol ahead of the line, or fewer than %d lemma(s) in it: nothing tested"
        lane (nth + 1)
  | Some gone_lemma ->
      let gone = [ label (String.trim lines.(!pol)); gone_lemma ] in
      let strip_del l =
        if String.length l > 7 && String.sub l 0 7 = "del id " then
          let ids =
            List.filter
              (fun w -> w <> "" && not (List.mem w gone))
              (String.split_on_char ' ' (String.sub l 7 (String.length l - 7)))
          in
          if ids = [ ";" ] then "" else "del id " ^ String.concat " " ids
        else l
      in
      let kept =
        List.filter
          (fun l -> not (List.mem (label (String.trim l)) gone))
          (Array.to_list lines)
        |> List.map strip_del
      in
      let pbp = proof ^ "." ^ name ^ ".pbp" in
      let oc = open_out pbp in
      output_string oc (String.concat "\n" kept);
      close_out oc;
      let v, out = check_proof { pbp; opb; fired = true } in
      let at =
        let key = "pbp:" in
        match String.index_opt out ':' with
        | None -> None
        | Some _ -> (
            let n = String.length out and k = String.length key in
            let rec find i =
              if i + k > n then None
              else if String.sub out i k = key then Some (i + k)
              else find (i + 1)
            in
            match find 0 with
            | None -> None
            | Some i ->
                let j = ref i in
                while !j < n && out.[!j] >= '0' && out.[!j] <= '9' do
                  incr j
                done;
                int_of_string_opt (String.sub out i (!j - i)))
      in
      let refused_line =
        match at with
        | Some n when n >= 1 && n <= List.length kept -> body (List.nth kept (n - 1))
        | _ -> ""
      in
      check
        (Printf.sprintf
           "%s: with lemma %s and the pol deleted, the proof is REFUSED at the RUP \
            wording"
           lane gone_lemma)
        (v = Rejected_on_derivation && contains out rup_wording);
      check
        (Printf.sprintf
           "%s: ... and the line refused is the one the lemma was written for" lane)
        (refused_line = line);
      if not (v = Rejected_on_derivation && refused_line = line) then show out

let run () =
  (* Without the script nothing below can check anything, and a run that quietly
     reports "waiting" lanes would read as if the harness had merely found nothing to
     do. Say it once, loudly, and stop. *)
  if script = None then
    fail
      "scripts/mutate_proof.sh was not found from the cwd, the executable path or \
       $BAGUETTE_ROOT, so NOT ONE mutation lane ran. This is not a pass. Set \
       BAGUETTE_ROOT to the checkout when building into a --build-dir outside it."
  else
    let dir = tmpdir () in
    let knob = Writer.Mutation.make in
    (* Where the emitter knobs aim. A site is a substring of the [~origin] the rule
       emission already carries, so a lane NAMES the derivation it corrupts instead of
       hunting for it in the text. The chain site names the claim literal outright: if
       the search stops deriving `~b_ge_2` under a decision, the knob does not fire and
       the lane FAILS saying so, rather than sliding onto a root-level line where
       dropping a reason literal changes nothing the checker can see (trap 3). The
       "combine" site -- Justify.emit_combine's origin, D-0013's weaken-divide-add -- is
       gone from this file with D-0131: no instance built here writes one any more. *)
    let site_branch_trace = "branch_trace" in
    let site_chain_branch_claim = "trace: ~b_ge_2" in

    (* -- the ROOT lanes, on the margin-one instance --------------------------- *)
    (* M1-T38. The lanes were on [root_unsat] until D-0030 showed that one of its model
       rows refutes the model by itself, so nothing above it can be load-bearing. They
       are on [triple_unsat] now, and BEFORE they run, the procedure that says so is
       shown finding that defect on root_unsat and not finding it here. An instance
       that has not been certified is one nobody has checked can fail.

       M8-bits-encoding-T5 (D-0131). These two instances carried the `pol` lanes --
       pol-coeff, pol-cite, perturb-coefficient, swap-citation, truncate-derivation --
       because a root refutation by [int_lin_le] used to be one D-0013 `pol` per cited
       pruning and one closing it. It is not any more: the root closes as its own trace
       (one `rup` per root pruning, D-0018 with no decision to negate) and the empty
       clause `rup >= 1`, and no `pol` is written for a row with no bits term. The five
       lanes have NO SITE here and are retired from these instances rather than left to
       fail "found no site" on every run; the knobs they exercised keep their targets
       where a `pol` is still written (a counting family's derivation in test_prop.ml and
       test_endtoend.ml, a learned PB row in test_justify.ml's M2-L5 (c)). What replaces
       them is the lane the new shape needs, [blank_trace_lane]: blank every trace line
       and the conflict line, keep the close, and the checker must refuse it -- at the
       RUP wording. `drop-line` stays, as the grammar lane it always was: the step it
       deletes is now the close itself, whose label the conclusion names. *)
    certification_finds_root_unsat ~dir;
    no_single_row_refutes ~dir ~name:"triple_unsat" triple_unsat;
    let b, outcome = solve_to_proof ~dir ~name:"triple_unsat" triple_unsat in
    check "triple_unsat: the solver refutes it (the instance is what we think it is)"
      (outcome = Search.Unsat);
    let build_triple ~name ~mutation =
      fst (solve_to_proof ~mutation ~dir ~name triple_unsat)
    in
    gated ~tag:"triple_unsat"
      ~control:(fun () -> control_holds ~tag:"triple_unsat" ~proof:b.pbp)
      ~declares:[ "drop-line"; "blank-trace" ]
      (fun c ->
        mutation_lane c ~proof:b.pbp ~expect:(`Unevaluated drop_line_is_a_grammar_lane)
          "drop-line";
        blank_trace_lane c ~proof:b.pbp ~opb:b.opb ~taut:"x_ge_1");

    (* -- the same lanes on the wider D-0015 derivation ------------------------ *)
    let b, outcome = solve_to_proof ~dir ~name:"lin_unsat" lin_unsat in
    check "lin_unsat: the solver refutes it (the instance is what we think it is)"
      (outcome = Search.Unsat);
    (* lin_unsat's known slack -- a refutation closing at `0 >= 2`, one unit wider than
       it needs to be ([known_slack_lin_unsat_pol_coeff]) -- was a property of the `pol`
       D-0131 retired; the record stays as the measurement it was. *)
    gated ~tag:"lin_unsat"
      ~control:(fun () -> control_holds ~tag:"lin_unsat" ~proof:b.pbp)
      ~declares:[ "drop-line"; "blank-trace" ]
      (fun c ->
        mutation_lane c ~proof:b.pbp ~expect:(`Unevaluated drop_line_is_a_grammar_lane)
          "drop-line";
        blank_trace_lane c ~proof:b.pbp ~opb:b.opb ~taut:"x_ge_1");

    (* -- the clause lanes, on a fact that arrives under a decision ------------ *)
    let b = branch_trace ~dir () in
    let build_branch ~name ~mutation = branch_trace ~mutation ~name ~dir () in
    gated ~tag:"branch_trace"
      ~control:(fun () -> control_holds ~tag:"branch_trace" ~proof:b.pbp)
      ~declares:[ "rup-drop-lit"; "rhs-const"; "drop-literal"; "strengthen-rhs" ]
      (fun c ->
        mutation_lane c ~proof:b.pbp ~expect:`Rejects "rup-drop-lit";
        mutation_lane c ~proof:b.pbp ~expect:`Rejects "rhs-const";
        emitter_lane c ~build:build_branch ~expect:`Rejects
          ~knob:(knob ~site:site_branch_trace Writer.Mutation.Drop_literal)
          "drop-literal";
        emitter_lane c ~build:build_branch ~expect:`Rejects
          ~knob:(knob ~site:site_branch_trace Writer.Mutation.Strengthen_rhs)
          "strengthen-rhs");

    (* -- the real branch proof (D-0018 / M1-T13) ------------------------------ *)
    let b, outcome = solve_to_proof ~dir ~name:"chain" chain in
    check "chain: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    (* "A decision level was opened" is spelled `# 1` in a 2.0 proof and `% level 1` in
       a 3.0 one, which has no set-level rule at all (D-0024). Looking only for `# 1`
       would make this check vacuously FALSE under 3.0 -- the mirror of the hazard
       PROOF-FORMAT section 5 warns about, and a test that stops testing is worse than
       one that fails. Accept either marker. *)
    let branched =
      let s = read_file b.pbp in
      let opens_a_level l =
        let starts p =
          String.length l >= String.length p && String.sub l 0 (String.length p) = p
        in
        starts "# 1" || starts "% level 1"
      in
      String.length s > 0 && List.exists opens_a_level (String.split_on_char '\n' s)
    in
    check "chain: the search really branched, so its proof is a branch-level one (D-0018)"
      branched;
    let build_chain ~name ~mutation = fst (solve_to_proof ~mutation ~dir ~name chain) in
    gated ~tag:"chain"
      ~control:(fun () -> control_holds ~tag:"chain" ~proof:b.pbp)
      ~declares:[ "rup-drop-lit"; "rhs-const"; "drop-literal"; "strengthen-rhs" ]
      (fun c ->
        mutation_lane c ~proof:b.pbp ~expect:`Rejects "rup-drop-lit";
        mutation_lane c ~proof:b.pbp ~expect:`Rejects "rhs-const";
        emitter_lane c ~build:build_chain ~expect:`Rejects
          ~knob:(knob ~site:site_chain_branch_claim Writer.Mutation.Drop_literal)
          "drop-literal";
        emitter_lane c ~build:build_chain ~expect:`Rejects
          ~knob:(knob ~site:site_chain_branch_claim Writer.Mutation.Strengthen_rhs)
          "strengthen-rhs");

    (* -- M8-bits-encoding-T2: the bits arm's lines (D-0130 section 11, D-0132) ------
       The same `2x + 2y = 7` as test/models/bits_search_unsat.fzn: x, y in 0..6 on 3
       bits, refuted only under decisions, so every bits-arm `pol` is written under a
       decision over a database that is not yet contradictory (D-0053/D-0066), every
       atom's `red` pair is minted under a decision (D-0127's caveat), and the sparse
       chain is walked by the nogoods. The five emitter knobs each corrupt one of the new
       shapes and the checker must refuse ON THE DERIVATION, which for the `ia`-pinned
       lines is "Expected constraint is not syntactically implied by the constraint at
       the hint." and for the pair is the proofgoal wording -- both judgements, neither
       a parse error (the banner check and [Rejected_unevaluated] guard the rest). *)
    let bits_search =
      {
        vars = [| ("x", 0, 6); ("y", 0, 6) |];
        rows = [ ([ (2, 0); (2, 1) ], 7); ([ (-2, 0); (-2, 1) ], -7) ];
      }
    in
    let b, outcome = solve_to_proof ~bits:true ~dir ~name:"bits_search" bits_search in
    check "bits_search: the solver refutes it (the instance is what we think it is)"
      (outcome = Search.Unsat);
    check "bits_search: the proof mints atoms (a red pair is on the page)"
      (contains (read_file b.pbp) " red ");
    let build_bits ~name ~mutation =
      fst (solve_to_proof ~mutation ~bits:true ~dir ~name bits_search)
    in
    gated ~tag:"bits_search"
      ~control:(fun () -> control_holds ~tag:"bits_search" ~proof:b.pbp)
      ~declares:[ "pol-coeff"; "pol-cite"; "truncate"; "link-cite" ]
      (fun c ->
        (* the division or a bridge's multiplier perturbed in a bits-arm pol *)
        emitter_lane c ~build:build_bits ~expect:`Rejects
          ~knob:(knob ~site:"bits trace" Writer.Mutation.Perturb_coefficient)
          "pol-coeff";
        (* B2 cited where B1 belongs (or the row for a bridge): a different live id *)
        emitter_lane c ~build:build_bits ~expect:`Rejects
          ~knob:(knob ~site:"bits trace" Writer.Mutation.Swap_citation)
          "pol-cite";
        (* the derivation thrown away, the label kept: the ia must refuse *)
        emitter_lane c ~build:build_bits ~expect:`Rejects
          ~knob:(knob ~site:"bits trace" Writer.Mutation.Truncate_derivation)
          "truncate";
        (* a sparse-chain link citing the wrong definition *)
        emitter_lane c ~build:build_bits ~expect:`Rejects
          ~knob:(knob ~site:"link " Writer.Mutation.Swap_citation)
          "link-cite");

    (* The pair's lane needs an atom whose value the rows do NOT decide (D-0127's caveat,
       D-0132 section 1's vacuity): on bits_search above, `2x + 2y = 7` refutes `x = 0`
       by unit propagation alone, so a strengthened B1's goal (`X' >= 1` under its own
       witness) is autoproven from the rows and the corruption is ACCEPTED -- measured
       before this instance was written. Here x + y in 3..9 over 0..6 leaves x = 0
       feasible; the search decides `x <= 0` first, minting x_ge_1's pair before the
       level opens, and finds x = 0, y = 3 with no failed branch. The strengthened B1 is
       judged at its own line: refused at the proofgoal wording, over a satisfiable
       database that does not decide the atom. *)
    let bits_sat =
      {
        vars = [| ("x", 0, 6); ("y", 0, 6) |];
        rows = [ ([ (-1, 0); (-1, 1) ], -3); ([ (1, 0); (1, 1) ], 9) ];
      }
    in
    let b, outcome = solve_to_proof ~bits:true ~dir ~name:"bits_sat" bits_sat in
    check "bits_sat: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    check "bits_sat: a decision minted an atom (a red pair is on the page)"
      (contains (read_file b.pbp) " red ");
    let build_bits_sat ~name ~mutation =
      fst (solve_to_proof ~mutation ~bits:true ~dir ~name bits_sat)
    in
    gated ~tag:"bits_sat"
      ~control:(fun () -> control_holds ~tag:"bits_sat" ~proof:b.pbp)
      ~declares:[ "atom-rhs" ]
      (fun c ->
        (* the pair's degree raised by one: B1's goal under its own witness fails *)
        emitter_lane c ~build:build_bits_sat ~expect:`Rejects
          ~knob:(knob ~site:"atom " Writer.Mutation.Strengthen_rhs)
          "atom-rhs");

    (* -- M8-bits-encoding-T3: maxmin's SELECTOR shape (D-0134) ---------------------
       test/models/bits_maxmin_sat.fzn (inlined) compiled at `--bits-above 0`: m = max(a, b, c)
       over bits, SATISFIABLE, with Maxmin conflicts under decisions -- each a `pol`
       resolving the three selector rows with the clause over the selectors, pinned by
       `ia` (Explanation.Resolve). The knobs aim at "[resolve]", the origin only that
       shape carries. pol-cite swaps the first citation, the first part's SELECTOR ROW,
       for another live id; truncate keeps the label and throws the derivation away;
       drop-literal pins a clause one literal short. Each is refused at the `ia`
       wording, a judgement on the derivation. *)
    let mm_src =
      {|
var 0..9: m :: output_var;
var 0..9: a :: output_var;
var 0..9: b :: output_var;
var 0..5: c :: output_var;
constraint array_int_maximum(m, [a, b, c]);
constraint int_lin_le([-1], [m], -6);
constraint int_le(b, a);
constraint int_lin_le([1, 1, 1], [a, b, c], 9);
solve :: int_search([a, b, c, m], input_order, indomain_min, complete) satisfy;
|}
    in
    let solve_bits_src src ?mutation ~name () =
      let saved = !Encoding.bits_above in
      Encoding.bits_above := Some 0;
      Fun.protect
        ~finally:(fun () -> Encoding.bits_above := saved)
        (fun () ->
          let m = F.Builder.of_string ~file:name src in
          let c = Compile.compile m in
          let opb = Filename.concat dir (name ^ ".opb")
          and pbp = Filename.concat dir (name ^ ".pbp") in
          let oc = open_out opb in
          Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] c.Compile.encoding oc;
          close_out oc;
          let oc = open_out pbp in
          let writer =
            match mutation with
            | None -> Writer.create ~comments:false ~audit:true oc
            | Some mutation ->
                Writer.create_mutated ~comments:false ~audit:true ~mutation oc
          in
          Encoding.start_proof c.Compile.encoding writer;
          let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
          let outcome =
            Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
              ~check:(fun _ -> true)
              ?order:c.Compile.order ()
          in
          close_out oc;
          ({ pbp; opb; fired = Writer.mutation_fired writer }, outcome))
    in
    let b, outcome = solve_bits_src mm_src ~name:"bits_maxmin" () in
    check "bits_maxmin: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    check "bits_maxmin: the selector shape is on the page (a choice group in the .opb)"
      (contains (read_file b.opb) "_mx0_ge_1");
    let build_mm ~name ~mutation = fst (solve_bits_src mm_src ~mutation ~name ()) in
    gated ~tag:"bits_maxmin"
      ~control:(fun () -> control_holds ~tag:"bits_maxmin" ~proof:b.pbp)
      ~declares:[ "pol-cite"; "truncate"; "drop-literal" ]
      (fun c ->
        emitter_lane c ~build:build_mm ~expect:`Rejects
          ~knob:(knob ~site:"[resolve]" Writer.Mutation.Swap_citation)
          "pol-cite";
        emitter_lane c ~build:build_mm ~expect:`Rejects
          ~knob:(knob ~site:"[resolve]" Writer.Mutation.Truncate_derivation)
          "truncate";
        emitter_lane c ~build:build_mm ~expect:`Rejects
          ~knob:(knob ~site:"[resolve]" Writer.Mutation.Drop_literal)
          "drop-literal");

    (* -- M8-bits-encoding-T3: int_ne / int_lin_ne over bits (D-0134 section 6) ------
       test/models/bits_ne_sat.fzn (inlined), SATISFIABLE, solved in the model's own
       search order as the CLI does: a hole punched in a bits domain at the root, a
       settle past it, and a disequality conflict with every term fixed under a decision. The first "[resolve]" line is the hole's two-half `pol`;
       each corruption is refused at the `ia`. *)
    let ne_src =
      {|
var 0..9: x :: output_var;
var 0..9: y :: output_var;
var 0..9: z :: output_var;
constraint int_lin_eq([1, 1], [x, y], 9);
constraint int_lin_ne([1, -1], [x, y], 1);
constraint int_lin_le([-1], [x], -4);
constraint int_lin_le([1], [x], 5);
constraint int_ne(z, 5);
constraint int_lin_le([1, -1], [z, x], 0);
solve :: int_search([z, x, y], input_order, indomain_max, complete) satisfy;
|}
    in
    let b, outcome = solve_bits_src ne_src ~name:"bits_ne" () in
    check "bits_ne: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    check "bits_ne: the disequalities are on bits (a `_ne` selector beside bits rows)"
      (contains (read_file b.opb) "_ne0_ge_1" && contains (read_file b.opb) "z_bit_0");
    let build_ne ~name ~mutation = fst (solve_bits_src ne_src ~mutation ~name ()) in
    gated ~tag:"bits_ne"
      ~control:(fun () -> control_holds ~tag:"bits_ne" ~proof:b.pbp)
      ~declares:[ "pol-cite"; "truncate"; "drop-literal" ]
      (fun c ->
        emitter_lane c ~build:build_ne ~expect:`Rejects
          ~knob:(knob ~site:"[resolve]" Writer.Mutation.Swap_citation)
          "pol-cite";
        emitter_lane c ~build:build_ne ~expect:`Rejects
          ~knob:(knob ~site:"[resolve]" Writer.Mutation.Truncate_derivation)
          "truncate";
        emitter_lane c ~build:build_ne ~expect:`Rejects
          ~knob:(knob ~site:"[resolve]" Writer.Mutation.Drop_literal)
          "drop-literal");

    (* -- M8-bits-encoding-T3 continuation: int_eq_reif / int_ne_reif over bits
       (D-0134 section 8) --------------------------------------------------------------
       test/models/bits_reif_eq_sat.fzn (inlined), SATISFIABLE, solved in its own search
       order, with one conflict (d \/ e) so that the trace reaches the page. The first
       "[resolve]" line is the interior hole x <> 2 that b = 0 and y = 2 make through
       b <-> (x = y): the guarded A/B pair, each half with the reifier as one more term,
       resolved on the selector and pinned by `ia` to a clause carrying the reifier's
       literal. Each corruption is refused at the `ia`. *)
    let reif_src =
      {|
var 0..9: x :: output_var;
var 0..9: y :: output_var;
var 0..9: z :: output_var;
var bool: b :: output_var;
var bool: e :: output_var;
var bool: d :: output_var;
constraint int_eq_reif(x, y, b);
constraint int_lin_le([1, -1], [x, y], 2);
constraint int_lin_le([-1], [y], -2);
constraint int_eq_reif(x, z, e);
constraint int_lin_eq([1], [z], 1);
constraint int_ne_reif(x, 4, d);
constraint bool_clause([d, e], []);
solve :: seq_search([int_search([b, y], input_order, indomain_min, complete), int_search([x], input_order, indomain_max, complete)]) satisfy;
|}
    in
    let b, outcome = solve_bits_src reif_src ~name:"bits_reif" () in
    check "bits_reif: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    check "bits_reif: the reified equalities are on bits (a guarded `_ne` row over bits)"
      (contains (read_file b.opb) "_ne0_ge_1" && contains (read_file b.opb) "x_bit_0");
    check "bits_reif: a derived line pins a clause naming the reifier b"
      (contains (read_file b.pbp) "b_ge_1");
    (* M8-bits-encoding-T3 continuation, step 4 (D-0134 section 12): ATOMS BEFORE
       CITATION. Every literal of a bits variable (x, y, z here) that a line names must
       have been minted by an earlier `red` pair -- the learned clause's literals
       included, which [Learned.introduce] writes without validating them itself because
       each came from a trace line or a decision (D-0132 section 2.6). Read off the
       honest proof, line by line, so a learned clause naming an atom nothing minted
       would be seen here and not only as a checker oddity. *)
    let atoms_before_citation text =
      let minted = Hashtbl.create 16 in
      let is_bits_atom tok =
        let tok =
          if String.length tok > 0 && tok.[0] = '~' then
            String.sub tok 1 (String.length tok - 1)
          else tok
        in
        if
          String.length tok > 5
          && (String.sub tok 0 5 = "x_ge_"
             || String.sub tok 0 5 = "y_ge_"
             || String.sub tok 0 5 = "z_ge_")
        then Some tok
        else None
      in
      List.for_all
        (fun line ->
          let toks = String.split_on_char ' ' line in
          if List.mem "red" toks then (
            (* the witness `: <atom> -> v` names the atom the pair defines *)
            let rec witness = function
              | ":" :: a :: "->" :: _ -> Hashtbl.replace minted a ()
              | _ :: rest -> witness rest
              | [] -> ()
            in
            witness toks;
            true)
          else
            List.for_all
              (fun tok ->
                match is_bits_atom tok with
                | Some a -> Hashtbl.mem minted a
                | None -> true)
              toks)
        (String.split_on_char '\n' text)
    in
    check "bits_reif: every bits atom a line names was minted by an earlier `red` pair"
      (atoms_before_citation (read_file b.pbp));
    let build_reif ~name ~mutation = fst (solve_bits_src reif_src ~mutation ~name ()) in
    gated ~tag:"bits_reif"
      ~control:(fun () -> control_holds ~tag:"bits_reif" ~proof:b.pbp)
      ~declares:[ "pol-cite"; "truncate"; "drop-literal"; "learned-rhs" ]
      (fun c ->
        (* The learned clause over x's atom, its degree raised to 2: the model's own
           solution (b = 0, y = 2, x = 3) makes exactly one of its literals true, so the
           strengthened clause is false on a solution and cannot be implied. *)
        emitter_lane c ~build:build_reif ~expect:`Rejects
          ~knob:(knob ~site:"1UIP learned clause" Writer.Mutation.Strengthen_rhs)
          "learned-rhs";
        emitter_lane c ~build:build_reif ~expect:`Rejects
          ~knob:(knob ~site:"[resolve]" Writer.Mutation.Swap_citation)
          "pol-cite";
        emitter_lane c ~build:build_reif ~expect:`Rejects
          ~knob:(knob ~site:"[resolve]" Writer.Mutation.Truncate_derivation)
          "truncate";
        emitter_lane c ~build:build_reif ~expect:`Rejects
          ~knob:(knob ~site:"[resolve]" Writer.Mutation.Drop_literal)
          "drop-literal");

    (* -- the harness's own guards -------------------------------------------- *)
    (* A mutation that rewrote nothing would make every lane green against the control's
       own proof. mutate_proof.sh calls that out rather than running veripb on an
       unchanged file; [Not_applicable] is the exit it uses, and it must not be 0. *)
    let r, out = run_lane ~proof:(branch_trace ~dir ()).pbp "pol-coeff" in
    check "harness: a mutation with no site reports not-applicable rather than passing"
      (r = Not_applicable);
    if r <> Not_applicable then show out;
    let r, out = run_lane ~proof:(branch_trace ~dir ()).pbp "no-such-mutation" in
    check "harness: an unknown mutation name is an error, not a pass"
      (match r with Broken 2 -> true | _ -> false);
    if match r with Broken 2 -> false | _ -> true then show out;

    (* The control is not a lane the caller may forget (M1-T26): mutate_proof.sh
       verifies the UNCORRUPTED proof inside every lane and refuses to report anything
       when that fails. Asserted by composing the two halves of the harness -- hand the
       script a proof the EMITTER has already corrupted, so the script's "honest" proof
       is not honest at all. It must report the control failure (exit 1), not a passing
       pol-cite lane. *)
    let already_corrupt =
      build_triple ~name:"control_guard"
        ~mutation:(knob ~site:"trace:" Writer.Mutation.Strengthen_rhs)
    in
    check "harness: the emitter really did corrupt the control-guard instance"
      already_corrupt.fired;
    let r, out = run_lane ~proof:already_corrupt.pbp "rhs-const" in
    check
      "harness: a lane on an instance whose honest proof does not verify FAILS on the \
       control, rather than reporting the corruption"
      (r = Slack && contains out "UNCORRUPTED");
    if not (r = Slack && contains out "UNCORRUPTED") then show out;
    discard_kept_files out;

    (* A knob whose site matches nothing must not fire -- and the proof it leaves is
       then HONEST, which is exactly why every emitter lane asserts [fired] before it
       believes the checker. *)
    let missed =
      build_triple ~name:"no_site"
        ~mutation:(knob ~site:"no-such-derivation" Writer.Mutation.Perturb_coefficient)
    in
    check "harness: an emitter knob whose site matches nothing does not fire"
      (not missed.fired);
    let v, out = check_proof missed in
    check
      "harness: ... and the proof it leaves is honest, so a lane that ignored [fired] \
       would read this acceptance as slack"
      (v = Accepted);
    if v <> Accepted then show out;

    (* The banner is the other half of that: a proof [create] wrote never carries it. *)
    check "harness: an unmutated proof carries no corruption banner"
      (not (contains (read_file b.pbp) corruption_banner));

    (* And the knob cannot fire in a normal run because nothing in the shipped code can
       ask it to. [Writer.create_mutated] is the only door, it reads no environment
       variable, and no module under lib/ or bin/ names it. Asserted rather than
       asserted-in-a-comment: the day a propagator reaches for it "temporarily", this
       goes red. The writer is excluded because it is the definition site. *)
    (match script with
    | None -> ()
    | Some sh ->
        let root = Filename.dirname (Filename.dirname sh) in
        let rc =
          Sys.command
            (Printf.sprintf
               "grep -rn create_mutated %s %s --include=*.ml 2>/dev/null | grep -v \
                writer[.]ml > /dev/null"
               (Filename.quote (Filename.concat root "lib"))
               (Filename.quote (Filename.concat root "bin")))
        in
        check
          "harness: nothing under lib/ or bin/ names Writer.create_mutated, so no normal \
           run can arm a knob"
          (rc <> 0));

    (* -- M7-T28: regular (D-0146) ----------------------------------------------------
       [regular_src] above. Three lanes, each refused at the RUP wording:
         lemma-rhs   one backward chain's degree raised: the lemma itself is checked,
                     so a wrong one is a refused line, not a stronger model;
         death-fact  the forward death of s2_4 under x1 <= 2 with its last tail literal
                     -- the decision fact, which the module puts last -- dropped;
         no-lemmas   every backward chain deleted: that same death has nothing left to
                     sweep x1 with, which is what the lemmas are for. *)
    let solve_reg ?mutation ~name () =
      let m = F.Builder.of_string ~file:name regular_src in
      let c = Compile.compile m in
      let opb = Filename.concat dir (name ^ ".opb")
      and pbp = Filename.concat dir (name ^ ".pbp") in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] c.Compile.encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer =
        match mutation with
        | None -> Writer.create ~comments:true ~audit:true oc
        | Some mutation -> Writer.create_mutated ~comments:false ~audit:true ~mutation oc
      in
      Encoding.start_proof c.Compile.encoding writer;
      let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
      let outcome =
        Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
          ~check:(fun _ -> true)
          ?order:c.Compile.order ()
      in
      close_out oc;
      ( { pbp; opb; fired = Writer.mutation_fired writer },
        outcome,
        Encoding.n_root_lemmas c.Compile.encoding )
    in
    let b, outcome, n_lemmas = solve_reg ~name:"regular" () in
    check "regular: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    check "regular: 48 backward chains, one per layer, state and symbol run"
      (n_lemmas = 48);
    let build_reg ~name ~mutation =
      let b, _, _ = solve_reg ~mutation ~name () in
      b
    in
    gated ~tag:"regular"
      ~control:(fun () -> control_holds ~tag:"regular" ~proof:b.pbp)
      ~declares:[ "lemma-rhs"; "death-fact"; "no-lemmas" ]
      (fun c ->
        regular_lane c ~build:build_reg
          ~knob:(knob ~site:"root lemma (D-0146)" Writer.Mutation.Strengthen_rhs)
          "lemma-rhs";
        regular_lane c ~build:build_reg
          ~knob:(knob ~site:"trace: ~s2_4_ge_1" Writer.Mutation.Drop_literal)
          "death-fact";
        regular_no_lemmas_lane c ~proof:b.pbp ~opb:b.opb ~n_lemmas);

    (* -- M7-T28: inverse (D-0151) ------------------------------------------------------
       [inverse_src] above. Two lanes, each refused at the RUP wording:
         channel-fact  the channel pruning g2 >= 2 under f1 <= 1 with its last tail
                       literal -- the fact excluding 2 from f1, which the module puts
                       last -- dropped: the channel row alone does not give it;
         lemma-rhs     one pairwise root lemma's degree raised: stage 2's rows are
                       derived and checked, so a wrong one is a refused line, not a
                       stronger model. *)
    let solve_inv ?mutation ~name () =
      let m = F.Builder.of_string ~file:name inverse_src in
      let c = Compile.compile m in
      let opb = Filename.concat dir (name ^ ".opb")
      and pbp = Filename.concat dir (name ^ ".pbp") in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] c.Compile.encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer =
        match mutation with
        | None -> Writer.create ~comments:true ~audit:true oc
        | Some mutation -> Writer.create_mutated ~comments:false ~audit:true ~mutation oc
      in
      Encoding.start_proof c.Compile.encoding writer;
      let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
      let outcome =
        Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
          ~check:(fun _ -> true)
          ?order:c.Compile.order ()
      in
      close_out oc;
      ( { pbp; opb; fired = Writer.mutation_fired writer },
        outcome,
        Encoding.n_root_lemmas c.Compile.encoding )
    in
    let b, outcome, n_lemmas = solve_inv ~name:"inverse" () in
    check "inverse: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    check
      (Printf.sprintf
         "inverse: 18 pairwise root lemmas, 3 pairs x 3 values over f and over g (%d)"
         n_lemmas)
      (n_lemmas = 18);
    let build_inv ~name ~mutation =
      let b, _, _ = solve_inv ~mutation ~name () in
      b
    in
    gated ~tag:"inverse"
      ~control:(fun () -> control_holds ~tag:"inverse" ~proof:b.pbp)
      ~declares:[ "channel-fact"; "lemma-rhs" ]
      (fun c ->
        regular_lane c ~build:build_inv
          ~knob:(knob ~site:"trace: g2_ge_2 from 1 fact" Writer.Mutation.Drop_literal)
          "channel-fact";
        regular_lane c ~build:build_inv
          ~knob:(knob ~site:"root lemma (D-0146)" Writer.Mutation.Strengthen_rhs)
          "lemma-rhs");

    (* -- M7-T28: member (D-0159) -------------------------------------------------------
       [member_src] above. Three lanes, each refused at the RUP wording:
         death-fact  the selector death of b4 under x4 >= 4 with its one tail literal
                     dropped: b4 /\ x4 = y is then possible;
         gap-lemma   x3's lemma of the derivation ahead with its last literal -- the
                     bound x3 >= 3 that excludes 2 -- dropped: x3 = 2 = y is possible;
         no-ahead    the derivation ahead deleted: the gap removal's own line, refused
                     alone (two holes, two case splits). *)
    let solve_mem ?mutation ~name () =
      let m = F.Builder.of_string ~file:name member_src in
      let c = Compile.compile m in
      let opb = Filename.concat dir (name ^ ".opb")
      and pbp = Filename.concat dir (name ^ ".pbp") in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] c.Compile.encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer =
        match mutation with
        | None -> Writer.create ~comments:true ~audit:true oc
        | Some mutation -> Writer.create_mutated ~comments:false ~audit:true ~mutation oc
      in
      Encoding.start_proof c.Compile.encoding writer;
      let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
      let outcome =
        Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
          ~check:(fun _ -> true)
          ?order:c.Compile.order ()
      in
      close_out oc;
      ({ pbp; opb; fired = Writer.mutation_fired writer }, outcome)
    in
    let b, outcome = solve_mem ~name:"member" () in
    check "member: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    let build_mem ~name ~mutation = fst (solve_mem ~mutation ~name ()) in
    gated ~tag:"member"
      ~control:(fun () -> control_holds ~tag:"member" ~proof:b.pbp)
      ~declares:[ "death-fact"; "gap-lemma"; "no-ahead" ]
      (fun c ->
        regular_lane c ~build:build_mem
          ~knob:(knob ~site:"trace: ~b4_ge_1" Writer.Mutation.Drop_literal)
          "death-fact";
        regular_lane c ~build:build_mem
          ~knob:(knob ~site:"clause(~b3_ge_1 ~y_ge_2 y_ge_3" Writer.Mutation.Drop_literal)
          "gap-lemma";
        member_no_ahead_lane c ~proof:b.pbp ~opb:b.opb);

    (* -- M18-coverage-T1: table (D-0206) ---------------------------------------------
       [table_src] above. Three lanes, each one trace line's tail fact dropped and
       refused at the RUP wording:
         kill-fact     s2's death under x1 <= 1 (K): s2 /\ x = (2, 3) is then possible;
         set-fact      s1 := 1 on the other tuples' tails (C): ~s1 is then possible;
         enforce-fact  x2 <= 1 from s1 (E): x2 = 3 is then possible. *)
    let solve_tab ?mutation ~name () =
      let m = F.Builder.of_string ~file:name table_src in
      let c = Compile.compile m in
      let opb = Filename.concat dir (name ^ ".opb")
      and pbp = Filename.concat dir (name ^ ".pbp") in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] c.Compile.encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer =
        match mutation with
        | None -> Writer.create ~comments:true ~audit:true oc
        | Some mutation -> Writer.create_mutated ~comments:false ~audit:true ~mutation oc
      in
      Encoding.start_proof c.Compile.encoding writer;
      let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
      let outcome =
        Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
          ~check:(fun _ -> true)
          ?order:c.Compile.order ()
      in
      close_out oc;
      ({ pbp; opb; fired = Writer.mutation_fired writer }, outcome)
    in
    let b, outcome = solve_tab ~name:"table" () in
    check "table: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    let build_tab ~name ~mutation = fst (solve_tab ~mutation ~name ()) in
    gated ~tag:"table"
      ~control:(fun () -> control_holds ~tag:"table" ~proof:b.pbp)
      ~declares:[ "kill-fact"; "set-fact"; "enforce-fact" ]
      (fun c ->
        regular_lane c ~build:build_tab
          ~knob:(knob ~site:"trace: ~s2_ge_1" Writer.Mutation.Drop_literal)
          "kill-fact";
        regular_lane c ~build:build_tab
          ~knob:(knob ~site:"trace: s1_ge_1" Writer.Mutation.Drop_literal)
          "set-fact";
        regular_lane c ~build:build_tab
          ~knob:(knob ~site:"trace: ~x2_ge_2" Writer.Mutation.Drop_literal)
          "enforce-fact");

    (* -- M18-coverage-T3: circuit (D-0217) -------------------------------------------
       [circuit_src] above. Three text lanes over the honest proof, each refused at the
       RUP wording:
         cut-truncated  the cut ahead of the prevent line keeps one GE row: the line,
                        which no unit propagation over the rows reaches, is refused;
         prevent-fact   the prevent line drops s7 = 5's last literal;
         position-fact  the position line drops the pinned p7 >= 7. *)
    let solve_circ ~name =
      let m = F.Builder.of_string ~file:name circuit_src in
      let c = Compile.compile m in
      let opb = Filename.concat dir (name ^ ".opb")
      and pbp = Filename.concat dir (name ^ ".pbp") in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] c.Compile.encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer = Writer.create ~comments:true ~audit:true oc in
      Encoding.start_proof c.Compile.encoding writer;
      let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
      let outcome =
        Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
          ~check:(fun _ -> true)
          ?order:c.Compile.order ()
      in
      close_out oc;
      ({ pbp; opb; fired = false }, outcome)
    in
    let b, outcome = solve_circ ~name:"circuit" in
    check "circuit: the solver finds a tour within the bound (the instance is SAT)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    gated ~tag:"circuit"
      ~control:(fun () -> control_holds ~tag:"circuit" ~proof:b.pbp)
      ~declares:[ "cut-truncated"; "prevent-fact"; "position-fact" ]
      (fun c ->
        circuit_text_lane c ~proof:b.pbp ~opb:b.opb ~target:circuit_prevent_line
          ~mutate:circuit_truncate_cut "cut-truncated";
        circuit_text_lane c ~proof:b.pbp ~opb:b.opb ~target:circuit_prevent_line
          ~mutate:circuit_drop_last "prevent-fact";
        circuit_text_lane c ~proof:b.pbp ~opb:b.opb ~target:circuit_position_line
          ~mutate:circuit_drop_last "position-fact");

    (* -- M18-coverage-T4: bin packing (D-0220) -------------------------------------------
       [bp_capa_src] and [bp_load_src] above. Two text lanes over the honest proofs, each
       refused at the RUP wording: the bin row's pruning line loses its last literal (a
       fact it rests on), so the claim is no longer implied by the row:
         capa-row-fact  item 3 out of bin 1 without item 2 in it;
         load-row-fact  l1 >= 11 without item 2 in bin 1. *)
    let solve_bp ~name src =
      let m = F.Builder.of_string ~file:name src in
      let c = Compile.compile m in
      let opb = Filename.concat dir (name ^ ".opb")
      and pbp = Filename.concat dir (name ^ ".pbp") in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] c.Compile.encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer = Writer.create ~comments:true ~audit:true oc in
      Encoding.start_proof c.Compile.encoding writer;
      let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
      let outcome =
        Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
          ~check:(fun _ -> true)
          ?order:c.Compile.order ()
      in
      close_out oc;
      ({ pbp; opb; fired = false }, outcome)
    in
    let bc, oc_ = solve_bp ~name:"binpack_capa" bp_capa_src in
    let bl, ol_ = solve_bp ~name:"binpack_load" bp_load_src in
    check "binpack: both instances are SAT"
      (match (oc_, ol_) with Search.Sat _, Search.Sat _ -> true | _ -> false);
    gated ~tag:"binpack"
      ~control:(fun () ->
        control_holds ~tag:"binpack" ~proof:bc.pbp
        && control_holds ~tag:"binpack" ~proof:bl.pbp)
      ~declares:[ "capa-row-fact"; "load-row-fact" ]
      (fun c ->
        circuit_text_lane c ~proof:bc.pbp ~opb:bc.opb ~target:bp_capa_line
          ~mutate:circuit_drop_last "capa-row-fact";
        circuit_text_lane c ~proof:bl.pbp ~opb:bl.opb ~target:bp_load_line
          ~mutate:circuit_drop_last "load-row-fact");

    (* -- M18-coverage-T2: diffn's relaxations (D-0213) ----------------------------------
       [diffn_lane_src] above. The relaxations are cumulative.ml's, so these lanes
       corrupt the FIRST derivation ahead of a time-table push (a `combine` over a
       y-projection capacity row, the ladder chains of the compulsory tasks and the
       target's bound) and require the push it was written for to be refused at the RUP
       wording:
         relax-truncate  the derivation cut to its first operand, the capacity row;
         relax-swap      one cited line replaced by another live one. *)
    let solve_diffn ?mutation ~name () =
      let m = F.Builder.of_string ~file:name diffn_lane_src in
      let c = Compile.compile m in
      let opb = Filename.concat dir (name ^ ".opb")
      and pbp = Filename.concat dir (name ^ ".pbp") in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] c.Compile.encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer =
        match mutation with
        | None -> Writer.create ~comments:true ~audit:true oc
        | Some mutation -> Writer.create_mutated ~comments:false ~audit:true ~mutation oc
      in
      Encoding.start_proof c.Compile.encoding writer;
      let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
      let outcome =
        Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
          ~check:(fun _ -> true)
          ?order:c.Compile.order ()
      in
      close_out oc;
      ({ pbp; opb; fired = Writer.mutation_fired writer }, outcome)
    in
    let b, outcome = solve_diffn ~name:"diffn" () in
    check "diffn: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    let build_diffn ~name ~mutation = fst (solve_diffn ~mutation ~name ()) in
    gated ~tag:"diffn"
      ~control:(fun () -> control_holds ~tag:"diffn" ~proof:b.pbp)
      ~declares:[ "relax-truncate"; "relax-swap" ]
      (fun c ->
        regular_lane c ~build:build_diffn
          ~knob:(knob ~site:"combine(" Writer.Mutation.Truncate_derivation)
          "relax-truncate";
        regular_lane c ~build:build_diffn
          ~knob:(knob ~site:"combine(" Writer.Mutation.Swap_citation)
          "relax-swap");

    (* -- M7-T34: member over big-M rows (D-0170) -----------------------------------------
       [member_chase_src] above. Three text lanes, each deleting ONE threshold lemma of a
       derivation ahead (and its pol) from the honest proof; the line it was written for
       must be refused at the RUP wording:
         chase-start  the chase's first lemma (R- at 3 under b1: x1 >= 3 -> y >= 3; the
                      chase runs from the top, where y's declared overlap with x1 ends
                      at 5, so its lemmas are the three owner switches 3, 4, 5);
         chase-last   its last (R- at 5: x1 >= 5 -> y >= 5);
         transfer     the hole transfer's one lemma (R- at 3 under b2). *)
    let solve_chase () =
      let name = "member_chase" in
      let m = F.Builder.of_string ~file:name member_chase_src in
      let c = Compile.compile m in
      let opb = Filename.concat dir (name ^ ".opb")
      and pbp = Filename.concat dir (name ^ ".pbp") in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] c.Compile.encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer = Writer.create ~comments:true ~audit:true oc in
      Encoding.start_proof c.Compile.encoding writer;
      let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
      let outcome =
        Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
          ~check:(fun _ -> true)
          ?order:c.Compile.order ()
      in
      close_out oc;
      ({ pbp; opb; fired = false }, outcome)
    in
    let b, outcome = solve_chase () in
    check "member chase: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    gated ~tag:"member-chase"
      ~control:(fun () -> control_holds ~tag:"member-chase" ~proof:b.pbp)
      ~declares:[ "chase-start"; "chase-last"; "transfer" ]
      (fun c ->
        member_lemma_lane c ~proof:b.pbp ~opb:b.opb ~line:member_chase_line ~nth:0
          "chase-start";
        member_lemma_lane c ~proof:b.pbp ~opb:b.opb ~line:member_chase_line ~nth:2
          "chase-last";
        member_lemma_lane c ~proof:b.pbp ~opb:b.opb ~line:member_transfer_line ~nth:0
          "transfer");

    (* -- M18-coverage-T9 step 2: the GAP line (D-0269) -------------------------------
       [gapline_element_src] and [gapline_table_src] are test/models/gapline_element_sat
       and gapline_table_sat: a bulk entry removes a run a..b of c (resp. x) and its line
       is ONE clause `~c_ge_a \/ c_ge_(b+1)`. Five corruptions of that line, each through
       scripts/mutate_proof.sh and the first three also here with the line pinned:
         gap-flip, gap-extend-lo, gap-extend-hi   a FALSE claim on a satisfiable model
                (c = a-1 and c = b+1 are values of solutions), so the gap line ITSELF must
                be refused, at its own line and at the RUP wording: the checker judges
                the gap's exact extent, over a database that is not contradictory;
         gap-shrink-lo, gap-shrink-hi   a WEAKER claim, accepted: measured slack. No later
                line needs the end value, because every later line pins c on both sides
                and the maker's rows (element's, table's DEF rows) refute any pin inside
                the run. main's per-value lines were not load-bearing either (D-0269:
                blanking all six per-value lines of this model on main verifies). *)
    let solve_src ~name src =
      let m = F.Builder.of_string ~file:name src in
      let c = Compile.compile m in
      let opb = Filename.concat dir (name ^ ".opb")
      and pbp = Filename.concat dir (name ^ ".pbp") in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] c.Compile.encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer = Writer.create ~audit:true oc in
      Encoding.start_proof c.Compile.encoding writer;
      let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
      let outcome =
        Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
          ~check:(fun _ -> true)
          ?order:c.Compile.order ()
      in
      close_out oc;
      ({ pbp; opb; fired = false }, outcome)
    in
    let gap_slack =
      "D-0269: a narrower gap is a weaker claim, and no later line of an element or \
       table proof rests on the end value (the maker's rows refute every pin a later \
       line puts inside the run; main's per-value lines were not load-bearing either)"
    in
    List.iter
      (fun (tag, src, gap_line) ->
        let b, outcome = solve_src ~name:tag src in
        check
          (Printf.sprintf "%s: the solver solves it (the instance is what we think it is)"
             tag)
          (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
        let lines = Array.of_list (String.split_on_char '\n' (read_file b.pbp)) in
        let at = ref (-1) in
        Array.iteri (fun i l -> if !at < 0 && contains l gap_line then at := i) lines;
        check
          (Printf.sprintf "%s: the proof holds the ONE gap line `%s`" tag gap_line)
          (!at >= 0);
        (* The same corruption as the script's, here with the refusal pinned to the gap
           line's own line number (1-based) and the RUP wording at full strength. *)
        let pinned c name rewrite =
          let lane = Printf.sprintf "%s/%s-pinned" c.c_tag name in
          ran c (name ^ "-pinned");
          if !at < 0 then fail "%s: no gap line, nothing tested" lane
          else
            let lines' = Array.copy lines in
            lines'.(!at) <- rewrite lines.(!at);
            let pbp = b.pbp ^ "." ^ name ^ ".pbp" in
            let oc = open_out pbp in
            output_string oc (String.concat "\n" (Array.to_list lines'));
            close_out oc;
            let v, out = check_proof { b with pbp } in
            let here = Printf.sprintf "%s:%d\n" pbp (!at + 1) in
            check
              (Printf.sprintf "%s: refused AT the gap line (%d), at the RUP wording" lane
                 (!at + 1))
              (v = Rejected_on_derivation && contains out here && contains out rup_wording);
            if not (v = Rejected_on_derivation && contains out here) then show out
        in
        let swap ~from ~into l =
          match String.split_on_char ' ' l with
          | ws -> String.concat " " (List.map (fun w -> if w = from then into else w) ws)
        in
        let lo, hi =
          match String.split_on_char ' ' gap_line with
          | _ :: lo :: _ :: hi :: _ -> (lo, hi)
          | _ -> ("?", "?")
        in
        let bump lit d =
          match String.rindex_opt lit '_' with
          | Some k ->
              String.sub lit 0 (k + 1)
              ^ string_of_int
                  (int_of_string (String.sub lit (k + 1) (String.length lit - k - 1)) + d)
          | None -> lit
        in
        gated ~tag
          ~control:(fun () -> control_holds ~tag ~proof:b.pbp)
          ~declares:
            [
              "gap-flip";
              "gap-extend-lo";
              "gap-extend-hi";
              "gap-shrink-lo";
              "gap-shrink-hi";
              "gap-flip-pinned";
              "gap-extend-lo-pinned";
              "gap-extend-hi-pinned";
            ]
          (fun c ->
            mutation_lane c ~proof:b.pbp ~expect:`Rejects "gap-flip";
            mutation_lane c ~proof:b.pbp ~expect:`Rejects "gap-extend-lo";
            mutation_lane c ~proof:b.pbp ~expect:`Rejects "gap-extend-hi";
            mutation_lane c ~proof:b.pbp ~expect:(`Known_slack gap_slack) "gap-shrink-lo";
            mutation_lane c ~proof:b.pbp ~expect:(`Known_slack gap_slack) "gap-shrink-hi";
            pinned c "gap-flip"
              (swap ~from:lo ~into:(String.sub lo 1 (String.length lo - 1)));
            pinned c "gap-extend-lo" (swap ~from:lo ~into:(bump lo (-1)));
            pinned c "gap-extend-hi" (swap ~from:hi ~into:(bump hi 1))))
      [
        ("gapline-element", gapline_element_src, "+1 ~c_ge_3 +1 c_ge_9 >= 1 ;");
        ("gapline-table", gapline_table_src, "+1 ~x_ge_3 +1 x_ge_9 >= 1 ;");
      ];

    (* -- M19-config-T13: a WRONG bulk removal under BAGUETTE_HOLE_LINES=lazy (D-0288) ---
       Under `lazy` a gap line is written only at its first citation, so a wrong gap is
       not refused at its own line unless something cites it. These lanes inject the bug
       a broken element would have: before the search, ONE bulk entry
       ([Store.remove_interior], element's store rule) removes c's run 4..6, which holds
       every value c takes in a solution with d = 1 or with c in 2..9, on an empty
       reason. Each model is SATISFIABLE and the proof must be REJECTED on the derivation
       under both values; the lane prints WHERE (measured, D-0288 section 4). Under `all`
       it is the gap line, written in turn. Under `lazy` it is element's root line for the
       index, `i <> 2` (`~i_ge_2 \/ i_ge_3`): a POINT pin, i = 2 -> c = 4 by element's
       rows, which only the wrong gap refutes, so the first line resting on the wrong
       removal is refused, one line after where `all` refuses:
         wrong-gap-bounds  c in 2..9: the answer becomes UNSAT;
         wrong-gap-index   i <> 1 and i <> 4: the same, through the index's bounds;
         wrong-gap-settle  d = 1 -> 4 <= c <= 6, d searched first: the answer is still
                SAT (d = 0), but the branch d = 1 fails and its trace rests on the gap. *)
    let wrong_gap_srcs =
      let head =
        "var 1..4: i :: output_var;\n\
         var 1..10: c :: output_var;\n\
         constraint array_int_element(i, [1, 4, 6, 10], c);\n"
      in
      [
        ( "wrong-gap-bounds",
          head
          ^ "constraint int_lin_le([-1], [c], -2);\n\
             constraint int_lin_le([1], [c], 9);\n\
             solve satisfy;\n",
          true );
        ( "wrong-gap-index",
          head
          ^ "constraint int_ne(i, 1);\n\
             constraint int_ne(i, 4);\n\
             solve :: int_search([i], input_order, indomain_min, complete) satisfy;\n",
          true );
        ( "wrong-gap-settle",
          head
          ^ "var 0..1: d :: output_var;\n\
             constraint int_lin_le([-1, 3], [c, d], -1);\n\
             constraint int_lin_le([1, 4], [c, d], 10);\n\
             solve :: int_search([d], input_order, indomain_max, complete) satisfy;\n",
          false );
      ]
    in
    let solve_injected ~name ~inject src =
      let m = F.Builder.of_string ~file:name src in
      let cc = Compile.compile m in
      let store = cc.Compile.store in
      (if inject then
         match Store.var_named store "c" with
         | None -> fail "%s: no variable c" name
         | Some v ->
             let j = Baguette_core.Explanation.model_row 1 in
             ignore
               (Store.remove_interior store v [| 4; 5; 6 |]
                  (Baguette_core.Reason.of_facts Baguette_core.Reason.none)
                  ~justify:(fun _ -> j)
                 : Store.outcome));
      let opb = Filename.concat dir (name ^ ".opb")
      and pbp = Filename.concat dir (name ^ ".pbp") in
      let oc = open_out opb in
      Encoding.write_opb ~comments:[ "test_mutation: " ^ name ] cc.Compile.encoding oc;
      close_out oc;
      let oc = open_out pbp in
      let writer = Writer.create ~audit:true oc in
      Encoding.start_proof cc.Compile.encoding writer;
      let ctx = Justify.create ~writer ~encoding:cc.Compile.encoding in
      let outcome =
        Search.solve ~engine:cc.Compile.engine ~store ~ctx
          ~check:(fun _ -> true)
          ?order:cc.Compile.order ()
      in
      close_out oc;
      ({ pbp; opb; fired = false }, outcome)
    in
    let refused_line out pbp =
      let key = pbp ^ ":" in
      let n = String.length key and m = String.length out in
      let rec find i =
        if i + n > m then None
        else if String.sub out i n = key then (
          let j = ref (i + n) in
          while !j < m && out.[!j] >= '0' && out.[!j] <= '9' do
            incr j
          done;
          int_of_string_opt (String.sub out (i + n) (!j - i - n)))
        else find (i + 1)
      in
      find 0
    in
    let saved_mode = Baguette_core.Trace.hole_lines () in
    List.iter
      (fun (tag, src, unsat) ->
        let clean, clean_outcome =
          solve_injected ~name:(tag ^ "-clean") ~inject:false src
        in
        ignore clean;
        check
          (Printf.sprintf "%s: the model is satisfiable without the injected gap" tag)
          (match clean_outcome with Search.Sat _ -> true | Search.Unsat -> false);
        List.iter
          (fun (mname, mode) ->
            Baguette_core.Trace.set_hole_lines mode;
            let name = Printf.sprintf "%s-%s" tag mname in
            let b, outcome = solve_injected ~name ~inject:true src in
            check
              (Printf.sprintf "%s: the answer is %s with the injected gap" name
                 (if unsat then "UNSAT (load-bearing)" else "still SAT"))
              (outcome = Search.Unsat = unsat);
            let v, out = check_proof b in
            let at = refused_line out b.pbp in
            let lines = Array.of_list (String.split_on_char '\n' (read_file b.pbp)) in
            let what =
              match at with
              | Some k when k >= 1 && k <= Array.length lines -> lines.(k - 1)
              | _ -> "?"
            in
            Printf.printf "  [D-0288] %s: %s at line %s: %s\n" name (verdict_name v)
              (match at with Some k -> string_of_int k | None -> "-")
              what;
            check
              (Printf.sprintf "%s: the proof is REJECTED on the derivation (RUP wording)"
                 name)
              (v = Rejected_on_derivation && contains out rup_wording);
            if not (v = Rejected_on_derivation) then show out)
          [
            ("all", Baguette_core.Trace.All_hole_lines);
            ("lazy", Baguette_core.Trace.Lazy_hole_lines);
          ])
      wrong_gap_srcs;
    Baguette_core.Trace.set_hole_lines saved_mode;

    (* -- M18-coverage-T9: the LADDER RULE (D-0270) -----------------------------------
       [ladder_mixed_src] is test/models/ladder_mixed_sat: a satisfiable model whose
       bits-arm lines hold wide order terms, so none writes a bridge pair or a bound line.
       The triple around [ladder_line] (`pol` P over the bits atom lines, x2's bridge half
       and the row; T, its `ia` pin; `del id P`) is corrupted four ways through
       scripts/mutate_proof.sh, aimed at it by --nth (its rank among the ladder triples):
         ladder-pol-row    P without its row: a valid sum that no longer carries the row,
                           so T, a LATER line, must be refused at the ia wording;
         ladder-pol-mult   P with an operand counted twice: a sound sum whose terms no
                           longer cancel, so T must be refused;
         ladder-flip       T's claim flipped: refused at T;
         ladder-rhs        T's degree raised: refused at T.
       The first two are also pinned here: the refusal is AT T's line (P's line + 1),
       which says the `pol` is what the pin rests on. *)
    let b, outcome =
      (* The bits encoding at its CLI default (`--bits-above 0`, D-0201); this harness
         runs with it off (the first lines of the file). *)
      let saved = !Encoding.bits_above in
      Encoding.bits_above := Some 0;
      Fun.protect
        ~finally:(fun () -> Encoding.bits_above := saved)
        (fun () -> solve_src ~name:"ladder-mixed" ladder_mixed_src)
    in
    check "ladder-mixed: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    let lines = Array.of_list (String.split_on_char '\n' (read_file b.pbp)) in
    let words l = List.filter (fun w -> w <> "") (String.split_on_char ' ' l) in
    let triple i =
      i + 2 < Array.length lines
      &&
      match (words lines.(i), words lines.(i + 1), words lines.(i + 2)) with
      | p :: "pol" :: _, _ :: ("rup" | "ia") :: _, "del" :: "id" :: ids -> List.mem p ids
      | _ -> false
    in
    let rank = ref 0 and at = ref (-1) in
    Array.iteri
      (fun i _ ->
        if !at < 0 && triple i then (
          incr rank;
          if contains lines.(i + 1) ladder_line then at := i))
      lines;
    check
      (Printf.sprintf "ladder-mixed: the proof holds the ladder triple of `%s`"
         ladder_line)
      (!at >= 0);
    let nth = !rank in
    let pinned c name rewrite =
      let lane = Printf.sprintf "%s/%s-pinned" c.c_tag name in
      ran c (name ^ "-pinned");
      if !at < 0 then fail "%s: no ladder triple, nothing tested" lane
      else
        let lines' = Array.copy lines in
        lines'.(!at) <- rewrite lines.(!at);
        let pbp = b.pbp ^ "." ^ name ^ ".pbp" in
        let oc = open_out pbp in
        output_string oc (String.concat "\n" (Array.to_list lines'));
        close_out oc;
        let v, out = check_proof { b with pbp } in
        let here = Printf.sprintf "%s:%d\n" pbp (!at + 2) in
        check
          (Printf.sprintf
             "%s: refused AT the ia after the corrupted pol (line %d), at the ia wording"
             lane (!at + 2))
          (v = Rejected_on_derivation && contains out here && contains out ia_wording);
        if not (v = Rejected_on_derivation && contains out here) then show out
    in
    (* P is `@p pol <atom lines> <row> + ;`: drop the row (its two last tokens before
       `;`), or count the operand before it twice. *)
    let drop_row l =
      match List.rev (words l) with
      | ";" :: "+" :: _row :: rest -> String.concat " " (List.rev (";" :: rest))
      | _ -> l
    in
    let twice_before_row l =
      match List.rev (words l) with
      | ";" :: "+" :: row :: "+" :: a :: rest ->
          String.concat " "
            (List.rev (";" :: "+" :: row :: "+" :: "*" :: "2" :: a :: rest))
      | _ -> l
    in
    (* The BRIDGE half (D-0270): B1'(x2, 3), minted at its first citation, and the pol
       that cites it, pinned by `ia`. Its atom literal flipped, or its degree lowered
       by one, leaves a line the checker takes on its own (x2 >= 3 holds at the root, and
       a weaker line is still RUP) -- what must refuse is the LATER `ia` whose pol adds it,
       at the `ia` wording: the half is load-bearing for the line that cites it. Its
       degree raised is refused at the half itself (bridge-rhs, the script's lane). *)
    let bat = ref (-1) and pin_at = ref (-1) in
    Array.iteri
      (fun i l ->
        if !bat < 0 && contains l ladder_bridge then bat := i
        else if !bat >= 0 && !pin_at < 0 then
          match (words lines.(!bat), words l) with
          | lab :: _, _ :: "pol" :: ops when List.mem lab ops -> pin_at := i + 1
          | _ -> ())
      lines;
    check
      (Printf.sprintf
         "ladder-mixed: the proof holds the bridge half `%s` and a pol citing it"
         ladder_bridge)
      (!bat >= 0 && !pin_at > 0);
    let bridge_pinned c name rewrite =
      let lane = Printf.sprintf "%s/%s-pinned" c.c_tag name in
      ran c (name ^ "-pinned");
      if !bat < 0 || !pin_at < 0 then fail "%s: no bridge half, nothing tested" lane
      else
        let lines' = Array.copy lines in
        lines'.(!bat) <- rewrite lines.(!bat);
        let pbp = b.pbp ^ "." ^ name ^ ".pbp" in
        let oc = open_out pbp in
        output_string oc (String.concat "\n" (Array.to_list lines'));
        close_out oc;
        let v, out = check_proof { b with pbp } in
        let here = Printf.sprintf "%s:%d\n" pbp (!pin_at + 1) in
        check
          (Printf.sprintf
             "%s: the half itself accepted, refused LATER at the ia that cites it (line \
              %d), at the ia wording"
             lane (!pin_at + 1))
          (v = Rejected_on_derivation && contains out here && contains out ia_wording);
        if not (v = Rejected_on_derivation && contains out here) then show out
    in
    let flip_atom l =
      String.concat " "
        (List.map (fun w -> if w = "~x2_ge_3" then "x2_ge_3" else w) (words l))
    in
    let rhs_down l =
      match List.rev (words l) with
      | ";" :: k :: rest ->
          String.concat " "
            (List.rev (";" :: string_of_int (int_of_string k - 1) :: rest))
      | _ -> l
    in
    gated ~tag:"ladder-mixed"
      ~control:(fun () -> control_holds ~tag:"ladder-mixed" ~proof:b.pbp)
      ~declares:
        [
          "ladder-pol-row";
          "ladder-pol-mult";
          "ladder-flip";
          "ladder-rhs";
          "ladder-pol-row-pinned";
          "ladder-pol-mult-pinned";
          "bridge-flip";
          "bridge-rhs";
          "bridge-rhs-down";
          "bridge-flip-pinned";
          "bridge-rhs-down-pinned";
        ]
      (fun c ->
        mutation_lane c ~nth ~proof:b.pbp ~expect:`Rejects "ladder-pol-row";
        mutation_lane c ~nth ~proof:b.pbp ~expect:`Rejects "ladder-pol-mult";
        mutation_lane c ~nth ~proof:b.pbp ~expect:`Rejects "ladder-flip";
        mutation_lane c ~nth ~proof:b.pbp ~expect:`Rejects "ladder-rhs";
        pinned c "ladder-pol-row" drop_row;
        pinned c "ladder-pol-mult" twice_before_row;
        mutation_lane c ~proof:b.pbp ~expect:`Rejects "bridge-flip";
        mutation_lane c ~proof:b.pbp ~expect:`Rejects "bridge-rhs";
        mutation_lane c ~proof:b.pbp ~expect:`Rejects "bridge-rhs-down";
        bridge_pinned c "bridge-flip" flip_atom;
        bridge_pinned c "bridge-rhs-down" rhs_down);
    (* -- M18-coverage-T9: all_different's rows per VALUE (D-0271; the form above the
       size threshold of `auto`, D-0272 amendment) --------------------------------------
       test/models/alldiff_pigeonhole_narrow_sat, solved with [Encoding.alldiff_rows] set
       to [Amo] (pinned, so the lanes test the per-value rows whatever the size rule picks
       for this small scope): the .opb states the all_different as one row per value, and the proof
       derives each value's direct at-most-one from it at the top. A satisfiable model
       whose search fails under decisions, so Hall derivations citing those lines are
       written and a later trace line rests on them. Four corruptions, each refused at the
       corrupted line or a LATER one, at the RUP wording, at full strength:
         amo-row-degree   value 1's .opb row asks one fewer (at most TWO of the five
                          variables equal 1): a weaker model, so only a line that needed
                          the at-most-one can fail;
         amo-row-flip     one literal of that row negated (x0_ge_2 -> ~x0_ge_2);
         amo-line-div     value 2's derived line divides its rung sum by 3, not 2: the
                          rounding that makes ~x_eq_v the whole of ne(x, v) is lost;
         amo-pair-flip    the first `rup` pair `~a_eq_v \/ ~b_eq_v` (alldiff's [pair]
                          under the option) with a literal made positive: refused AT
                          that line (its 1-based number is past [pair_at]).
       A corruption NOT here, measured: dropping one channelling half from value 1's line
       verifies, because it leaves x0_ge_2 where ~x0_eq_1 stood, and x0_ge_2 implies
       ~x0_eq_1: the corrupted line is a STRONGER line the model also implies. *)
    let saved_rows = !Encoding.alldiff_rows in
    Encoding.alldiff_rows := Encoding.Amo;
    let b, outcome =
      Fun.protect
        ~finally:(fun () -> Encoding.alldiff_rows := saved_rows)
        (fun () ->
          solve_src ~name:"alldiff-amo"
            (String.concat ""
               [
                 "var 1..5: x0 :: output_var;\nvar 1..4: x1 :: output_var;\n";
                 "var 1..3: x2 :: output_var;\nvar 1..5: x3 :: output_var;\n";
                 "var 1..2: x4 :: output_var;\n";
                 "constraint all_different_int([x0,x1,x2,x3,x4]);\n";
                 "constraint int_lin_le([1,1],[x0,x1],6);\n";
                 "solve :: int_search([x4,x0,x2,x3,x1], first_fail, indomain_min, \
                  complete) satisfy;\n";
               ]))
    in
    check "alldiff-amo: the solver solves it (the instance is what we think it is)"
      (match outcome with Search.Sat _ -> true | Search.Unsat -> false);
    let row1 = "+1 x0_ge_2 +1 x1_ge_2 +1 x2_ge_2 +1 x3_ge_2 +1 x4_ge_2 >= 4 ;"
    and row2 =
      "+1 ~x0_ge_2 +1 x0_ge_3 +1 ~x1_ge_2 +1 x1_ge_3 +1 ~x2_ge_2 +1 x2_ge_3 +1 ~x3_ge_2 \
       +1 x3_ge_3 +1 ~x4_ge_2 >= 4 ;"
    in
    let lines_of f = Array.of_list (String.split_on_char '\n' (read_file f)) in
    let find_line lines needle =
      let at = ref (-1) in
      Array.iteri (fun i l -> if !at < 0 && contains l needle then at := i) lines;
      !at
    in
    let opb_lines = lines_of b.opb and pbp_lines = lines_of b.pbp in
    let at1 = find_line opb_lines row1 and at2 = find_line opb_lines row2 in
    check "alldiff-amo: the .opb holds value 1's and value 2's per-value rows"
      (at1 >= 0 && at2 >= 0);
    let label l = match String.split_on_char ' ' l with w :: _ -> w | [] -> "" in
    let div_at =
      if at2 < 0 then -1 else find_line pbp_lines (" pol " ^ label opb_lines.(at2) ^ " ")
    in
    check "alldiff-amo: the proof derives value 2's at-most-one from its row, by `2 d`"
      (div_at >= 0 && contains pbp_lines.(div_at) " 2 d ");
    let write f lines =
      let oc = open_out f in
      output_string oc (String.concat "\n" (Array.to_list lines));
      close_out oc
    in
    let refused_later c name ~opb ~pbp ~after =
      let lane = Printf.sprintf "%s/%s" c.c_tag name in
      ran c name;
      let v, out = check_proof { b with opb; pbp } in
      let later =
        (* "Checking error at FILE:N": N past the corrupted line (1-based). *)
        let key = Filename.basename pbp ^ ":" in
        let kl = String.length key and ol = String.length out in
        let rec scan i =
          if i + kl > ol then false
          else if String.sub out i kl = key then (
            let j = ref (i + kl) in
            while !j < ol && out.[!j] >= '0' && out.[!j] <= '9' do
              incr j
            done;
            match int_of_string_opt (String.sub out (i + kl) (!j - i - kl)) with
            | Some n -> n > after
            | None -> false)
          else scan (i + 1)
        in
        scan 0
      in
      check
        (Printf.sprintf "%s: refused at a line after %d, at the RUP wording" lane after)
        (v = Rejected_on_derivation && later && contains out rup_wording);
      if not (v = Rejected_on_derivation && later) then show out
    in
    gated ~tag:"alldiff-amo"
      ~control:(fun () -> control_holds ~tag:"alldiff-amo" ~proof:b.pbp)
      ~declares:[ "amo-row-degree"; "amo-row-flip"; "amo-line-div"; "amo-pair-flip" ]
      (fun c ->
        let opb_with f =
          let ls = Array.copy opb_lines in
          ls.(at1) <- f ls.(at1);
          let p = b.opb ^ ".mut.opb" in
          write p ls;
          p
        in
        (* The first occurrence of [from] in [l] becomes [into]. *)
        let replace ~from ~into l =
          let fl = String.length from and ll = String.length l in
          let rec go k =
            if k + fl > ll then l
            else if String.sub l k fl = from then
              String.sub l 0 k ^ into ^ String.sub l (k + fl) (ll - k - fl)
            else go (k + 1)
          in
          go 0
        in
        refused_later c "amo-row-degree"
          ~opb:(opb_with (replace ~from:">= 4 ;" ~into:">= 3 ;"))
          ~pbp:b.pbp ~after:0;
        refused_later c "amo-row-flip"
          ~opb:(opb_with (replace ~from:"+1 x0_ge_2 " ~into:"+1 ~x0_ge_2 "))
          ~pbp:b.pbp ~after:0;
        let ls = Array.copy pbp_lines in
        ls.(div_at) <- replace ~from:" 2 d " ~into:" 3 d " ls.(div_at);
        let p = b.pbp ^ ".div.pbp" in
        write p ls;
        refused_later c "amo-line-div" ~opb:b.opb ~pbp:p ~after:(div_at + 1);
        (* The first PAIR the induction adds, `rup +1 ~a_eq_v +1 ~b_eq_v >= 1 ;`, with
           its first literal made positive: a false claim on a satisfiable model, so the
           pair line ITSELF must be refused (it rests on the per-value line alone). *)
        let is_pair l =
          let n = ref 0 in
          String.iteri
            (fun i _ ->
              if i + 4 <= String.length l && String.sub l i 4 = "_eq_" then incr n)
            l;
          contains l " rup +1 ~" && !n = 2 && contains l ">= 1 ;"
        in
        let pair_at = ref (-1) in
        Array.iteri (fun i l -> if !pair_at < 0 && is_pair l then pair_at := i) pbp_lines;
        if !pair_at < 0 then (
          ran c "amo-pair-flip";
          fail "alldiff-amo/amo-pair-flip: no rup pair line, nothing tested")
        else
          let ls = Array.copy pbp_lines in
          ls.(!pair_at) <- replace ~from:" rup +1 ~" ~into:" rup +1 " ls.(!pair_at);
          let p = b.pbp ^ ".pair.pbp" in
          write p ls;
          refused_later c "amo-pair-flip" ~opb:b.opb ~pbp:p ~after:!pair_at);

    (* -- D-0272 amendment: the PAIRWISE rows (`auto` below its threshold, `pairs`,
       `--e2e`) ----------------------------------------------------------------------
       The same model solved with [Encoding.alldiff_rows] set to [Pairs], so the pairwise
       form has lanes of its own whatever the size rule picks: the pairwise clause
       `x0 <> 1 \/ x4 <> 1` (`+1 x0_ge_2 +1 x4_ge_2 >= 1`) of the .opb weakened to `>= 0`
       (pairs-row-degree) or with `x0_ge_2` negated (pairs-row-flip), each refused at a
       later line at the RUP wording. *)
    let saved_rows = !Encoding.alldiff_rows in
    Encoding.alldiff_rows := Encoding.Pairs;
    let bp, outcome_p =
      Fun.protect
        ~finally:(fun () -> Encoding.alldiff_rows := saved_rows)
        (fun () ->
          solve_src ~name:"alldiff-pairs"
            (String.concat ""
               [
                 "var 1..5: x0 :: output_var;\nvar 1..4: x1 :: output_var;\n";
                 "var 1..3: x2 :: output_var;\nvar 1..5: x3 :: output_var;\n";
                 "var 1..2: x4 :: output_var;\n";
                 "constraint all_different_int([x0,x1,x2,x3,x4]);\n";
                 "constraint int_lin_le([1,1],[x0,x1],6);\n";
                 "solve :: int_search([x4,x0,x2,x3,x1], first_fail, indomain_min, \
                  complete) satisfy;\n";
               ]))
    in
    check "alldiff-pairs: the solver solves it"
      (match outcome_p with Search.Sat _ -> true | Search.Unsat -> false);
    let popb = lines_of bp.opb in
    let pair_row = "+1 x0_ge_2 +1 x4_ge_2 >= 1 ;" in
    let pat = find_line popb pair_row in
    check "alldiff-pairs: the .opb holds the pairwise clause x0 <> 1 \\/ x4 <> 1"
      (pat >= 0);
    gated ~tag:"alldiff-pairs"
      ~control:(fun () -> control_holds ~tag:"alldiff-pairs" ~proof:bp.pbp)
      ~declares:[ "pairs-row-degree"; "pairs-row-flip" ]
      (fun c ->
        let opb_with f =
          let ls = Array.copy popb in
          ls.(pat) <- f ls.(pat);
          let p = bp.opb ^ ".mut.opb" in
          write p ls;
          p
        in
        let swap ~from ~into l =
          let fl = String.length from and ll = String.length l in
          let rec go k =
            if k + fl > ll then l
            else if String.sub l k fl = from then
              String.sub l 0 k ^ into ^ String.sub l (k + fl) (ll - k - fl)
            else go (k + 1)
          in
          go 0
        in
        refused_later c "pairs-row-degree"
          ~opb:(opb_with (swap ~from:">= 1 ;" ~into:">= 0 ;"))
          ~pbp:bp.pbp ~after:0;
        refused_later c "pairs-row-flip"
          ~opb:(opb_with (swap ~from:"+1 x0_ge_2 " ~into:"+1 ~x0_ge_2 "))
          ~pbp:bp.pbp ~after:0);

    (* -- M21-memory-T3 (D-0274): the two line shapes the rows per value now write in a
       Hall push ---------------------------------------------------------------------
       x1, x2, x3 in 1..6 are held in [3, 5] at the root by rows through w, and y (1..6)
       at y >= 4, so the root's Hall interval [3, 5] pushes y to 6 with y's lower bound
       inside it: y needs values 4 and 5 only. The push's `pol` sums the tight set's
       shared base line (the three Hall variables' at-least-one lines, each ONE line with
       its excl chains summed in place, [Alldiff.alo_over_grouped], and narrowed to the
       variable's window), the at-most-one lines y joins at 4 and 5, and the at-most-one
       at 3 over the Hall variables ALONE ([Alldiff.amo_free]): value 3's per-value line
       narrowed by y's axiom, `pol @D y_eq_3 + ;`. A decision then fails
       (x1 = 3 under the rows through w), so the root's lines are written, and the push's
       trace line `rup +1 y_ge_6 ...` rests on that derivation (it is not RUP from the
       .opb: I-X10's Hall measurement). Two corruptions, each refused at a LATER line at
       the RUP wording, on a satisfiable model:
         amo-free-axiom   the narrowed line's axiom negated (`~y_eq_3`);
         amo-alo-base     the first Hall variable's grouped at-least-one line cites the
                          second's at-least-one line instead of its own;
         amo-base-dup     the tight set's base line cites the first Hall variable's
                          at-least-one line twice and the second's not at all.
       Measured and NOT lanes: dropping the axiom (the per-value line alone is stronger),
       a rung weight of the grouped line off by one either way, a root cancellation's
       coefficient in the base line off by one, and the base line without the second
       Hall variable's at-least-one line (each leaves a literal a root unit falsifies, so
       unit propagation repairs it). *)
    let saved_rows = !Encoding.alldiff_rows in
    Encoding.alldiff_rows := Encoding.Amo;
    let bg, outcome_g =
      Fun.protect
        ~finally:(fun () -> Encoding.alldiff_rows := saved_rows)
        (fun () ->
          solve_src ~name:"alldiff-amo-need"
            (String.concat ""
               [
                 "var 1..6: x1 :: output_var;\nvar 1..6: x2 :: output_var;\n";
                 "var 1..6: x3 :: output_var;\nvar 1..6: y :: output_var;\n";
                 "var 0..1: w :: output_var;\n";
                 "constraint all_different_int([x1,x2,x3,y]);\n";
                 "constraint int_lin_le([-1,1],[x1,w],-3);\n";
                 "constraint int_lin_le([-1,1],[x2,w],-3);\n";
                 "constraint int_lin_le([-1,1],[x3,w],-3);\n";
                 "constraint int_lin_le([1,1],[x1,w],5);\n";
                 "constraint int_lin_le([1,1],[x2,w],5);\n";
                 "constraint int_lin_le([1,1],[x3,w],5);\n";
                 "constraint int_lin_le([-1,1],[y,w],-4);\n";
                 "constraint int_lin_le([-1,-1],[x1,w],-4);\n";
                 "solve :: int_search([x1,w,x2,x3,y], input_order, indomain_min, \
                  complete) satisfy;\n";
               ]))
    in
    check "alldiff-amo-need: the solver solves it"
      (match outcome_g with Search.Sat _ -> true | Search.Unsat -> false);
    let gl = lines_of bg.pbp in
    let words l = List.filter (( <> ) "") (String.split_on_char ' ' l) in
    let line_labelled id = find_line gl (id ^ " pol ") in
    (* The push's trace line, the `pol` just before it, and that pol's first operand,
       the first Hall variable's grouped at-least-one line. *)
    let push_at = find_line gl " rup +1 y_ge_6 " in
    let push_pol = if push_at > 0 then push_at - 1 else -1 in
    let operands at =
      if at < 0 then []
      else
        List.filter
          (fun w -> String.length w > 2 && String.sub w 0 2 = "@c")
          (List.tl (List.tl (words gl.(at))))
    in
    (* The push's first operand is the tight set's shared base line (D-0274), whose
       first two operands are the first two Hall variables' grouped at-least-one lines. *)
    let base = match operands push_pol with a :: _ -> line_labelled a | [] -> -1 in
    let alo1, alo2 =
      match operands base with
      | a :: b :: _ -> (line_labelled a, line_labelled b)
      | _ -> (-1, -1)
    in
    let first_operand at = match operands at with o :: _ -> o | [] -> "" in
    let narrowed = find_line gl " y_eq_3 + ;" in
    check
      "alldiff-amo-need: the push, its grouped at-least-one lines and the narrowed line"
      (push_pol >= 0
      && contains gl.(push_pol) " pol "
      && alo1 >= 0 && alo2 >= 0
      && first_operand alo1 <> first_operand alo2
      && narrowed >= 0 && narrowed < push_pol);
    gated ~tag:"alldiff-amo-need"
      ~control:(fun () -> control_holds ~tag:"alldiff-amo-need" ~proof:bg.pbp)
      ~declares:[ "amo-free-axiom"; "amo-alo-base"; "amo-base-dup" ]
      (fun c ->
        let swap ~from ~into l =
          let fl = String.length from and ll = String.length l in
          let rec go k =
            if k + fl > ll then l
            else if String.sub l k fl = from then
              String.sub l 0 k ^ into ^ String.sub l (k + fl) (ll - k - fl)
            else go (k + 1)
          in
          go 0
        in
        let mutated suffix at f =
          let ls = Array.copy gl in
          ls.(at) <- f ls.(at);
          let p = bg.pbp ^ suffix in
          write p ls;
          p
        in
        refused_later c "amo-free-axiom" ~opb:bg.opb
          ~pbp:
            (mutated ".axiom.pbp" narrowed
               (swap ~from:" y_eq_3 + ;" ~into:" ~y_eq_3 + ;"))
          ~after:(narrowed + 1);
        refused_later c "amo-alo-base" ~opb:bg.opb
          ~pbp:
            (mutated ".alo.pbp" alo1
               (swap
                  ~from:(" pol " ^ first_operand alo1 ^ " ")
                  ~into:(" pol " ^ first_operand alo2 ^ " ")))
          ~after:(alo1 + 1);
        let o1 = first_operand base
        and o2 = match operands base with _ :: b :: _ -> b | _ -> "" in
        refused_later c "amo-base-dup" ~opb:bg.opb
          ~pbp:
            (mutated ".base.pbp" base
               (swap
                  ~from:(" pol " ^ o1 ^ " " ^ o2 ^ " + ")
                  ~into:(" pol " ^ o1 ^ " " ^ o1 ^ " + ")))
          ~after:(base + 1));

    (* -- M21-memory-T3 (D-0276): the rows of the BINARY case split are load-bearing ----
       Under BAGUETTE_ARITH_SPLIT=bits with the threshold at 0 (the in-process settings,
       [Arith_aux.mode] and [Arith_aux.bits_above]), two satisfiable models whose search
       fails before its solution, so the proof's lines rest on the split's rows:
         int_times(x, y, z), x in 1..6, y in 0..7, z = 12, x the case variable (the
           narrower), three digits t_j and three products w_j = t_j * y;
         int_div(x, y, q), x = 7, q = 2, y in -3..4 (straddling: a sign Boolean of y).
       Each lane lowers the DEGREE of one .opb row by one (a strictly weaker model row) and
       checks the honest .pbp against it: a later line must be refused, at the full wording
       of the line that rests on the row (measured, order encoding as in the suite):
         bits-mccormick   int_times's row w_0 - y <= 0 (McCormick's `w <= m` at t = 1),
                          cited by a trace line: the RUP wording;
         bits-sum         int_times's sum row, cited by a PB analysis `pol`: the ia wording;
         bits-window      int_div's window row r <= y - 1 under both signs: the ia wording.
       Measured and NOT lanes: the channel rows of int_times weakened by one (the
       declared bounds of x repair the unit; the other channel half is not cited). *)
    let saved_mode = !F.Arith_aux.mode and saved_above = !F.Arith_aux.bits_above in
    F.Arith_aux.mode := F.Arith_aux.Bits;
    F.Arith_aux.bits_above := 0;
    let (bt, outcome_t), (bd, outcome_d) =
      Fun.protect
        ~finally:(fun () ->
          F.Arith_aux.mode := saved_mode;
          F.Arith_aux.bits_above := saved_above)
        (fun () ->
          ( solve_src ~name:"arith-bits-times"
              "var 1..6: x :: output_var;\n\
               var 0..7: y :: output_var;\n\
               var 0..42: z :: output_var;\n\
               constraint int_times(x, y, z);\n\
               constraint int_eq(z, 12);\n\
               solve :: int_search([y, x], input_order, indomain_min, complete) satisfy;\n",
            solve_src ~name:"arith-bits-div"
              "var -9..9: x :: output_var;\n\
               var -3..4: y :: output_var;\n\
               var -9..9: q :: output_var;\n\
               constraint int_div(x, y, q);\n\
               constraint int_eq(q, 2);\n\
               constraint int_eq(x, 7);\n\
               solve :: int_search([y], input_order, indomain_min, complete) satisfy;\n"
          ))
    in
    check "arith-bits: the solver solves both models"
      (match (outcome_t, outcome_d) with
      | Search.Sat _, Search.Sat _ -> true
      | _ -> false);
    let opb_t = lines_of bt.opb and opb_d = lines_of bd.opb in
    let first_with ls subs =
      let n = Array.length ls in
      let rec go i =
        if i >= n then -1
        else if List.for_all (fun s -> contains ls.(i) s) subs then i
        else go (i + 1)
      in
      go 0
    in
    (* The suite's encoding is the order encoding: the McCormick row is the first over the
       first product and y alone (the row before it carries the digit), the sum the first
       over z and the last product, the window row the first over x, the products and y. *)
    let mc =
      let i = first_with opb_t [ "X_INTRODUCED_arith_3_ge_1 "; "y_ge_1 " ] in
      if i >= 0 && contains opb_t.(i) "arith_0_ge" then
        first_with
          (Array.mapi (fun j l -> if j <= i then "" else l) opb_t)
          [ "X_INTRODUCED_arith_3_ge_1 "; "y_ge_1 " ]
      else i
    and sum = first_with opb_t [ "z_ge_1 "; "X_INTRODUCED_arith_5_ge_1 " ]
    and win = first_with opb_d [ "x_ge_1 "; "X_INTRODUCED_arith_4_ge_1 "; "y_ge_1 " ] in
    check "arith-bits: the McCormick, sum and window rows are found in the .opb"
      (mc >= 0 && sum >= 0 && win >= 0);
    (* The row with its degree lowered by one: `... >= k ;` becomes `... >= k-1 ;`. *)
    let weaken l =
      match List.rev (String.split_on_char ' ' l) with
      | ";" :: k :: rest -> (
          match int_of_string_opt k with
          | Some k -> String.concat " " (List.rev (";" :: string_of_int (k - 1) :: rest))
          | None -> l)
      | _ -> l
    in
    let refused_weak c name ~wording ~wname (bb : built) ls at =
      let lane = Printf.sprintf "%s/%s" c.c_tag name in
      ran c name;
      let ls' = Array.copy ls in
      if at >= 0 then ls'.(at) <- weaken ls'.(at);
      let p = bb.opb ^ "." ^ name ^ ".opb" in
      write p ls';
      let v, out = check_proof { bb with opb = p } in
      check
        (Printf.sprintf
           "%s: the weakened row is refused at a later line, at the %s wording" lane wname)
        (at >= 0
        && ls'.(at) <> ls.(at)
        && v = Rejected_on_derivation && contains out wording);
      if v <> Rejected_on_derivation then show out
    in
    gated ~tag:"arith-bits-times"
      ~control:(fun () -> control_holds ~tag:"arith-bits-times" ~proof:bt.pbp)
      ~declares:[ "bits-mccormick"; "bits-sum" ]
      (fun c ->
        (* the McCormick row is cited by a trace line, RUP; the sum by a PB analysis's
           `pol`, pinned by `ia` *)
        refused_weak c "bits-mccormick" ~wording:rup_wording ~wname:"RUP" bt opb_t mc;
        refused_weak c "bits-sum" ~wording:ia_wording ~wname:"ia" bt opb_t sum);
    gated ~tag:"arith-bits-div"
      ~control:(fun () -> control_holds ~tag:"arith-bits-div" ~proof:bd.pbp)
      ~declares:[ "bits-window" ]
      (fun c -> refused_weak c "bits-window" ~wording:ia_wording ~wname:"ia" bd opb_d win);

    census ~dir;

    (* The corrupted proofs are the ones we expected to be bad, so they are thrown away
       on success and kept when there is something to look at -- GCS's rule, and
       mutate_proof.sh keeps its own copies under the same one. *)
    if !failures = 0 && Sys.getenv_opt "BAGUETTE_PRESERVE_PROOF_FILES" <> Some "1" then (
      Array.iter
        (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ())
        (Sys.readdir dir);
      try Sys.rmdir dir with _ -> ())
    else Printf.printf "note: the instances are kept at %s\n" dir

let () =
  print_endline "";
  (match script with Some s -> Printf.printf "* harness: %s\n" s | None -> ());
  run ();
  Printf.printf "\n%d mutation checks" !checks;
  if !failures > 0 then (
    Printf.printf ", %d failure(s)\n" !failures;
    exit 1)
  else print_endline ", all passed"
