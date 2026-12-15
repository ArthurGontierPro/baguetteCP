(* M1-T13 / docs/DECISIONS.md D-0018: the branch's propagation trace, and the nogood
   that is plain RUP over it.

   ---------------------------------------------------------------------------
   Why this file exists at all, and what would make it worthless
   ---------------------------------------------------------------------------

   D-0018's last consequence, taken from the Glasgow Constraint Solver's own framework
   notes: *a RUP line asserting the fact one cares about tests nothing*. Only a
   backtracking justification, checked after the decisions have been asserted,
   discriminates. A root-level UNSAT model cannot catch a regression here, because a
   root refutation never asserts a decision and so never exercises the replay that this
   whole mechanism exists to make possible. So every model below **branches, propagates
   to a failure, backtracks**, and its proof is handed to veripb -- never as an xfail.

   And every model is deliberately one step past the smallest thing that exercises the
   feature. This project has had five findings that were invisible on the instance
   chosen to test the thing they broke (D-0009, D-0010, D-0012, D-0017, D-0018), and the
   shape is always the same: the failing case needed one more step than the test
   instance had. What "one more step" means here, concretely:

   - [chain] is the smallest useful shape (one decision, whose first child fails, whose
     second child succeeds), and it is here as the *byte-level* contract -- the exact
     text a branch emits -- not as the regression net. It is test/models/chain_sat.fzn,
     the model D-0017 found and M1-T13 exists to fix, rebuilt so this file does not
     depend on a path the orchestrator owns.
   - [even_sum] drives the search three levels deep and refutes the whole tree, so the
     trace spans several levels at once. A level-1 line has to survive the [w] that
     retires level 2 and still be there when level 1's second branch is explored, which
     is the difference between tagging each line with the level of the trail entry that
     produced it and tagging everything with whatever level the writer is on. A
     one-level model cannot tell those two apart; this one can.
   - [reused_slots] is the same trick on wider domains: five levels, and at every one of
     them the first branch is refuted and the second is then entered *at the same trail
     positions*. A watermark that trusted a length rather than the entries themselves
     would think those prunings had already been written down, skip them, and the
     nogood would be rejected. Seeing that needs a failure on the second branch of a
     level, not just the first.
   - [offset] has domains that neither start at zero nor stay positive, and
     coefficients other than 1, so the order-encoding expansion's constant is non-zero
     and a bound fact is several literals from its declared bound (the D-0010 shape).
   - [sat_after_failures] succeeds, but only after failing first: the SAT path has to
     retire the level-0 trace lines it wrote on the way, which no [w] covers, or the
     I-X2 audit fires at [conclusion].

   ---------------------------------------------------------------------------
   The three checks that actually discriminate
   ---------------------------------------------------------------------------

   1. **veripb accepts the whole proof.** Necessary, and on its own the weakest of the
      three: a proof can be accepted because its steps are trivially valid rather than
      because they say anything (that is exactly how D-0009 shipped).

   2. **Every trace line verifies on its own, against the .opb and nothing else.** Each
      one is extracted from the emitted proof and re-checked as a one-rule proof
      (`f N`, the line, `conclusion NONE`). This is the D-0018 contract stated in a form
      that cannot be satisfied by accident: a trace line claims "these bound facts imply
      this bound", which is a consequence of one model row, so it must check with an
      empty database. The nogoods must NOT -- they are true only under the decisions --
      and that is asserted too, in the same loop. A change that quietly folded a
      decision into a trace line would pass check 1 and fail this one.

   3. **Blanking the trace makes veripb reject.** The trace lines of the [chain] proof
      are replaced by a tautology of the same shape -- which keeps every constraint id
      exactly where it was, so nothing downstream shifts -- and the checker must then
      refuse the nogood. Without this, "the proof verifies" would not distinguish
      "because of the trace" from "despite it". *)

module Encoding = Baguette_proof.Encoding
module Writer = Baguette_proof.Writer
module Var = Baguette_core.Var
module Domain = Baguette_core.Domain
module Store = Baguette_core.Store
module Propagator = Baguette_core.Propagator
module Linear = Baguette_core.Linear
module Lin_eq = Baguette_core.Lin_eq
module Engine = Baguette_core.Engine
module Search = Baguette_core.Search
module Rup_hints = Baguette_core.Rup_hints
module Justify = Baguette_core.Justify
module Trace = Baguette_core.Trace

(* M1-T53: the inner heap guard; see mem_guard.ml for what it cannot see. *)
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

(* ------------------------------------------------------------------- models *)

type cstr = Le of (int * int) list * int | Eq of (int * int) list * int

type model = {
  title : string;
  vars : (string * int * int) array; (* name, lo, hi *)
  cstrs : cstr list;
  min_depth : int; (* how deep the search must actually go *)
}

let models =
  [
    {
      (* test/models/chain_sat.fzn, rebuilt here: the model M1-T13 exists to fix. One
         decision (indomain_min tries a = 0), that branch fails, the second succeeds.
         The unique solution is a = 1, b = 2, c = 3. *)
      title = "chain: a+b+c=6, b=a+1, c=b+1 over [0,9]";
      vars = [| ("a", 0, 9); ("b", 0, 9); ("c", 0, 9) |];
      cstrs =
        [
          Eq ([ (1, 0); (1, 1); (1, 2) ], 6);
          Eq ([ (1, 1); (-1, 0) ], 1);
          Eq ([ (1, 2); (-1, 1) ], 1);
        ];
      min_depth = 1;
    };
    {
      (* Even left-hand side, odd right-hand side: UNSAT by parity, which bounds
         reasoning cannot see at the root, so the search has to branch and keep
         branching -- three nested levels, each refuted on both sides, chaining the
         nogoods back to the empty clause at level 0. *)
      title = "even_sum: 2x1+2x2+2x3 = 9 over [0,3]^3";
      vars = [| ("x1", 0, 3); ("x2", 0, 3); ("x3", 0, 3) |];
      cstrs = [ Eq ([ (2, 0); (2, 1); (2, 2) ], 9) ];
      min_depth = 3;
    };
    {
      (* Wider domains on the same parity trick: five levels, and at each one the first
         branch is refuted, the second is entered at the *same* trail positions, and it
         is refuted too -- the case a length-only watermark gets wrong. *)
      title = "reused_slots: 2x1+2x2+2x3 = 11 over [0,5]^3";
      vars = [| ("x1", 0, 5); ("x2", 0, 5); ("x3", 0, 5) |];
      cstrs = [ Eq ([ (2, 0); (2, 1); (2, 2) ], 11) ];
      min_depth = 5;
    };
    {
      (* Offset and negative domains, coefficients other than +-1: the expansion's
         constant is non-zero and every bound fact is several order literals from its
         declared bound (D-0010). Still UNSAT by parity, still needs to branch. *)
      title = "offset: 2x1-2x2+4x3 = 7, domains offset and negative";
      vars = [| ("x1", -2, 3); ("x2", 1, 5); ("x3", -3, 2) |];
      cstrs = [ Eq ([ (2, 0); (-2, 1); (4, 2) ], 7) ];
      min_depth = 1;
    };
    {
      (* A satisfiable model whose search fails before it succeeds: the SAT path has to
         retire the trace it wrote on the way (I-X2) rather than leave level-0 lines
         live at [conclusion], which [~audit:true] below turns into an exception. *)
      title = "sat_after_failures: x1+x2+x3=7, x2=x1+2, x3 <= x2, over [0,4]";
      vars = [| ("x1", 0, 4); ("x2", 0, 4); ("x3", 0, 4) |];
      cstrs =
        [
          Eq ([ (1, 0); (1, 1); (1, 2) ], 7);
          Eq ([ (1, 1); (-1, 0) ], 2);
          Le ([ (1, 2); (-1, 1) ], 0);
        ];
      min_depth = 2;
    };
  ]

(* ------------------------------------------------------- the independent oracle *)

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

let independent_check m (assignment : Search.assignment) =
  let n = Array.length m.vars in
  let assign = Array.make n 0 in
  List.iter (fun (v, value) -> assign.(Var.to_int v) <- value) assignment;
  let in_box = ref true in
  Array.iteri
    (fun i (_, lo, hi) -> if assign.(i) < lo || assign.(i) > hi then in_box := false)
    m.vars;
  !in_box && evaluate m.cstrs assign

(* --------------------------------------------------------------- the harness *)

let pack ~id (lin : Linear.t) =
  Propagator.pack ~id (module Linear : Propagator.S with type t = Linear.t) lin

let build_store m =
  Store.create
    ~names:(Array.map (fun (n, _, _) -> n) m.vars)
    ~domains:(Array.map (fun (_, lo, hi) -> Domain.make lo hi) m.vars)

(* An equality is two rows and two instances, each justifying against its own row
   (D-0011). An .opb line with `=` would count as two constraints for the `f` rule and
   shift every id, so the two halves are posted as separate `>=` rows. *)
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

(* ------------------------------------------------------------------- veripb *)

(* Which checker to run: lib/proof/checker.ml, shared with scripts/checker.sh.
   Every test module open-coded this search, and every copy resolved it differently --
   so a project-wide choice of checker lived in nine places and could silently mean a
   build nobody intended (M1-T18). [None] is a FAILURE at every
   call site below, never a skip. *)
let veripb_path () = Baguette_proof.Checker.find ()
let veripb = veripb_path ()

let read_file path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let write_file path s =
  let oc = open_out_bin path in
  output_string oc s;
  close_out oc

(* What the checker printed on the most recent [run_veripb]. M2-T14: an exit code alone
   cannot tell a JUDGEMENT from a parse error, and a negative control that accepts any
   non-zero exit is green the moment the file stops parsing -- which is exactly how the
   M2-L0 break lane came to pass on `:3:1: Expected number` under format 2.0. Every lane
   below that asserts a rejection also asserts what the rejection SAYS, off this. *)
let last_veripb_log = ref ""

(* [Some true] accepted, [Some false] rejected, [None] veripb is missing. *)
let run_veripb ~dir ~opb proof_text =
  match veripb with
  | None -> None
  | Some exe ->
      let pbp = Filename.concat dir "check.pbp" in
      let log = Filename.concat dir "check.log" in
      write_file pbp proof_text;
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote exe) (Filename.quote opb)
             (Filename.quote pbp) (Filename.quote log))
      in
      (last_veripb_log := try read_file log with _ -> "");
      Some (rc = 0)

(* ------------------------------------------- reading ids back out of a proof *)

let lines_of s = String.split_on_char '\n' s

let starts_with pre s =
  String.length s >= String.length pre && String.sub s 0 (String.length pre) = pre

let contains needle s =
  let n = String.length needle and m = String.length s in
  let rec go i = i + n <= m && (String.sub s i n = needle || go (i + 1)) in
  n = 0 || go 0

(* M2-T14. A negative control that accepts ANY non-zero exit is green the moment the
   file stops parsing, and a proof that does not parse says nothing whatever about the
   reasoning it contains. That is not hypothetical: the M2-L0 break lane in
   test_justify.ml once passed on `:3:1: Expected number` without the checker ever
   judging a derivation, which is the rule D-0020/D-0030 state outright.

   So every lane here that asserts a rejection also asserts WHAT the rejection says.
   Blanking a trace line into a tautology leaves the nogood underivable, so the rejection
   must be the RUP check, and the checker's wording is matched at FULL strength. The
   fragment "reverse unit propagation" is deliberately not what is matched: it is the
   least specific thing the checker says about this class, and it would equally match a
   RUP failure anywhere else in the proof. Measured 2026-09-18. *)
let rup_rejection_wordings =
  [
    ( "\"not implied by reverse unit propagation (RUP) from core and derived database\"",
      "not implied by reverse unit propagation (RUP) from core and derived database" );
  ]

(* Assert that the last rejection is the one named, not a parse error or a dangling
   label. [what] describes the judgement the lane expects. *)
let check_rejection_is ~tag ~what wordings =
  let out = !last_veripb_log in
  let hit = List.filter (fun (_, needle) -> contains needle out) wordings in
  check
    (Printf.sprintf
       "%s: %s -- the rejection is that JUDGEMENT in the checker's own words, not a \
        parse error"
       tag what)
    (hit <> []);
  if hit = [] then Printf.printf "       checker said: %s\n" (String.trim out)

(* Which rules mint a constraint id, in [Writer]'s own order (writer.ml calls [fresh]
   in exactly these). Everything else -- [#], [w], [del], [*], [output], [conclusion] --
   mints nothing, so walking the file with this counter reproduces the checker's
   numbering and lets a line be matched to the id the solver got back for it. *)
(* A 3.0 rule that yields an id is prefixed with its label, `@c7 rup ... ;` (D-0023),
   so the rule name is not always the start of the line. Splitting the label off keeps
   every predicate below reading one format or the other without knowing which -- and
   without it [mints_id] silently matches nothing under 3.0, which would make the
   blanking control blank NOTHING and then "fail" for a reason that has nothing to do
   with the trace. *)
let label_prefix line =
  if String.length line > 0 && line.[0] = '@' then
    match String.index_opt line ' ' with
    | Some i -> String.sub line 0 (i + 1)
    | None -> ""
  else ""

let strip_label line =
  let n = String.length (label_prefix line) in
  String.sub line n (String.length line - n)

let mints_id line =
  List.exists
    (fun p -> starts_with p (strip_label line))
    [ "pol "; "rup "; "red "; "solx "; "soli "; "obju " ]

(* Every rule line of the proof, as (id, text). *)
let numbered_rules ~n_model proof =
  let id = ref n_model in
  List.filter_map
    (fun line ->
      if mints_id line then (
        incr id;
        Some (!id, line))
      else None)
    (lines_of proof)

(* ------------------------------------------------- checking one line in isolation *)

(* A one-rule proof: load the model, state this constraint, conclude nothing. VeriPB
   accepts `conclusion NONE` and reports "VERIFIED NO CONCLUSION", which is exactly the
   question being asked -- is this line derivable from the model alone? -- with no
   search, no decisions and no other derived constraint in the database. *)
let standalone ~dir ~opb ~n_model rule_line =
  (* The wrapper is written in the same grammar as the line it wraps -- every rule
     terminated by `;` -- or the checker rejects the *wrapper* and the test reads that as
     the trace line failing. *)
  let t s = s ^ " ;" in
  run_veripb ~dir ~opb
    (String.concat "\n"
       [
         "pseudo-Boolean proof version 3.0";
         t (Printf.sprintf "f %d" n_model);
         rule_line;
         t "output NONE";
         t "conclusion NONE";
         t "end pseudo-Boolean proof";
         "";
       ])

(* ------------------------------------------- blanking the trace, keeping the ids *)

(* Replace [victims] (a predicate on the id a rule line was given) with a tautology over
   an existing variable. The replacement still mints an id, so every later [pol], [del]
   and [conclusion] reference stays correct and the checker's complaint, when it comes,
   is about the nogood rather than about a dangling id. *)
let blank_rules ~n_model ~victim ~taut proof =
  let id = ref n_model in
  String.concat "\n"
    (List.map
       (fun line ->
         if mints_id line then (
           incr id;
           (* Keep the label: under 3.0 it is the NAME later rules cite, so dropping it
              turns every later citation into a parse error and the control would then
              be green because the proof no longer parses. *)
           if victim !id then label_prefix line ^ taut else line)
         else line)
       (lines_of proof))

(* ---------------------------------------------------------------- one model *)

let run_model m =
  let tag = m.title in
  let expected = brute_force m in
  let expect_sat = expected <> None in
  let dir = Filename.temp_file "baguette_trace" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "model.opb" in
  let pbp = Filename.concat dir "model.pbp" in
  let store = build_store m in
  let encoding, ids = build_encoding m in
  let engine = build_engine m store ids in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ tag ] encoding oc;
  close_out oc;
  let n_model = Encoding.For_tests.n_constraints encoding in
  let oc = open_out pbp in
  (* audit:true puts invariant I-X2 under test. The level-0 trace lines are the one
     class of rule no [w] retires, so if [Search.solve] stopped deleting them
     [Writer.conclusion] would raise here rather than quietly shipping the leak. *)
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof encoding writer;
  (* M1-T31: no ambient row to install, so no thunk to fail. *)
  let ctx = Justify.create ~writer ~encoding in
  let trace = Trace.create ~history:true () in
  let entry_level = Store.level store in
  let outcome = Search.solve ~engine ~store ~ctx ~check:(independent_check m) ~trace () in
  close_out oc;
  let exit_level = Store.level store in
  let proof = read_file pbp in
  let rules = numbered_rules ~n_model proof in
  let trace_ids = Trace.emitted_ids trace in
  let is_trace id = List.mem id trace_ids in

  (* ---- the answer, from brute force, never hand-written *)
  (match outcome with
  | Search.Sat assignment ->
      check (tag ^ ": agrees with brute force (SAT)") expect_sat;
      check
        (tag ^ ": the solution independently satisfies the model (I-S1)")
        (independent_check m assignment)
  | Search.Unsat -> check (tag ^ ": agrees with brute force (UNSAT)") (not expect_sat));
  check (tag ^ ": decision level restored on return (I-S3)") (entry_level = exit_level);

  (* ---- the search went as deep as this model is here to make it go, and a branch
     really failed: no trace line means nothing below tests anything. *)
  (* A decision level is `# N` in a 2.0 proof and the comment `% level N` in a 3.0 one,
     which has no set-level rule (D-0024). Checking only for `# N` would make this
     vacuously FALSE under 3.0, so the check would fail rather than silently pass --
     but the neighbouring checks that count on the search having gone deep would then
     be running on an instance nobody had confirmed. Accept either spelling. *)
  check
    (Printf.sprintf "%s: the search reached depth %d" tag m.min_depth)
    (contains (Printf.sprintf "# %d" m.min_depth) proof
    || contains (Printf.sprintf "%% level %d" m.min_depth) proof);
  check (tag ^ ": a branch failed, so a trace was written") (List.length trace_ids > 0);

  (* ---- ordering (D-0018 point 4): no [w] appears before the last trace line, i.e.
     every line the nogood propagates along is still in the database when it is
     checked. Stated over the text because that is what the checker reads. *)
  let idx_of_last_trace =
    let id = ref n_model and best = ref (-1) in
    List.iteri
      (fun i line ->
        if mints_id line then (
          incr id;
          if is_trace !id then best := i))
      (lines_of proof);
    !best
  in
  let idx_of_first_wipe =
    let best = ref max_int in
    List.iteri
      (fun i line -> if starts_with "w " line && !best = max_int then best := i)
      (lines_of proof);
    !best
  in
  check
    (tag ^ ": D-0018.4 -- nothing is wiped before the trace is written")
    (idx_of_last_trace < idx_of_first_wipe);

  (* ---- the whole proof, for real. Never an xfail: this is the check M1-T13 exists
     to turn green, and a model here that cannot pass it is a bug, not a marker. *)
  (match run_veripb ~dir ~opb proof with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- I-X1 was NOT checked. Do not read this as a pass.\n"
        tag
  | Some ok ->
      check (tag ^ ": veripb accepts the branch proof (I-X1)") ok;
      if not ok then Printf.printf "  model:\n%s\n  proof:\n%s\n" (read_file opb) proof);

  (* ---- the discriminating check: each trace line on its own, against the .opb and
     nothing else. A trace line MUST verify that way (it is a consequence of one model
     row, with no decision in it); a nogood MUST NOT (it is true only under the
     decisions, which is why it needs the trace to be RUP at all). *)
  let bad_trace = ref [] and bad_nogood = ref [] in
  List.iter
    (fun (id, line) ->
      match standalone ~dir ~opb ~n_model line with
      | None -> ()
      | Some ok ->
          if is_trace id then (if not ok then bad_trace := (id, line) :: !bad_trace)
          else if ok then bad_nogood := (id, line) :: !bad_nogood)
    rules;
  check
    (Printf.sprintf "%s: all %d trace lines verify standalone against the .opb" tag
       (List.length trace_ids))
    (!bad_trace = []);
  List.iter
    (fun (id, line) -> Printf.printf "  not standalone-valid: id %d  %s\n" id line)
    !bad_trace;
  (* The mirror half of that check is only meaningful on a *satisfiable* model. In an
     UNSAT one the model rows are jointly contradictory, so every clause whatsoever is
     entailed by them and whether veripb happens to reach one by unit propagation
     measures the checker's luck, not our proof. On a satisfiable model a nogood is a
     real restriction on the solution set that only the decisions justify, and it must
     not check standalone -- if it did, the trace above would not be what makes it
     reachable and this file would be testing nothing. *)
  if expect_sat then (
    check
      (tag ^ ": every nogood needs the trace -- none is standalone-RUP")
      (!bad_nogood = []);
    List.iter
      (fun (id, line) ->
        Printf.printf "  unexpectedly standalone-valid nogood: id %d  %s\n" id line)
      !bad_nogood);

  (* ---- and the negative control: blank every trace line into a tautology, keeping
     all the ids, and the checker must refuse. If this passes, the trace is decoration
     and every check above was measuring something else. *)
  let name0, lo0, _ = m.vars.(0) in
  let taut =
    Printf.sprintf "rup +1 %s_ge_%d +1 ~%s_ge_%d >= 1 ;" name0 (lo0 + 1) name0 (lo0 + 1)
  in
  let blanked = blank_rules ~n_model ~victim:is_trace ~taut proof in
  (match run_veripb ~dir ~opb blanked with
  | None -> ()
  | Some ok ->
      check (tag ^ ": with the trace blanked out, veripb rejects the proof") (not ok);
      if ok then Printf.printf "  blanked proof still verified:\n%s\n" blanked
      else
        check_rejection_is ~tag
          ~what:
            "with the trace blanked out the nogood is not reachable by unit propagation"
          rup_rejection_wordings);

  List.iter
    (fun f -> try Sys.remove f with _ -> ())
    [ opb; pbp; Filename.concat dir "check.pbp"; Filename.concat dir "check.log" ];
  (try Sys.rmdir dir with _ -> ());
  (proof, n_model)

(* --------------------------------- the hole and the settle (M1-T56, M1-T57) *)

(* Two things this file could not see before, both found by M1-T44 and both about
   [Trace.claims] reading [Store.entry]'s [now]:

   - **M1-T56.** A removal strictly inside the interval moves no bound, and [claims]
     wrote no line for it on the premise that "M1 is bounds-only". [int_ne] has punched
     such holes since M1-T9. The claim is a two-literal clause rather than a literal,
     which is the only reason it was ever thought impossible in the order encoding.

   - **M1-T57.** [Domain.set_lo] settles past holes, so the recorded bound can be
     strictly stronger than the propagator's facts derive (D-0035, I-X9), and the line
     claimed the recorded one from those facts alone.

   The models above cannot reach either: they are [Linear]/[Lin_eq] only, so no hole is
   ever punched. These two come through the FlatZinc front end because the whole point is
   [int_ne] interacting with a bounds propagator, and writing that by hand here would be
   writing the interaction rather than testing it. They are the same sources as
   test/models/trace_settle_sat.fzn and test/models/trace_settle_holes_sat.fzn -- kept
   here as well, not referenced by path, so this binary tests what it says it tests when
   run from anywhere.

   What makes them detectors rather than decoration: both are **satisfiable**, and the
   pre-M1-T57 line is *violated by the model's own solution*. root_hole_unsat.fzn has the
   same defect at the root and verified anyway, because in an UNSAT model every clause is
   entailed and the checker re-derived the missing hole from the .opb's big-M rows on its
   own. That is what made the defect invisible across ~111k runs, and it is why
   [pre_fix_rejected] below is the check that matters most in this section. *)

module F = Baguette_flatzinc

type fzn_case = {
  fzn : string; (* the model's name in test/models/, for the messages *)
  source : string;
  (* The exact bytes of the two lines under test. Quoted from a run, as the [chain]
     byte contract above is, and for the same reason: a shared idea of what a line
     means is worth nothing until someone writes the bytes down. *)
  hole_line : string;
  settle_line : string;
  (* The literal M1-T57 adds to [settle_line]: the fact behind the hole the settle
     walked over. Removing it from the line reconstructs exactly what this module
     emitted before the fix, which must not verify. *)
  settle_hole_fact : string;
  (* How many trace lines are NOT consequences of one model row on their own. A settle's
     line is RUP against the *hole's* line, which is a line this module wrote itself --
     so docs/PROOF-FORMAT.md section 4's "a trace line must verify [standalone]" does not
     hold for it, and this number says so per model rather than leaving the weaker
     property unstated. It is 0 where the checker can still re-derive the single hole
     from the .opb by itself and 1 where two holes in a row put that out of its reach. *)
  needs_prefix : int;
}

let fzn_cases =
  [
    {
      fzn = "trace_settle_sat";
      source =
        {|
var 2..3: y :: output_var;
var 0..4: x :: output_var;
var 0..4: w :: output_var;
var 0..1: z :: output_var;
constraint int_ne(x, y);
constraint int_lin_le([-1,-1],[x,w],-4);
constraint int_lin_le([1,-1],[w,y],0);
constraint int_lin_le([1,-1],[x,z],2);
constraint int_lin_le([1,-1],[z,y],-2);
solve satisfy;
|};
      (* x <> 2, under the decision y = 2. Two claim literals, one negated fact. *)
      hole_line = "rup +1 ~x_ge_2 +1 x_ge_3 +1 y_ge_3 >= 1 ;";
      (* lo(x) asked for 2 and settled to 3. `w_ge_3` is the propagator's own fact
         ("w <= 2") negated; `y_ge_3` is the hole's. *)
      settle_line = "rup +1 x_ge_3 +1 w_ge_3 +1 y_ge_3 >= 1 ;";
      settle_hole_fact = "+1 y_ge_3 ";
      needs_prefix = 0;
    };
    {
      fzn = "trace_settle_holes_sat";
      source =
        {|
var 2..4: y :: output_var;
var 0..5: x :: output_var;
var 0..4: w :: output_var;
var 0..2: z :: output_var;
var 3..3: p :: output_var;
constraint int_ne(x, y);
constraint int_ne(x, p);
constraint int_lin_le([-1,-1],[x,w],-4);
constraint int_lin_le([1,-1],[w,y],0);
constraint int_lin_le([1,-1],[x,z],2);
constraint int_lin_le([1,-1],[z,y],-2);
solve satisfy;
|};
      (* The level-1 hole. The root one, `~x_ge_3 \/ x_ge_4`, has no facts at all
         because p is at both its declared bounds; it is checked by the
         standalone/prefix sweep below rather than quoted twice. *)
      hole_line = "rup +1 ~x_ge_2 +1 x_ge_3 +1 y_ge_3 >= 1 ;";
      (* Settled over BOTH holes, 2 and 3, so lo(x) landed on 4. The hole at 3
         contributed no fact, which is why only one literal is added here. *)
      settle_line = "rup +1 x_ge_4 +1 w_ge_3 +1 y_ge_3 >= 1 ;";
      settle_hole_fact = "+1 y_ge_3 ";
      needs_prefix = 1;
    };
  ]

(* Like [standalone], but with [prefix] (trace lines, in file order, labels stripped)
   stated first. That is the honest form of the D-0018 property once a settle exists: a
   trace line is RUP against the model rows *and the trace lines this module already
   wrote*, and nothing else -- no decision, no nogood, no conflict line.

   Labels are stripped from every line including the one under test, because a subset of
   a proof's rules carries a subset of its auto-numbered [@cN] names and re-stating
   `@c20` as the checker's own `@c19` is a duplicate-name parse error, which would make
   this whole check fail for a reason that has nothing to do with the trace. Nothing
   here cites anything by name, so the names are not needed. *)
let standalone_after ~dir ~opb ~n_model ~prefix rule_line =
  let t s = s ^ " ;" in
  run_veripb ~dir ~opb
    (String.concat "\n"
       ([ "pseudo-Boolean proof version 3.0"; t (Printf.sprintf "f %d" n_model) ]
       @ List.map strip_label prefix
       @ [
           strip_label rule_line;
           t "output NONE";
           t "conclusion NONE";
           t "end pseudo-Boolean proof";
           "";
         ]))

let run_fzn c =
  let tag = c.fzn in
  let dir = Filename.temp_file "baguette_trace_fzn" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "model.opb" in
  let pbp = Filename.concat dir "model.pbp" in
  let m = F.Builder.of_string ~file:tag c.source in
  let comp = F.Compile.compile m in
  let store = comp.F.Compile.store in
  let encoding = comp.F.Compile.encoding in
  let engine = comp.F.Compile.engine in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ tag ] encoding oc;
  close_out oc;
  let n_model = Encoding.For_tests.n_constraints encoding in
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = Justify.create ~writer ~encoding in
  let trace = Trace.create ~history:true () in
  (* I-S1 the same way bin/main.ml does it: the model re-checks the assignment, the
     propagators are not trusted. [Compile] builds the store in [Model.vars] order, which
     is the promise that makes this index-for-index. *)
  let independent (a : Search.assignment) =
    let values = Array.make (F.Model.nvars m) 0 in
    List.iter (fun (v, value) -> values.(Var.to_int v) <- value) a;
    F.Model.check_assignment m values
  in
  let outcome = Search.solve ~engine ~store ~ctx ~check:independent ~trace () in
  close_out oc;
  let proof = read_file pbp in
  let rules = numbered_rules ~n_model proof in
  let trace_ids = Trace.emitted_ids trace in
  let is_trace id = List.mem id trace_ids in

  (match outcome with
  | Search.Sat a ->
      check
        (tag ^ ": the solution independently satisfies the model (I-S1)")
        (independent a)
  | Search.Unsat ->
      incr failures;
      Printf.printf
        "FAIL %s: answered UNSATISFIABLE, but this model is satisfiable -- the checks \
         below would then all be about the wrong instance\n"
        tag);
  check (tag ^ ": a branch failed, so a trace was written") (List.length trace_ids > 0);

  (* ---- I-S4, on a real run. Both models settle over a hole, so both must record at
     least one citation: a settle line resting on the hole line M1-T56 wrote. A zero here
     would make the verdict below vacuous, which is the one way this gate could pass
     forever while I-S4 was false, so it is asserted first and separately. *)
  let cites = Trace.citations trace in
  check
    (Printf.sprintf "%s: I-S4 -- a settle line cites a hole line (%d edge(s))" tag
       (List.length cites))
    (cites <> []);
  check
    (tag ^ ": I-S4 -- every edge names two lines this module wrote")
    (List.for_all
       (fun (c : Trace.citation) -> is_trace c.Trace.citing && is_trace c.Trace.cited)
       cites);
  let viol = Trace.i_s4_violations trace in
  check
    (tag ^ ": I-S4 -- every cited hole line is live and no deeper than its citer")
    (viol = []);
  List.iter (fun m -> Printf.printf "     %s\n" m) viol;

  (* ---- M1-T56 and M1-T57, as bytes. The hole's line did not exist before M1-T56;
     the settle's line existed without its last literal and was false. *)
  check
    (tag ^ ": M1-T56 -- the interior hole gets its own line, " ^ c.hole_line)
    (contains c.hole_line proof);
  check
    (tag ^ ": M1-T57 -- the settled bound cites the hole's reason, " ^ c.settle_line)
    (contains c.settle_line proof);

  (* ---- the whole proof. This is the check the two models exist for: before M1-T57
     VeriPB 3.0.2 refused the settle line outright. *)
  (match run_veripb ~dir ~opb proof with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- I-X1 was NOT checked. Do not read this as a pass.\n"
        tag
  | Some ok ->
      check (tag ^ ": veripb accepts the proof (I-X1)") ok;
      if not ok then Printf.printf "  model:\n%s\n  proof:\n%s\n" (read_file opb) proof);

  (* ---- every trace line, against the .opb plus the trace lines before it. That is
     the D-0018 property in the form that survives a settle: a settle's line is RUP
     against the *hole's* line, which this module wrote itself, so "one model row" is
     too narrow for it while "the whole proof" would be too wide to mean anything. No
     decision, no nogood and no conflict line is ever in the prefix.

     The mirror half is deliberately NOT the same question. A nogood *must* be RUP once
     the trace is in the database -- that is the entire claim of D-0018 -- so it is
     checked against the .opb ALONE, where it must fail. Asking it against the trace as
     well would assert the opposite of the design and would have this section reporting
     a defect every time the module worked. *)
  let bad_trace = ref [] and bad_nogood = ref [] in
  let prefix = ref [] in
  List.iter
    (fun (id, line) ->
      if is_trace id then (
        (match standalone_after ~dir ~opb ~n_model ~prefix:(List.rev !prefix) line with
        | None -> ()
        | Some ok -> if not ok then bad_trace := (id, line) :: !bad_trace);
        prefix := line :: !prefix)
      else
        match standalone ~dir ~opb ~n_model line with
        | None -> ()
        | Some ok -> if ok then bad_nogood := (id, line) :: !bad_nogood)
    rules;
  check
    (Printf.sprintf "%s: all %d trace lines verify against the .opb and the trace so far"
       tag (List.length trace_ids))
    (!bad_trace = []);
  List.iter
    (fun (id, line) ->
      Printf.printf "  not valid even with the trace before it: %d  %s\n" id line)
    !bad_trace;
  check
    (tag ^ ": no non-trace rule is RUP from the .opb alone -- the trace is load-bearing")
    (!bad_nogood = []);
  List.iter
    (fun (id, line) -> Printf.printf "  unexpectedly standalone-valid: %d  %s\n" id line)
    !bad_nogood;

  (* ---- and how many of those lines are NOT consequences of one model row on their
     own. PROOF-FORMAT section 4 says a trace line must verify standalone; a settle's
     line rests on the hole's line and does not, and this counts them rather than
     leaving the deviation unrecorded. The count is per model and asserted exactly:
     drifting either way is a change in what the trace rests on. *)
  let not_standalone =
    List.filter
      (fun (id, line) ->
        is_trace id
        &&
        match standalone ~dir ~opb ~n_model line with Some ok -> not ok | None -> false)
      rules
  in
  check
    (Printf.sprintf "%s: exactly %d trace line(s) need an earlier trace line (got %d)" tag
       c.needs_prefix (List.length not_standalone))
    (List.length not_standalone = c.needs_prefix);

  (* ---- the detector. Take the settle line as emitted, delete the hole fact M1-T57
     added, and the result must be refused even with the whole trace in front of it: it
     is the pre-fix line, and it is false in a model that has a solution. The removal is
     asserted to have changed something first -- a no-op edit would make this check pass
     by testing the correct line twice. *)
  let pre_fix =
    let n = String.length c.settle_hole_fact in
    let rec go i =
      if i + n > String.length c.settle_line then c.settle_line
      else if String.sub c.settle_line i n = c.settle_hole_fact then
        String.sub c.settle_line 0 i
        ^ String.sub c.settle_line (i + n) (String.length c.settle_line - i - n)
      else go (i + 1)
    in
    go 0
  in
  check
    (tag ^ ": the pre-M1-T57 line is a different line from the one emitted")
    (not (String.equal pre_fix c.settle_line));
  (match standalone_after ~dir ~opb ~n_model ~prefix:(List.rev !prefix) pre_fix with
  | None -> ()
  | Some ok ->
      check
        (tag ^ ": without the hole's fact the settle line is REFUSED, " ^ pre_fix)
        (not ok));

  (* ---- the negative control: blank every trace line into a tautology and the proof
     must fail. Without this, everything above could be measuring a decorative trace. *)
  let taut = "rup +1 x_ge_1 +1 ~x_ge_1 >= 1 ;" in
  let blanked = blank_rules ~n_model ~victim:is_trace ~taut proof in
  (match run_veripb ~dir ~opb blanked with
  | None -> ()
  | Some ok ->
      check (tag ^ ": with the trace blanked out, veripb rejects the proof") (not ok);
      if ok then Printf.printf "  blanked proof still verified:\n%s\n" blanked
      else
        check_rejection_is ~tag
          ~what:
            "with the trace blanked out the nogood is not reachable by unit propagation"
          rup_rejection_wordings);

  List.iter
    (fun f -> try Sys.remove f with _ -> ())
    [ opb; pbp; Filename.concat dir "check.pbp"; Filename.concat dir "check.log" ];
  try Sys.rmdir dir with _ -> ()

(* ------------------------------------------------ the byte-level contract *)

(* D-0009's lesson, applied: a shared idea of what a line *means* is worth nothing
   unless someone writes down the bytes. These are the exact lines the [chain] model's
   failing branch emits -- the claim literal, the negated reason literals, the nogood --
   quoted from a run rather than reconstructed. If the shape of a trace line changes,
   this is where it is noticed, and a deliberate change to it belongs in
   docs/PROOF-FORMAT.md before it belongs here. *)
let byte_contract proof =
  let expect what line =
    check (Printf.sprintf "chain bytes: %s -- %s" what line) (contains line proof)
  in
  (* Root prunings: b >= 1 from b - a = 1 with a at its declared lo (no literal for a
     declared bound, so the clause is a unit), then c >= 2 given b >= 1. *)
  expect "a root pruning, no facts to negate" "rup +1 b_ge_1 >= 1 ;";
  expect "a root pruning with one fact" "rup +1 c_ge_2 +1 ~b_ge_1 >= 1 ;";
  (* Under the decision a <= 0: b <= 1 because a <= 0, then c <= 2 because b <= 1.
     The decision literal appears *negated into the tail*, never as a claim. *)
  expect "a pruning under the decision" "rup +1 ~b_ge_2 +1 a_ge_1 >= 1 ;";
  expect "the pruning that follows it" "rup +1 ~c_ge_3 +1 b_ge_2 >= 1 ;";
  (* The conflict's own reason line (D-0018 point 3), then the nogood. *)
  expect "the conflict's reason line" "rup +1 a_ge_1 +1 b_ge_2 +1 c_ge_3 >= 1 ;";
  expect "the nogood over the negated decision" "rup +1 a_ge_1 >= 1 ;";
  (* Order: the whole trace, then the conflict line, then the nogood, then the wipe. *)
  let ls = lines_of proof in
  (* Substring, not whole-line: a 3.0 rule carries a `@cN ` label in front of it. *)
  let pos_if f =
    let best = ref (-1) in
    List.iteri (fun i l -> if !best < 0 && f l then best := i) ls;
    !best
  in
  let pos needle = pos_if (fun l -> contains needle l) in
  let p_trace = pos "rup +1 ~c_ge_3 +1 b_ge_2 >= 1 ;" in
  let p_conflict = pos "rup +1 a_ge_1 +1 b_ge_2 +1 c_ge_3 >= 1 ;" in
  let p_nogood = pos "rup +1 a_ge_1 >= 1 ;" in
  (* The backtrack. `w 1` in 2.0; in 3.0 there is no wipe rule and the backtrack is the
     explicit deletion the writer emits in its place (D-0024). Either way it is the
     first retiring line in the file, and D-0018 point 4 is that nothing is retired
     before the nogood is written -- which is the property under test here and is
     unchanged by the format. *)
  let p_wipe =
    pos_if (fun l ->
        let l = String.trim l in
        l = "w 1" || (String.length l >= 4 && String.sub l 0 4 = "del "))
  in
  check "chain bytes: trace, then conflict line, then nogood, then the backtrack"
    (p_trace >= 0 && p_trace < p_conflict && p_conflict < p_nogood && p_nogood < p_wipe)

(* ================================================================= I-X10's gate =====

   M1-T61. I-X10 says every trace line is RUP against the .opb plus the lines already on
   the page, and that this holds because **every M1 pruning follows from a single model
   constraint** whose rows unit-propagate the claim once the line's own facts are assumed.
   That is a property of the propagator set that happens to exist, not of the encoding,
   and it went unstated for a whole milestone.

   The two checks below are deliberately different in kind, because the property has two
   ways of failing and only one of them is about proof text.

   The trap this file's other lanes cannot cover: they exercise the propagators that
   EXIST. That is exactly why nobody noticed the property -- a suite that only ever runs
   Linear and Ne cannot report that Linear and Ne are special. So (a) watches the set
   itself for new arrivals, and (b) watches the checker's verdict on a pruning shape no
   current propagator emits.

   D-0040 has the measurements and the consequence for M4. *)

let rec find_up dir marker depth =
  if depth <= 0 then None
  else if Sys.file_exists (Filename.concat dir marker) then Some dir
  else
    let parent = Filename.dirname dir in
    if String.equal parent dir then None else find_up parent marker (depth - 1)

(* Same cwd-relative walk the model suites use (test_flatzinc.ml, test_output.ml), so
   `dune runtest --root .` from a worktree finds the tree. An out-of-tree --build-dir
   cannot, which CLAUDE.md already says not to use. *)
let repo_root =
  let marker = Filename.concat "lib" (Filename.concat "core" "propagator.ml") in
  match find_up (Sys.getcwd ()) marker 12 with
  | Some d -> Some d
  | None -> find_up (Filename.dirname Sys.executable_name) marker 12

(* How a propagator family discharges I-X10.

   [Single_row]      its pruning follows from ONE model constraint, whose rows
                     unit-propagate the claim given the line's own facts. The trace line
                     is then RUP with no help, and I-X10 holds for it.
   [Needs_derivation] it counts several constraints, or rests on a structure the .opb does
                     not carry. It MUST emit an explicit pol/ia deriving its pruning
                     before its trace line (D-0027 permits the cutting planes; D-0040
                     records that this is all `all_different` needs), or force the direct
                     encoding (D-0019 point 3). No such propagator exists yet.
   [Prunes_nothing]  not a pruner, so I-X10 has nothing to say about it. *)
type ix10_class = Single_row | Needs_derivation | Prunes_nothing

let ix10_table =
  [
    ("linear.ml", Single_row);
    ("lin_eq.ml", Single_row);
    ("ne.ml", Single_row);
    ("int_le.ml", Single_row);
    ("int_lt.ml", Single_row);
    ("int_eq.ml", Single_row);
    ("bool2int.ml", Single_row);
    (* M2-L12/D-0052: bool_clause.ml, widened to general order literals and renamed. The
       classification is UNCHANGED and that is the point of re-reading it here: a clause
       over order literals is still one constraint whose rows unit-propagate the claim,
       whether that constraint is a model row the front end posted or a learned one
       [Learned.introduce] put on the page. What the widening DID add is a lifetime
       condition -- a learned constraint is on the page only while lib/core/retention.ml
       holds it -- and that is I-X3's business, guarded by [Retention.cite], not
       I-X10's. *)
    ("clause.ml", Single_row);
    (* M2-L13/D-0054: the slack propagator for a learned PB row, of which clause.ml is
       now the degree-1 face. Single_row, and the classification is worth spelling out
       because it is the first one where a SECOND kind of .opb row takes part.

       The pruning follows from ONE constraint -- the learned row, put on the page by
       [Pb_analysis.introduce] with its [pol] derivation behind it -- and the trace line
       is RUP against it with no explicit derivation emitted ahead. What the checker's
       own unit propagation also uses is the ORDER-ENCODING LADDER rows of the variable
       being pruned, because lib/core/prop/pb.ml folds the ladder into a rung's effective
       coefficient. Those are not a second constraint in I-X10's sense: they are the
       .opb's encoding of the variable itself (D-0028, docs/PROOF-FORMAT.md section 3),
       written before the first decision and retired by nothing, and the same standing
       lib/core/ladder.ml's lift relies on. So there is nothing to derive and nothing to
       order, which is what Single_row means.

       The LIFETIME condition of clause.ml's note applies here too and more strongly: a
       learned PB row is on the page only while lib/core/retention.ml holds it.
       [Search.register_learned_pb] cites it. That is I-X3's business, not I-X10's. *)
    ("pb.ml", Single_row);
    (* Not a propagator: it renders bound-fact chains for a reason another propagator
       already justified, so it introduces no pruning of its own. *)
    ("order_reason.ml", Prunes_nothing);
    (* D-0340: not a propagator. It names the windows cumulative_energy.ml's energy rules
       try (the scan or the Theta-tree, the same windows); every pruning is
       cumulative_energy.ml's, made through its own derivation. *)
    ("cumulative_detect.ml", Prunes_nothing);
    (* M3-T4: the reification dispatcher. It owns no propagation -- it reads the
       reifier and calls one of three author-supplied pieces, each of which is an
       ordinary propagator that changes domains under its own justification. There is
       no pruning here for I-X10 to have an opinion about; the two authors below are
       where the question is answered. *)
    ("reif.ml", Prunes_nothing);
    (* M3-T2: b <-> (sum a x <= c). Single_row, and for the plainest possible reason:
       every pruning is [Linear]'s, over ONE of the two big-M rows
       [Encoding.add_int_lin_le_reif_rows] posts for the reified constraint, and the
       trace line is RUP against that row with the line's own facts -- the reifier's
       fact included, which is what makes the big-M term vanish. That includes the
       prunings OF the reifier: dis-entailment is FWD's own bound push on FWD's own
       reifier term, and entailment is BWD's. No second constraint takes part, and
       nothing is derived ahead of the line. *)
    ("reif_lin_le.ml", Single_row);
    (* M3-T2: b <-> (sum a x = c), and int_ne_reif, its inverted literal. Single_row in
       exactly the sense [ne.ml] is: one model constraint, several rows. The equality
       side prunes from the guarded LE or GE row; the disequality side and the
       entailment push are nogoods that are RUP against the guarded A/B pair -- which is
       [Encoding.expand_int_lin_ne]'s own pair with a guard term, i.e. the same
       "one constraint, two rows over an .opb-only auxiliary" standing [ne.ml] has had
       since M1-T9. Nothing here counts two constraints and nothing emits a derivation
       ahead of its trace line. *)
    ("reif_lin_eq.ml", Single_row);
    (* M4-T4b: int_times, int_div, int_abs. Single_row, in exactly reif_lin_le.ml's sense:
       every pruning is [Linear]'s over ONE of the guarded rows lib/flatzinc/compile.ml
       posts for the constraint, and the trace line is RUP against that row with the line's
       own facts -- the guard Booleans' facts included, which is what makes the big-M term
       vanish. No second constraint takes part and nothing is derived ahead of the line. *)
    ("arith.ml", Single_row);
    (* M4-T3: array_int_element. Single_row on the Ne precedent -- "one model constraint"
       is a rule about the CONSTRAINT, not the row count. array_int_element is one
       constraint posted as 2n rows, the way int_lin_ne is one posted as two big-M rows
       whose selector the checker's own unit propagation fills in. Negate an index
       pruning: one row plus the result's ladder refutes it. Negate a result pruning:
       each disagreeing position is excluded by its own row and the index's ladder has
       nothing left. MEASURED for the result side -- it has no direct encoding, so
       Trace.derive_ahead never fired for it -- and, since M7-T17 (D-0082) moved the
       trigger onto the propagator and element never sets it, for the INDEX side too:
       all seven element models plus a scene
       built to defeat it verify with nothing written ahead of their lines (I-S4/D-0039:
       RUP against the .opb plus EARLIER TRACE LINES, not a second model constraint).
       M7-T25 (D-0101): the PRUNINGS stay Single_row. The empty-index CONFLICT now
       carries its facts under a decision and is made under [Store.deriving_ahead], so
       its derivation is written ahead of `rup ~facts >= 1` -- cumulative's conflict
       arrangement. Measured: that line is also RUP in sequence without the pol (one
       live position's rows, the index ladder and the earlier removal lines), on the
       suite and 1500 bench/fuzz elem seeds; the pol is there so it need not be. *)
    ("element.ml", Single_row);
    (* M4-T1: all_different_int. THE FIRST [Needs_derivation] FAMILY, and the one the
       classification above was written in anticipation of.

       A Hall-interval pruning counts: it rests on one at-least-one line per Hall
       variable and one at-most-one line per Hall value, recovered from the pairwise
       disequality rows lib/proof/encoding.ml's [add_all_different] posts. Its trace line
       is therefore NOT RUP against the .opb alone -- D-0040 measured 3.0.2 refusing
       exactly that shape, and [test_ix10_derive_ahead] below re-measures it on this
       propagator's own output rather than on a hand-written analogue.

       What discharges I-X10 for it is lib/core/trace.ml's [derive_ahead]: the
       cutting-planes derivation goes on the page immediately before the line, so the
       line is RUP in sequence. D-0040's sentence, implemented. *)
    ("alldiff.ml", Needs_derivation);
    (* M7-T16: global_cardinality. [Needs_derivation], for all_different's reason and
       one more.

       Its pruning counts ACROSS values: one at-least-one per confined variable and one
       counting row per cover value of the interval, summed. That is several model
       constraints by any reading, so the trace line is not RUP against the .opb alone
       and lib/core/trace.ml's [derive_ahead] is what discharges I-X10 for it, exactly
       as for alldiff.ml.

       The extra reason is worth recording because it is not alldiff's. gcc's derivation
       leans on BOUND FACTS that no unit line states -- a decision is not an assumption
       in this format -- so the chains it sums leave those bounds in the row as literals
       (D-0077). The line it writes is therefore `the pruning \/ ~the bounds it read`,
       which is RUP only in sequence, after the pol that derives it. A future reading of
       this row as Single_row on the grounds that "the counting rows are two" would be
       wrong on both counts. *)
    ("gcc.ml", Needs_derivation);
    (* M4-T9: array_int_maximum / array_int_minimum (D-0095). Single_row on the clause.ml
       precedent, and literally: the .opb holds the disjunction as one clause per
       threshold v, C_v = ~[m >= v] \/ [x_1 >= v] \/ ... \/ [x_n >= v], and every pruning
       and conflict this instance reports cites exactly one C_v, restated. The m >= x_i
       half is [Linear]'s rows. test_prop.ml measures the honest R3 line accepted and the
       same line refused on an .opb without the C_v rows. *)
    ("maxmin.ml", Single_row);
    (* M4-T10 (D-0096): cumulative. [Needs_derivation], for gcc's reason with a
       coefficient per task: a time-table push sums the time point's capacity row with
       an at-least-one per compulsory task and a free ladder chain per other task, and
       "an indicator is never negative" is the ladder, which unit propagation cannot sum.
       Measured in D-0096 (four tasks, two of them neither compulsory nor the target: the
       bare line is refused) and on the scene below. With unit capacity and resources
       the lines are often RUP anyway once their full tails are on them -- measured, not
       a reason to reclassify. *)
    ("cumulative.ml", Needs_derivation);
    (* M25-gap-T3 (D-0322): the energy rules behind the time-table, the same family in a
       second file. [Needs_derivation] for the same reason at a larger scale: an overload
       or an edge-finding push sums the capacity rows of a whole window with the ladder
       chains that telescope each task's indicators, and no single row propagates it.
       Measured on the scene below (three tasks without a compulsory part: the bare line
       `z >= 4` is refused). Every inference is made under [Store.deriving_ahead]. *)
    ("cumulative_energy.ml", Needs_derivation);
    (* M7-T28 (D-0146): regular. Single_row in element.ml's sense -- one constraint,
       several rows (exactly-one per layer, START, ACCEPT, the forward rows) -- plus the
       backward-chain lemmas [Encoding.start_proof] derives before search, which are
       "lines already on the page" in I-X10's own wording. Every pruning (a state flag
       killed forward or backward, a letter value with no live edge, a flag fixed by its
       layer) is one rup with its bound facts on the tail; measured on the checker before
       the module existed (D-0146 section 4) and by its mutation lanes. D-0151 section 1
       moved the tails onto the LETTERS: where a line cited a dead flag it now cites the
       tail of that flag's own earlier trace line, so a line is RUP against the rows, the
       lemmas and those lines -- still lines already on the page, still one rup each.
       Measured on 60 random scenes before the OCaml (bench/regular_spike/probe_letters.sh). *)
    ("regular.ml", Single_row);
    (* M7-T28 (D-0151 section 2): inverse. Single_row in the plainest sense -- a channel
       pruning, g_j <> i because j is out of dom(f_i), is RUP from ONE channel pair CH'(j,i)
       once the fact excluding j is assumed (a hole cited through its remover, as element.ml
       and regular.ml do). Measured in D-0146 section 7.2 before the module existed. The
       all_different instances an inverse posts beside it (stage 2) are alldiff.ml's and
       keep its Needs_derivation; their pairwise rows are root lemmas. *)
    ("inverse.ml", Single_row);
    (* M7-T28 (D-0159, D-0170): member, over at most six rows per position since M7-T34
       (four bound clauses and two big-M rows over the declared overlap).
       A line that only compares bounds is one rup against them (a selector death by
       disjoint bounds, the last selector set by OR, a bound carried under a set selector,
       a value of y every live position excludes by a bound). A line whose argument walks
       a HOLE is not: the rows propagate no rung of a ladder, so the threshold lemmas
       R+/R- that carry a bound across are written AHEAD of it (a selector death across
       holes, a hole carried under a set selector, a value of y one live position excludes
       by a hole), and so is the gap shape of D-0159 (two or more such positions, a case
       split per selector: one lemma per position and the OR row, summed and divided).
       All made under [Store.deriving_ahead]; [test_ix10_derive_ahead] drives the gap
       shape and test_mutation.ml's member-chase lanes the lemmas. *)
    ("member.ml", Needs_derivation);
    (* M18-coverage-T1 (D-0206): table. Single_row in regular.ml's sense -- one
       constraint, several rows (ALO and one DEF_t per tuple). Every pruning is one rup
       with its facts on the tail: a tuple's death against DEF_t and the bound or the
       hole's own line, a selector set by ALO, x pushed by DEF_t under a set selector, a
       value with no live tuple against every DEF_t through x's ladder and ALO; a dead
       tuple is cited through the tail of its own earlier trace line (D-0151), a line
       already on the page. test_mutation.ml's table lanes are the load-bearing claims. *)
    ("table.ml", Single_row);
    (* M18-coverage-T3 (D-0217): circuit. Needs_derivation: a PREVENT pruning (the arc
       from a chain's end back to its start) and a closed short cycle's conflict rest on
       the subtour cut, n-1 or fewer MTZ rows summed and divided by n, which unit
       propagation over the rows does not reach once the positions are not pinned. Made
       under [Store.deriving_ahead], so Trace writes the `pol` ahead of the line. The
       position prunings (H) and the restrictions (R) are single-row `rup`s. test_
       mutation.ml's circuit lanes are the load-bearing claims (cut-truncated refused). *)
    ("circuit.ml", Needs_derivation);
  ]

(* (a) CLOSURE. OCaml cannot reflect over its own modules, so the only way to notice a
   new propagator family is to read the directory. Adding lib/core/prop/all_different.ml
   reddens this until someone classifies it -- which is the "visible event" I-X10 exists
   to create. Without this check, I-X10 is a sentence rather than a gate. *)
let test_ix10_closure () =
  match repo_root with
  | None ->
      check "I-X10 closure: the repository root was found" false;
      ()
  | Some root ->
      let dir =
        Filename.concat root (Filename.concat "lib" (Filename.concat "core" "prop"))
      in
      let on_disk =
        Sys.readdir dir |> Array.to_list
        |> List.filter (fun f -> Filename.check_suffix f ".ml")
        |> List.sort compare
      in
      check "I-X10 closure: lib/core/prop/ was read and is not empty" (on_disk <> []);
      let classified = List.map fst ix10_table in
      let unclassified = List.filter (fun f -> not (List.mem f classified)) on_disk in
      let stale = List.filter (fun f -> not (List.mem f on_disk)) classified in
      if unclassified <> [] then
        Printf.printf
          "     unclassified against I-X10: %s\n\
          \     -- a new propagator family arrived. Decide whether its pruning follows\n\
          \     from ONE model constraint (Single_row) or needs an explicit pol/ia ahead\n\
          \     of its trace line (Needs_derivation). See docs/INVARIANTS.md I-X10 and\n\
          \     docs/DECISIONS.md D-0040.\n"
          (String.concat ", " unclassified);
      if stale <> [] then
        Printf.printf "     classified but gone from disk: %s\n"
          (String.concat ", " stale);
      check "I-X10 closure: every module in lib/core/prop/ is classified"
        (unclassified = []);
      check "I-X10 closure: no classification names a module that no longer exists"
        (stale = []);
      (* A table that classified nothing would pass the two checks above vacuously. *)
      check "I-X10 closure: at least one family is classified Single_row"
        (List.exists (fun (_, c) -> c = Single_row) ix10_table);
      (* THE DEBT THIS GATE USED TO RECORD, PAID (M4-T1).

         Until alldiff.ml arrived, [Needs_derivation] had no members and this check said
         so: "no family needs an explicit derivation yet -- when one does, this gate is
         too weak and must be strengthened", with the note that whoever turned it red
         owed the stronger check. It went red on M4-T1, exactly as written, and the
         stronger check is [test_ix10_derive_ahead] below -- which takes a real
         [Needs_derivation] pruning, asserts its trace line is REFUSED standalone (so the
         obligation is real) and asserts a [pol] precedes it in the proof the solver
         actually wrote (so the obligation is met).

         What stays here is the closure half, restated so that it cannot pass vacuously
         in either direction: a family classified [Needs_derivation] must be one the
         content check below actually exercises. Today that is exactly `alldiff.ml`, and
         a second such family reddens this until [test_ix10_derive_ahead] grows a scene
         for it -- which is the same "visible event" the closure check exists to create,
         one level up. *)
      let needs =
        List.map fst (List.filter (fun (_, c) -> c = Needs_derivation) ix10_table)
      in
      if
        needs
        <> [
             "alldiff.ml";
             "gcc.ml";
             "cumulative.ml";
             "cumulative_energy.ml";
             "member.ml";
             "circuit.ml";
           ]
      then
        Printf.printf
          "     Needs_derivation is now %s. test_ix10_derive_ahead below drives\n\
          \     `alldiff.ml`, `gcc.ml`, `cumulative.ml`, `cumulative_energy.ml`, \
           `member.ml`,\n\
          \     `circuit.ml`, nothing\n\
          \     else, so any other family here is classified but UNCHECKED: give it a\n\
          \     scene there. See D-0040.\n"
          (String.concat ", " needs);
      check "I-X10 closure: every Needs_derivation family is one the content check drives"
        (needs
        = [
            "alldiff.ml";
            "gcc.ml";
            "cumulative.ml";
            "cumulative_energy.ml";
            "member.ml";
            "circuit.ml";
          ])

(* (b) CONTENT. The closure check is a name list; on its own it would pass forever even
   if I-X10 were false. This asserts the checker's actual verdict on the shape a
   Needs_derivation propagator would emit.

   The scene: x, y, w in 2..4 saturate {2,3,4}, so z in 2..5 is forced to 5. That is a
   Hall interval, and `z >= 5` is exactly what a bounds-consistent all_different (M4-T1)
   would prune. It is ENTAILED -- restricting z to 2..4 makes the model UNSAT -- and the
   checker still will not take it on a bare rup, because it rests on three disequalities
   at once rather than on one.

   Two things about the scene are load-bearing:

   * It MUST be satisfiable. In an UNSAT model every clause is entailed and a rup either
     succeeds or fails on the checker's luck at unit-propagating a contradiction, which
     measures nothing about our proof. That is not hypothetical: it is precisely how
     M1-T57's false trace line survived ~111k fuzzer runs on root_hole_unsat.
   * Widths are 3 and 4 (D-0028: the order encoding is width-proportional).

   The accept-side control is not decoration. A "must be refused" assertion is the single
   most likely thing in this file to pass forever for the wrong reason -- a typo'd literal
   name, a malformed wrapper, a free variable -- and every one of those refuses too. The
   control is a line on the SAME .opb that must be ACCEPTED, so the pair shows the
   wrapper works and the refusal is about the claim. *)
let hall_source =
  {|
var 2..4: x :: output_var;
var 2..4: y :: output_var;
var 2..4: w :: output_var;
var 2..5: z :: output_var;
constraint int_ne(x, y);
constraint int_ne(x, w);
constraint int_ne(x, z);
constraint int_ne(y, w);
constraint int_ne(y, z);
constraint int_ne(w, z);
solve satisfy;
|}

let test_ix10_content () =
  let dir = Filename.temp_file "baguette_ix10" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "hall.opb" in
  let m = F.Builder.of_string ~file:"hall_sat" hall_source in
  let comp = F.Compile.compile m in
  let encoding = comp.F.Compile.encoding in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "hall_sat" ] encoding oc;
  close_out oc;
  let n_model = Encoding.For_tests.n_constraints encoding in
  (* The Hall bound move itself: what M4-T1 would prune, and what I-X10 predicts the
     checker refuses on a bare rup. *)
  let hall_move = "rup +1 z_ge_5 >= 1 ;" in
  (* An int_ne line on the same .opb: one model constraint, so I-X10 predicts accepted. *)
  let single_row = "rup +1 ~z_ge_4 +1 z_ge_5 +1 ~x_ge_4 >= 1 ;" in
  (match standalone ~dir ~opb ~n_model single_row with
  | Some true ->
      check "I-X10 content: the accept-side control verifies (wrapper is sound)" true
  | Some false ->
      check
        "I-X10 content: the accept-side control verifies (wrapper is sound) -- it was \
         REFUSED, so the refusal below proves nothing"
        false
  | None ->
      (* scripts/checker.sh's no-skipping rule: a missing checker is a failure, never a
         quiet pass. *)
      check
        "I-X10 content: veripb is available (a missing checker is a FAILURE, not a skip)"
        false);
  (* M4-T2. The same scene, the same invariant, the shape stage 2 emits: a HOLE, which
     is what domain consistency prunes and what bounds consistency never had to state.
     I-X10 records this measurement; this is the measurement. *)
  let regin_hole = "rup +1 ~z_ge_3 +1 z_ge_4 >= 1 ;" in
  (match standalone ~dir ~opb ~n_model regin_hole with
  | Some false ->
      check
        "I-X10 content: a Regin HOLE (M4-T2's shape) is REFUSED standalone, for the same \
         reason and on the same scene as the bound move"
        true
  | Some true ->
      Printf.printf
        "     `%s` VERIFIED against hall.opb. I-X10 says a pruning resting on three\n\
        \     disequalities at once is not RUP from the model alone, whether it states a\n\
        \     bound or a hole. See docs/DECISIONS.md D-0040.\n"
        regin_hole;
      check "I-X10 content: a Regin HOLE (M4-T2's shape) is REFUSED standalone" false
  | None -> check "I-X10 content: veripb is available for the hole lane" false);
  (match standalone ~dir ~opb ~n_model hall_move with
  | Some false ->
      check
        "I-X10 content: a Hall bound move (M4-T1's shape) is REFUSED standalone, so a \
         multi-constraint pruner must derive it"
        true
  | Some true ->
      Printf.printf
        "     `%s` VERIFIED against hall.opb. I-X10 says a pruning resting on three\n\
        \     disequalities at once is not RUP from the model alone, so either the\n\
        \     encoding changed or I-X10 is false. See docs/DECISIONS.md D-0040.\n"
        hall_move;
      check "I-X10 content: a Hall bound move (M4-T1's shape) is REFUSED standalone" false
  | None -> check "I-X10 content: veripb is available for the refusal lane" false);
  (try Sys.remove opb with Sys_error _ -> ());
  try Sys.rmdir dir with Sys_error _ -> ()

(* (c) THE OBLIGATION ITSELF, on a [Needs_derivation] family's own output (M4-T1).

   The closure check above can see a family arrive; it cannot see whether the family
   does what the classification commits it to. D-0040's sentence is "emit that derivation
   as explicit `pol` lines *ahead of* its trace line, so the line is RUP in sequence",
   and this drives the real solver over a real model and asserts both halves of it:

     REFUSED   the Hall pruning's own trace line, stated alone against this model's .opb,
               is refused -- so there is an obligation, and it is this pruning's, not a
               hand-written analogue of it ([test_ix10_content] above is the analogue,
               and it is kept because it measures the shape on a satisfiable scene).
     ORDERED   in the proof the solver actually wrote, a `pol` precedes that line.
     ACCEPTED  and the whole proof verifies, which is what the two halves are for.

   The model is test/models/alldiff_hall_trace_unsat.fzn, inline here for the reason
   every scene in this file is inline: a test that reads the model directory tests
   whatever is in the model directory.

   x, y <= 2 makes {x, y} a Hall set for [1, 2] and pushes z and w up to 3..4; the
   `z + w <= 5` row then refutes that, so the pruning LANDS and is on the trail when
   [Trace.emit] runs. A Hall pruning that is never followed by a conflict writes no line
   at all and would test nothing here. *)
let ix10_hall_source =
  {|var 1..4: x;
var 1..4: y;
var 1..4: z;
var 1..4: w;
constraint int_le(x, 2);
constraint int_le(y, 2);
constraint all_different_int([x, y, z, w]);
constraint int_lin_le([1,1],[z,w],5);
solve satisfy;
|}

(* The line the Hall pruning of z writes: its claim, disjoined with the negation of the
   two bound facts it read. Pinned verbatim rather than searched for, so that a change
   in what Alldiff records as its reason reddens here instead of silently retargeting
   the check at some other line. *)
let ix10_hall_line = "rup +1 z_ge_3 +1 x_ge_3 +1 y_ge_3 >= 1 ;"

(* M4-T2's own scene, for the stage that punches HOLES.

   x, y, w in 2..4 saturate {2, 3, 4}, which is the INTERIOR of z's and q's range, so the
   pruning is a run of holes and moves no bound at all -- the canonical case no
   bounds-consistent all_different can make. The `z + q <= 5` row then refutes what is
   left ({1, 5} each, and neither pair of distinct values fits), so the hole prunings are
   on the trail when [Trace.emit] runs; a pruning that is never followed by a conflict
   writes no line and would test nothing.

   THE HALL SET HAS THREE MEMBERS, and that is not padding. Measured on the two-variable
   version of this scene: the hole line IS standalone-RUP there, because with the pruned
   variable fixed at the Hall value the pairwise .opb rows unit-propagate both Hall
   variables onto the one remaining value and the row between them is then falsified --
   three single-row propagations, which is exactly what RUP does. At three the same
   chain stalls on a two-literal clause. So the two-variable case would have shown a
   `pol` preceding a line that never needed one. *)
let ix10_regin_source =
  {|var 2..4: x;
var 2..4: y;
var 2..4: w;
var 1..5: z;
var 1..5: q;
constraint all_different_int([x, y, w, z, q]);
constraint int_lin_le([1,1],[z,q],5);
solve satisfy;
|}

(* The line the Regin pruning of z writes for the middle Hall value: `z <> 3` as the
   two-literal clause the order encoding states it with ([Trace.hole_clause]), with an
   EMPTY tail -- x, y and w are at their declared bounds, so no fact materialises
   (reason.ml's [lit_of_fact]) and the claim is unconditional. That makes it the
   strongest version of I-X10's point: a true, unconditional consequence of the model
   that the checker still will not take without the derivation ahead of it. It is the
   same string docs/INVARIANTS.md I-X10 records as measured. *)
let ix10_regin_line = "rup +1 ~z_ge_3 +1 z_ge_4 >= 1 ;"

(* M7-T16's scene, and it exists because gcc BROKE the trigger rather than the rule.

   p is confined to 2..3 by two linear rows and r, t to 2..3 by their sum, so the cover's
   capacity over [2, 3] -- one 2 and two 3s -- is exactly used up by {p, r, t}. q is
   free, and the pruning the lane pins is the one that pushes q OUT of [2, 3]:
   `q >= 4 \/ ~(the five bounds the counting read)`. `int_ne(q, 1)` then makes the
   branch that takes q the other way fail, so a conflict happens, [Trace.emit] runs and
   the line goes on the page -- while the model itself stays SATISFIABLE, which is where
   a rejected line is visible at all (D-0053, D-0066-as-amended).

   WHAT THIS FOUND. lib/core/trace.ml's [derive_ahead] triggered on
   [Encoding.For_tests.has_direct] of the pruned variable, which its own comment described as
   deliberately over-triggering. It also UNDER-triggered, and gcc was the first family to
   show it: gcc's counting rows are over the ORDER encoding and it names no direct
   literal anywhere, so `has_direct` was false for its whole scope and every one of its
   trace lines went out as a bare `rup`. 3.0.2 refused them. M7-T16 bought the trigger
   back by requesting the direct encoding for the gcc scope; M7-T17 (D-0082) replaced
   the proxy with the marker it was standing in for, [Store.entry]'s [ahead], set by
   gcc.ml's rule A through [Store.deriving_ahead], and dropped the request.

   THIS IS THE LANE THAT SEES THE MARKER. Measured 2026-10-01: turning rule A's
   [~ahead:true] into [false] reddens exactly two checks here -- "a pol precedes" and
   "the full proof verifies" -- and NOT ONE model test, so this scene is the only thing
   in the suite that would notice. *)
(* M4-T10 (D-0096). test/models/cumulative_sat.fzn: five tasks, cap 2, one at r = 2,
   searched latest-first. [ix10_cumul_line] is an upper push (`s2 <= 1`, given
   `s2 <= 2`; s0's compulsory part at t = 2 is declared, so it has no literal) that
   3.0.2 refuses standalone, measured 2026-10-02. *)
let ix10_cumul_source =
  {|var 0..2: s0 :: output_var;
var 0..4: s1 :: output_var;
var 0..4: s2 :: output_var;
var 0..3: s3 :: output_var;
var 0..3: s4 :: output_var;
constraint baguette_cumulative([s0,s1,s2,s3,s4],[3,1,1,2,2],[1,1,2,1,1],2);
solve :: int_search([s3,s4,s2,s1,s0], input_order, indomain_max, complete) satisfy;
|}

let ix10_cumul_line = "rup +1 ~s2_ge_2 +1 s2_ge_3 >= 1 ;"

(* M25-gap-T3 (D-0322). The worked scene of lib/core/prop/cumulative_energy.ml's header,
   under BAGUETTE_CUMULATIVE=ef: x and y of duration 2 with starts in 0..3 and z of
   duration 3 at capacity 1. No task has a compulsory part, so no capacity row
   propagates anything, and the window [0, 5) pushes z to 4 at the root. q makes the
   model unsatisfiable from there (z + q <= 5 with q >= 2), so the line is written.
   [ix10_energy_line] is refused standalone by 3.0.2, measured 2026-12-04. *)
let ix10_energy_source =
  {|var 0..3: x :: output_var;
var 0..3: y :: output_var;
var 0..6: z :: output_var;
var 2..3: q :: output_var;
constraint baguette_cumulative([x,y,z],[2,2,3],[1,1,1],1);
constraint int_lin_le([1,1],[z,q],5);
solve :: int_search([x,y,z,q], input_order, indomain_min, complete) satisfy;
|}

let ix10_energy_line = "rup +1 z_ge_4 >= 1 ;"

(* M7-T28 (D-0159). member's one [Needs_derivation] shape: x1 and x2 over {1, 3} (declared
   holes), x3 and y over 1..3, w1 w2 w3 a pigeonhole only while x3 = 3. Largest-first on
   x3: x3 = 3 leaves the value 2 of y held by no live position, x1 and x2 excluding it by
   their HOLE only and x3 by the decision's bound -- the line pinned below, `y <> 2` on
   the tail `x3 >= 3`. The w branch then fails, so the line is on the page; x3 = 2
   solves, so the scene is SAT and a refusal of the line means something (D-0053). *)
let ix10_member_source =
  {|var {1,3}: x1;
var {1,3}: x2;
var 1..3: x3;
var 1..3: y;
var bool: b1;
var bool: b2;
var bool: b3;
var 1..2: w1;
var 1..2: w2;
var 1..3: w3;
constraint baguette_member([x1, x2, x3], y, [b1, b2, b3]);
constraint int_ne(w1, w2);
constraint int_ne(w1, w3);
constraint int_ne(w2, w3);
constraint int_lin_le([1, 1], [w3, x3], 5);
solve :: int_search([x3, w1, w2, w3, y, x1, x2], input_order, indomain_max, complete) satisfy;
|}

let ix10_member_line = "rup +1 ~y_ge_2 +1 y_ge_3 +1 ~x3_ge_3 >= 1 ;"

(* M18-coverage-T3 (D-0217): an eight-city tour bounded by its optimum, as satisfaction
   (test_mutation.ml's circuit scene). The line is the PREVENT pruning of 3 from s5 under
   s3 = 7 and s7 = 5, a chain that avoids the root: no unit propagation over the MTZ rows
   reaches it, and the cut (three GE rows divided by 8) is written ahead of it. *)
let ix10_circuit_source =
  {|predicate baguette_circuit(array [int] of var int: xs,array [int] of var int: pos,int: root);
var 1..8: s1 :: output_var;
var 1..8: s2 :: output_var;
var 1..8: s3 :: output_var;
var 1..8: s4 :: output_var;
var 1..8: s5 :: output_var;
var 1..8: s6 :: output_var;
var 1..8: s7 :: output_var;
var 1..8: s8 :: output_var;
var 1..7: p2;
var 1..7: p3;
var 1..7: p4;
var 1..7: p5;
var 1..7: p6;
var 1..7: p7;
var 1..7: p8;
var 0..9: c1;
var 0..9: c2;
var 0..9: c3;
var 0..9: c4;
var 0..9: c5;
var 0..9: c6;
var 0..9: c7;
var 0..9: c8;
constraint array_int_element(s1, [0, 4, 5, 2, 7, 8, 3, 2], c1);
constraint array_int_element(s2, [2, 0, 1, 7, 9, 5, 1, 4], c2);
constraint array_int_element(s3, [9, 9, 0, 6, 5, 3, 2, 5], c3);
constraint array_int_element(s4, [4, 1, 5, 0, 5, 4, 3, 5], c4);
constraint array_int_element(s5, [5, 6, 2, 6, 0, 7, 9, 4], c5);
constraint array_int_element(s6, [3, 4, 8, 5, 2, 0, 9, 5], c6);
constraint array_int_element(s7, [1, 5, 5, 9, 4, 7, 0, 7], c7);
constraint array_int_element(s8, [5, 7, 8, 3, 4, 5, 5, 0], c8);
constraint all_different_int([s1, s2, s3, s4, s5, s6, s7, s8]);
constraint baguette_circuit([s1, s2, s3, s4, s5, s6, s7, s8], [p2, p3, p4, p5, p6, p7, p8], 1);
constraint int_lin_le([1, 1, 1, 1, 1, 1, 1, 1], [c1, c2, c3, c4, c5, c6, c7, c8], 18);
solve :: int_search([s1, s2, s3, s4, s5, s6, s7, s8], input_order, indomain_min, complete) satisfy;
|}

let ix10_circuit_line =
  "rup +1 ~s3_ge_7 +1 s3_ge_8 +1 ~s7_ge_5 +1 s7_ge_6 +1 ~s5_ge_3 +1 s5_ge_4 >= 1 ;"

let ix10_gcc_source =
  {|var 1..4: q;
var 1..4: p;
var 2..4: r;
var 2..4: t;
var 1..1: c2;
var 2..2: c3;
constraint int_lin_le([1],[p],3);
constraint int_lin_le([-1],[p],-2);
constraint int_lin_le([1,1],[r,t],5);
constraint fzn_global_cardinality([q,p,r,t],[2,3],[c2,c3]);
constraint int_ne(q,1);
solve :: int_search([q,p,r,t], input_order, indomain_min, complete) satisfy;
|}

(* The line the capacity pruning of r writes: its claim, disjoined with the negation of
   the bounds its counting read. Pinned verbatim for [ix10_hall_line]'s reason -- a
   change in what Gcc records as its reason must redden here rather than silently
   retarget the check at some other line. *)
let ix10_gcc_line =
  "rup +1 q_ge_4 +1 ~q_ge_2 +1 ~p_ge_2 +1 p_ge_4 +1 r_ge_4 +1 t_ge_4 >= 1 ;"

(* [outcome]: what the scene must answer.

   The two M4 scenes are UNSAT, and the assertion below reads that as "a conflict
   happened, so [Trace.emit] ran and the line was written".  M7-T16's scene is SAT, and
   deliberately: a gcc pruning that feeds a ROOT conflict is consumed as a `pol` and
   never gets a trace line at all, so the only way to see one is a conflict UNDER a
   decision, which means a branch that fails inside a model that does not.  Nothing is
   dropped by saying so -- the substance of this lane is the three checks that follow
   (the line was written, a `pol` precedes it, the whole proof verifies) plus the BREAK,
   and all four are asserted for every scene.  If anything, a SAT scene is the stronger
   place to stand: D-0053 and D-0066-as-amended both say a proof defect over an UNSAT
   model can be accepted silently. *)
(* [use_order]: run the scene under its own search annotation, which main.exe does and
   this lane historically did not (M7-T21's scene needs indomain_median to reach its
   line). Off by default so the three older scenes run exactly as they were measured. *)
let test_ix10_derive_ahead ?(use_order = false) ~tag ~src ~claim ~outcome () =
  let dir = Filename.temp_file "baguette_ix10_ahead" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "ahead.opb" in
  let pbp = Filename.concat dir "ahead.pbp" in
  let ix10_hall_line = claim in
  let ix10_hall_source = src in
  (* Every verdict in this lane is tagged with the scene, so the two runs are told apart
     in the output and a failure names which shape failed. *)
  let check name cond = check (name ^ " " ^ tag) cond in
  let m = F.Builder.of_string ~file:"ix10_hall" ix10_hall_source in
  let comp = F.Compile.compile m in
  let encoding = comp.F.Compile.encoding in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "ix10_hall" ] encoding oc;
  close_out oc;
  let n_model = Encoding.For_tests.n_constraints encoding in
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = Justify.create ~writer ~encoding in
  let independent (a : Search.assignment) =
    let values = Array.make (F.Model.nvars m) 0 in
    List.iter (fun (v, value) -> values.(Var.to_int v) <- value) a;
    F.Model.check_assignment m values
  in
  let expect = outcome in
  let outcome =
    Search.solve ~engine:comp.F.Compile.engine ~store:comp.F.Compile.store ~ctx
      ~check:independent
      ?order:(if use_order then comp.F.Compile.order else None)
      ()
  in
  close_out oc;
  check
    (Printf.sprintf
       "I-X10 ahead: the scene answered %s as the lane requires, so a conflict happened \
        and the pruning's line is written"
       (if outcome = Search.Unsat then "UNSAT" else "SAT"))
    (match (outcome, expect) with
    | Search.Unsat, `Unsat -> true
    | Search.Sat _, `Sat -> true
    | _ -> false);
  let proof = read_file pbp in
  let ls = List.map strip_label (lines_of proof) in
  let index_of want =
    let rec go i = function
      | [] -> None
      | l :: rest -> if String.equal l want then Some i else go (i + 1) rest
    in
    go 0 ls
  in
  (match index_of ix10_hall_line with
  | None ->
      Printf.printf "     the Hall trace line `%s` is not in the proof at all\n"
        ix10_hall_line;
      check "I-X10 ahead: the Hall pruning wrote its trace line" false
  | Some i ->
      check "I-X10 ahead: the Hall pruning wrote its trace line" true;
      let pol_before =
        List.exists
          (fun (j, l) -> j < i && starts_with "pol " l)
          (List.mapi (fun j l -> (j, l)) ls)
      in
      check
        "I-X10 ahead: a pol precedes the Hall trace line (D-0040's ordering, emitted by \
         Trace.derive_ahead)"
        pol_before);
  (* THE BREAK, and it is the same line: stated alone against this model's .opb, with no
     derivation ahead of it, the checker must refuse it -- and refuse it on the JUDGEMENT
     rather than on the grammar, which is what the wording below distinguishes. An exit
     status cannot tell the two apart (M2-T14). *)
  (match standalone ~dir ~opb ~n_model ix10_hall_line with
  | Some false ->
      check
        "I-X10 ahead BREAK: the same line standalone is REFUSED, and on the checker's \
         own judgement"
        (contains
           "not implied by reverse unit propagation (RUP) from core and derived database"
           !last_veripb_log);
      if
        not
          (contains
             "not implied by reverse unit propagation (RUP) from core and derived \
              database"
             !last_veripb_log)
      then Printf.printf "     veripb said: %s\n" !last_veripb_log
  | Some true ->
      Printf.printf
        "     `%s` VERIFIED standalone against this .opb, so alldiff.ml has no I-X10\n\
        \     obligation on this scene and the ordering check above proves nothing.\n"
        ix10_hall_line;
      check "I-X10 ahead BREAK: the same line standalone is REFUSED" false
  | None ->
      check "I-X10 ahead: veripb is available (a missing checker is a FAILURE)" false);
  (* And the whole proof, which is the point of the ordering: with the derivation on the
     page the line the break just saw refused verifies. *)
  (match run_veripb ~dir ~opb proof with
  | Some true -> check "I-X10 ahead: the full proof verifies (I-X1)" true
  | Some false ->
      Printf.printf "     veripb said: %s\n" !last_veripb_log;
      check "I-X10 ahead: the full proof verifies (I-X1)" false
  | None -> check "I-X10 ahead: veripb is available for the accept lane" false);
  List.iter (fun f -> try Sys.remove f with Sys_error _ -> ()) [ opb; pbp ];
  try Sys.rmdir dir with Sys_error _ -> ()

(* ============================================================ M7-T21 / D-0084 =====

   Two of D-0080's corpus shapes, each reduced to a SAT scene and pinned to the LINE the
   defect wrote (D-0066/D-0073: a rup is checked by being load-bearing, not by the
   model's answer). Both scenes are test/models/ models as well; the model test only
   says the proof verifies, and these lanes say WHICH line carried the defect.

   ELEMENT. An index hole another propagator punched under a decision (int_ne(i, j) with
   j = 3), read by an element derivation that a second element's factless conflict
   forces. The derivation's summand for that hole used to be the bare unit `~i_eq_3`;
   it now carries the puncher's facts. The break rewrites the pinned line back to the
   bare unit -- byte for byte what the pre-fix binary emitted there, measured -- and the
   checker must refuse THAT line, by number, on the RUP judgement.

   GCC. Rule C's lower push, whose line is not RUP against its one counting row once two
   other scope variables hold the value strictly inside their window. The shape is the
   I-X10 one -- a line that needs its derivation ahead of it -- so it runs through
   [test_ix10_derive_ahead] below, whose break is "the line standalone is refused".
   Measured 2026-10-02 with gcc.ml's lower push back at [~ahead:false]: the lane's "a pol
   precedes" and "the full proof verifies" checks redden. *)
let m7t21_element_source =
  {|array [1..4] of int: as = [1,2,3,4];
array [1..5] of int: bs = [1,3,3,4,1];
var 1..4: i :: output_var;
var 1..4: c :: output_var;
var 1..5: j :: output_var;
constraint int_ne(i,j);
constraint array_int_element(i,as,c);
constraint array_int_element(j,bs,c);
solve :: int_search([j,i,c], input_order, indomain_median) satisfy;
|}

let m7t21_element_line = "rup +1 ~i_eq_3 +1 ~j_ge_3 +1 j_ge_4 >= 1 ;"
let m7t21_element_bare = "rup +1 ~i_eq_3 >= 1 ;"

let m7t21_gcc_source =
  {|var 1..3: x;
var 1..3: y;
var 1..3: z;
var 0..3: n;
var 1..3: q1;
var 1..3: q2;
var 1..3: q3;
constraint fzn_global_cardinality([x,y,z],[2],[n]);
constraint int_ne(q1,q2);
constraint int_ne(q1,q3);
constraint int_ne(q2,q3);
constraint int_lin_le([1,1,1,1],[q1,q2,q3,n],6);
solve :: int_search([x,q1,q2,q3,y,z,n], input_order, indomain_median) satisfy;
|}

let m7t21_gcc_line = "rup +1 n_ge_1 +1 ~x_ge_2 +1 x_ge_3 >= 1 ;"

(* M7-T24 / D-0099: gcc's rule (a), a SATURATED value removed as an interior HOLE.

   test/models/gcc_saturate_hole_sat.fzn verbatim. x = 2 saturates the value 2 (its
   count is the constant 1) and gcc removes 2 from y, strictly inside y's window, stating
   it in the ORDER currency D-0086 (b) makes the one convention for a hole -- which is
   what int_lin_ne's settle over that hole, a few lines later, reads. The line is pinned
   because the break below must be about THIS line: with z and w both still holding 2
   inside their windows the counting row keeps slack, so the line is not RUP against the
   .opb alone (measured, the break), and it is load-bearing for the refutation of x = 2
   in a SATISFIABLE model. Without the derivation ahead of it the proof does not
   verify. *)
let m7t24_hole_source =
  {|var 1..3: x;
var 1..3: y;
var 1..3: z;
var 1..3: w;
constraint fzn_global_cardinality([x,y,z,w],[2],[1]);
constraint int_lin_ne([1,1],[x,y],3);
constraint int_lin_ne([1,1],[x,y],5);
solve :: int_search([x,y,z,w], input_order, indomain_median, complete) satisfy;
|}

let m7t24_hole_line = "rup +1 ~y_ge_2 +1 y_ge_3 +1 ~x_ge_2 +1 x_ge_3 >= 1 ;"

let test_m7t21_element () =
  let tag = "(M7-T21 element foreign hole)" in
  let check name cond = check (name ^ " " ^ tag) cond in
  let dir = Filename.temp_file "baguette_m7t21" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "m7t21.opb" in
  let pbp = Filename.concat dir "m7t21.pbp" in
  let m = F.Builder.of_string ~file:"m7t21_element" m7t21_element_source in
  let comp = F.Compile.compile m in
  let encoding = comp.F.Compile.encoding in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "m7t21_element" ] encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = Justify.create ~writer ~encoding in
  let independent (a : Search.assignment) =
    let values = Array.make (F.Model.nvars m) 0 in
    List.iter (fun (v, value) -> values.(Var.to_int v) <- value) a;
    F.Model.check_assignment m values
  in
  let outcome =
    Search.solve ~engine:comp.F.Compile.engine ~store:comp.F.Compile.store ~ctx
      ~check:independent ?order:comp.F.Compile.order ()
  in
  close_out oc;
  check "the scene is SATISFIABLE, so a rup here is not vacuous (D-0066)"
    (match outcome with Search.Sat _ -> true | _ -> false);
  let proof = read_file pbp in
  let raw = lines_of proof in
  let index_of want =
    let rec go i = function
      | [] -> None
      | l :: rest -> if String.equal (strip_label l) want then Some i else go (i + 1) rest
    in
    go 0 raw
  in
  check "no bare `~i_eq_3` unit is written anywhere (the defect's own line)"
    (index_of m7t21_element_bare = None);
  (match index_of m7t21_element_line with
  | None ->
      Printf.printf "     the pinned line `%s` is not in the proof\n" m7t21_element_line;
      check "the foreign-hole summand is written with its puncher's facts" false
  | Some i -> (
      check "the foreign-hole summand is written with its puncher's facts" true;
      (match run_veripb ~dir ~opb proof with
      | Some true -> check "the full proof verifies (I-X1)" true
      | Some false ->
          Printf.printf "     veripb said: %s\n" !last_veripb_log;
          check "the full proof verifies (I-X1)" false
      | None -> check "veripb is available (a missing checker is a FAILURE)" false);
      (* THE BREAK: the pre-fix line, in the same slot, with the same label. *)
      let broken =
        String.concat "\n"
          (List.mapi
             (fun j l -> if j = i then label_prefix l ^ m7t21_element_bare else l)
             raw)
      in
      let wording =
        "not implied by reverse unit propagation (RUP) from core and derived database"
      in
      match run_veripb ~dir ~opb broken with
      | Some false ->
          let at = Printf.sprintf "check.pbp:%d" (i + 1) in
          check "BREAK: the bare unit is REFUSED on the RUP judgement, at full wording"
            (contains wording !last_veripb_log);
          check
            (Printf.sprintf "BREAK: and the refused line is the pinned one (%s)" at)
            (contains at !last_veripb_log);
          if not (contains wording !last_veripb_log && contains at !last_veripb_log) then
            Printf.printf "     veripb said: %s\n" !last_veripb_log
      | Some true ->
          check
            "BREAK: the bare unit is REFUSED -- veripb ACCEPTED it, so the scene no \
             longer exercises the defect"
            false
      | None -> check "veripb is available for the break" false));
  List.iter (fun f -> try Sys.remove f with Sys_error _ -> ()) [ opb; pbp ];
  (try Sys.remove (Filename.concat dir "check.pbp") with Sys_error _ -> ());
  (try Sys.remove (Filename.concat dir "check.log") with Sys_error _ -> ());
  try Sys.rmdir dir with Sys_error _ -> ()

(* ================================================================== I-S4's gate =====

   I-S4 says a trace line that cites a hole is supported only while that hole's own line
   is live, so **the cited line must outlive the citing line**. D-0039 point 1 records
   that this holds "by the level discipline, but that is an argument, not a check", and
   that the argument does not cover M2-T3's learned clauses. This section is the check.

   [Trace] now records one edge per hole line a settle line rests on, with the two facts
   I-S4 is about measured at the moment of the citation. [run_fzn] above asserts the
   verdict on two real runs and asserts that the edge count is not zero. What it cannot
   do is show that the verdict can come back non-empty: every model in the tree satisfies
   I-S4, so a check that only ever ran on them would pass identically if it were wired to
   [fun _ -> []]. This project's signature failure is a check that cannot see its own
   subject fail, and it has never been found by reading. So the break is performed.

   The scene is the smallest one with the shape I-S4 is about, and it is hand-driven
   rather than searched precisely so that the two [Trace.emit] calls can be pulled apart
   and a deletion slipped between them -- which is what M2-T3 will do by accident:

     x in 0..5, with 2 and 3 removed (two adjacent holes, the shape D-0039 measured as
     out of the checker's own unit-propagation reach), and then lo(x) pushed to 2, which
     [Domain.settle] walks past both holes to 4.

   Two lanes on that one scene:

     CONTROL  emit the hole lines, then the settle line. Two edges, no violation. This is
              not decoration: a "must report a violation" assertion is the single most
              likely thing here to pass for the wrong reason -- a mis-built scene, a
              settle that never happened, an entry the trail never got -- and every one
              of those reports a violation too. The control is the same scene with the
              break left out, and it must come back clean.
     BREAK    delete the hole-at-2 line *before* the settle line is written. The settle
              then rests on a line the proof no longer contains, [i_s4_violations] must
              name it, and veripb must refuse the result.

   The *level* half of I-S4 has no reachable instance today -- [emit] files a line at the
   level of the trail entry that produced it and a settle only ever walks over holes at
   levels at or below its own, which is I-S4's argument restated -- so it is checked
   against the edge M2-T3 will create, through [Trace.i_s4_verdict] on one constructed
   edge. When a learned clause cites across levels, that branch is already under test. *)

module Reason = Baguette_core.Reason
module Explanation = Baguette_core.Explanation

let is4_source =
  {|
var 0..5: x :: output_var;
var 3..3: p :: output_var;
var 2..2: q :: output_var;
constraint int_ne(x, p);
constraint int_ne(x, q);
constraint int_lin_le([-1],[x],-2);
solve satisfy;
|}

let var_by_name store name =
  let rec go i =
    if i >= Store.n_vars store then None
    else
      let v = Var.of_int i in
      if String.equal (Store.name store v) name then Some v else go (i + 1)
  in
  go 0

(* Nothing here is a propagator, so nothing here has a derivation: [Reason.none] with the
   empty clause is the honest pair (reason.ml's [none] -- "this change rests on no facts
   at all" -- written out and seen, which is the whole of what I-P4 buys). It is also the
   pair [Store.apply]'s D-0026 agreement check passes trivially, so this scene behaves
   the same under BAGUETTE_DEBUG=1, where the I-S4 check itself is live. What the lines
   claim is still true of the model: x <> 3, x <> 2 and x >= 4 are all entailed by it. *)
let factless = Reason.because ~concludes:None Reason.none (Explanation.clause [])

(* [retire] is how many of the two hole lines to delete between the two emits, newest
   first: 0 is the control, 1 breaks I-S4 for one edge, 2 breaks it for both. Measured
   separately because the *checker* needs both gone before it refuses -- one remaining
   hole line is enough of a hint for it to unit-propagate the other from `int_ne`'s big-M
   rows, which is the same "the checker re-derives the hole unaided" phenomenon that hid
   M1-T57 for ~111k runs (I-X9, D-0039). With neither line the settle line is refused,
   measured: `rup +1 x_ge_4 >= 1 ;` alone against this .opb is "not implied by reverse
   unit propagation". So I-S4 is observable through the checker on this scene, and the
   report says at which dose. *)
let is4_scene ~retire =
  let dir = Filename.temp_file "baguette_is4" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "model.opb" in
  let pbp = Filename.concat dir "model.pbp" in
  let m = F.Builder.of_string ~file:"is4" is4_source in
  let comp = F.Compile.compile m in
  let store = comp.F.Compile.store in
  let encoding = comp.F.Compile.encoding in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "is4" ] encoding oc;
  close_out oc;
  let oc = open_out pbp in
  (* audit:true because [Writer.is_live] is only maintained under it, and the liveness
     half of I-S4 is what this scene is about. [Writer.conclusion] is deliberately never
     called: the I-X2 audit fires there and this proof is not meant to conclude anything,
     only to have each of its rules checked under `conclusion NONE`. *)
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = Justify.create ~writer ~encoding in
  let trace = Trace.create ~history:true () in
  let x = Option.get (var_by_name store "x") in
  let removed v = Store.remove store x v factless = Store.Changed in
  let ok_holes = removed 3 && removed 2 in
  (* The hole lines. *)
  Trace.emit ctx trace store;
  let hole_ids = Trace.emitted_ids trace in
  (* Emission order is trail order: the line for the hole at 3 first, then the one for
     the hole at 2. Retire from the newest, so [retire = 1] is the hole at 2. *)
  List.iter
    (fun id -> Writer.delete writer id)
    (List.filteri (fun i _ -> i < retire) (List.rev hole_ids));
  (* The settle: asked for 2, lands on 4, having walked over both holes. *)
  let settled =
    Store.set_lo store x 2 factless = Store.Changed && Domain.lo (Store.get store x) = 4
  in
  (* Under BAGUETTE_DEBUG the break makes [Trace]'s own I-S4 check raise at the citation,
     which is the check firing in its loudest form. Catch it so the lane can also report
     the verdict and the checker's opinion. *)
  let raised =
    try
      Trace.emit ctx trace store;
      None
    with Failure msg -> Some msg
  in
  close_out oc;
  let proof = read_file pbp in
  let t s = s ^ " ;" in
  let full =
    String.concat "\n"
      (lines_of (String.trim proof)
      @ [ t "output NONE"; t "conclusion NONE"; t "end pseudo-Boolean proof"; "" ])
  in
  let verdict = run_veripb ~dir ~opb full in
  let result =
    ( ok_holes,
      settled,
      List.length hole_ids,
      Trace.citations trace,
      Trace.i_s4_violations trace,
      raised,
      verdict )
  in
  List.iter (fun f -> try Sys.remove f with _ -> ()) [ opb; pbp ];
  (try Sys.rmdir dir with _ -> ());
  result

let test_is4_gate () =
  (* ---- the control: the scene, unbroken. *)
  let holes, settled, n_hole_lines, cites, viol, raised, verdict = is4_scene ~retire:0 in
  check "I-S4 control: both holes were punched" holes;
  check "I-S4 control: the settle walked past both holes onto 4" settled;
  check "I-S4 control: each hole got its own line (M1-T56)" (n_hole_lines = 2);
  check
    (Printf.sprintf "I-S4 control: the settle line cites both hole lines (%d edge(s))"
       (List.length cites))
    (List.length cites = 2);
  check "I-S4 control: no violation, so the scene itself satisfies I-S4" (viol = []);
  check "I-S4 control: Trace's own check did not raise" (raised = None);
  (match verdict with
  | Some true -> check "I-S4 control: veripb accepts the unbroken scene" true
  | Some false ->
      check
        "I-S4 control: veripb accepts the unbroken scene -- it did NOT, so the refusal \
         in the break lane below proves nothing"
        false
  | None ->
      check
        "I-S4 control: veripb is available (a missing checker is a FAILURE, not a skip)"
        false);

  (* ---- the break: retire the cited line first. *)
  let holes, settled, n_hole_lines, cites, viol, raised, verdict = is4_scene ~retire:1 in
  check "I-S4 break: the scene is the same one (holes punched)" holes;
  check "I-S4 break: the scene is the same one (settle onto 4)" settled;
  check "I-S4 break: the scene is the same one (two hole lines)" (n_hole_lines = 2);
  (* THE assertion this whole section exists for. *)
  check
    (Printf.sprintf
       "I-S4 break: retiring a cited hole line before its citer is REPORTED (%d \
        violation(s))"
       (List.length viol))
    (viol <> []);
  List.iter (fun m -> Printf.printf "     reported: %s\n" m) viol;
  (* The two configurations are genuinely different runs and both are asserted, rather
     than one of them being papered over. With BAGUETTE_DEBUG=1 [Trace]'s own check
     raises at the *first* violating citation, so the run stops there and the remaining
     edges are never recorded -- being loud is the point of that lane. With it off the
     whole settle line is written and the verdict is asked for afterwards, which is the
     lane that reports one violation out of two edges. *)
  if Baguette_core.Debug.enabled then (
    check "I-S4 break: with BAGUETTE_DEBUG=1, Trace raises at the citation"
      (raised <> None);
    check "I-S4 break: and it raised on the first violating edge, not later"
      (List.length cites = 1 && List.length viol = 1))
  else (
    check "I-S4 break: with the check as a verdict, Trace does not raise" (raised = None);
    check
      (Printf.sprintf "I-S4 break: the same two edges are recorded (%d)"
         (List.length cites))
      (List.length cites = 2);
    check "I-S4 break: exactly one of the two edges broke -- the retired one, not both"
      (List.length viol = 1));
  (* One retired line is not yet enough to make the *checker* refuse: the surviving hole
     line lets it unit-propagate the other hole out of `int_ne`'s big-M rows unaided,
     which is I-X9's phenomenon and the reason M1-T57's false line survived ~111k runs.
     Asserted rather than left as a remark, because the dose at which the checker starts
     noticing is the quantity that says how much I-S4 is load-bearing. *)
  (match verdict with
  | Some ok ->
      check
        "I-S4 break: one retired line still verifies -- the checker re-derives the other \
         hole unaided (I-X9), so I-S4 cannot be left to it"
        ok
  | None -> check "I-S4 break: veripb is available for the refusal lane" false);

  (* ---- the same break at the dose the checker does notice: retire BOTH hole lines and
     the settle line is no longer reachable. Measured: `rup +1 x_ge_4 >= 1 ;` against this
     .opb alone is refused outright. This is the lane that makes the whole section a
     measurement of I-S4 rather than of a bookkeeping field. *)
  let holes, settled, _, cites, viol, _, verdict = is4_scene ~retire:2 in
  check "I-S4 double break: the scene is the same one" (holes && settled);
  check
    (Printf.sprintf "I-S4 double break: every recorded edge is reported (%d of %d)"
       (List.length viol) (List.length cites))
    (List.length viol = List.length cites
    && List.length viol = if Baguette_core.Debug.enabled then 1 else 2);
  (match verdict with
  | Some false ->
      check
        "I-S4 double break: veripb REFUSES the proof -- the settle line really does rest \
         on the hole lines"
        true
  | Some true ->
      Printf.printf
        "     with BOTH hole lines retired the settle line still verified. Measured\n\
        \     otherwise when this was written (`rup +1 x_ge_4 >= 1 ;` alone against\n\
        \     this .opb is refused), so either the encoding changed or the scene no\n\
        \     longer settles. See docs/DECISIONS.md D-0039 and I-S4.\n";
      check "I-S4 double break: veripb REFUSES the proof" false
  | None -> check "I-S4 double break: veripb is available for the refusal lane" false);

  (* ---- the level half: no instance today, so the edge M2-T3 will build, by hand.
     [emit] files a line at its trail entry's level and a settle only walks over holes at
     levels at or below its own, which is the whole of I-S4's argument -- so this branch
     of the verdict has no reachable scene until a learned clause cites across levels.
     Checking it on a constructed edge is what stops it being dead code on that day. *)
  let cross : Trace.citation =
    {
      Trace.citing = 41;
      cited = 42;
      citing_level = 1;
      cited_level = 2;
      cited_live = true;
      live_known = true;
      hole = 7;
    }
  in
  (match Trace.i_s4_verdict cross with
  | Some m ->
      check "I-S4 level half: an edge citing a deeper line is REPORTED" true;
      Printf.printf "     reported: %s\n" m
  | None ->
      check
        "I-S4 level half: an edge citing a deeper line is REPORTED -- it was not, so \
         M2-T3's cross-level citation would pass unnoticed"
        false);
  check "I-S4 level half: the same edge the other way round is clean"
    (Trace.i_s4_verdict { cross with Trace.cited_level = 1 } = None)

(* M6-T15 (D-0090). [Trace.position_of] answers from [Store.entry.pos] in O(1) where it
   used to walk [done_]; [Trace.add_fact_rev] conses where [add_fact] appended. Both must
   give the answers the old code gave. The scene: lines written at levels 0, 1 and 2, the
   level-2 lines wiped by a backtrack, the level re-pushed with DIFFERENT entries and the
   trace re-emitted, and every entry asked for its position at every step -- against
   [Trace.position_of_scan], the old walk, and against the position it must have. Tiny
   domains (D-0028). The proof is never concluded or checked: what is under test is the
   bookkeeping, and the I-X1 lanes above check the lines. *)
let m6t15_source =
  {|
var 0..6: x :: output_var;
var 0..6: y :: output_var;
constraint int_ne(x, y);
solve satisfy;
|}

module Lit = Baguette_proof.Lit

let test_m6t15_position_of () =
  let pbp = Filename.temp_file "baguette_m6t15" ".pbp" in
  let m = F.Builder.of_string ~file:"m6t15" m6t15_source in
  let comp = F.Compile.compile m in
  let store = comp.F.Compile.store in
  let encoding = comp.F.Compile.encoding in
  let oc = open_out pbp in
  let writer = Writer.create ~audit:false oc in
  Encoding.start_proof encoding writer;
  let ctx = Justify.create ~writer ~encoding in
  let trace = Trace.create ~history:true () in
  let x = Option.get (var_by_name store "x") and y = Option.get (var_by_name store "y") in
  let ok r = r = Store.Changed in
  let top () = Store.trail_entry store (Store.trail_length store - 1) in
  let push f =
    let changed = ok (f ()) in
    check "M6-T15 scene: the pruning changed the store" changed;
    top ()
  in
  let agree tag e =
    check
      (Printf.sprintf "M6-T15 %s: position_of agrees with the walk over done_" tag)
      (Trace.position_of trace e = Trace.position_of_scan trace e)
  in
  let expect tag e want =
    agree tag e;
    check
      (Printf.sprintf "M6-T15 %s: position_of = %s" tag
         (match want with None -> "None" | Some i -> string_of_int i))
      (Trace.position_of trace e = want)
  in
  (* Level 0: one hole. *)
  let e0 = push (fun () -> Store.remove store x 3 factless) in
  (* Level 1: a decision, then a hole. *)
  Store.new_level store;
  let e1 = push (fun () -> Store.set_lo store x 1 factless) in
  let e2 = push (fun () -> Store.remove store y 4 factless) in
  (* Level 2: a decision, then a bound move. *)
  Store.new_level store;
  let e3 = push (fun () -> Store.set_hi store y 5 factless) in
  let e4 = push (fun () -> Store.set_lo store x 2 factless) in
  check "M6-T15 scene: each entry carries its own trail position"
    (List.mapi (fun i (e : Store.entry) -> e.Store.pos = i) [ e0; e1; e2; e3; e4 ]
    |> List.for_all Fun.id);
  (* Nothing written yet: every answer is None. *)
  List.iteri
    (fun i e -> expect (Printf.sprintf "before any emit, e%d" i) e None)
    [ e0; e1; e2; e3; e4 ];
  Trace.emit ctx trace store;
  List.iteri
    (fun i e -> expect (Printf.sprintf "after the first emit, e%d" i) e (Some i))
    [ e0; e1; e2; e3; e4 ];
  check "M6-T15: the level-0 hole has its line" (Trace.lines_at trace e0 <> []);
  check "M6-T15: a decision has no line" (Trace.lines_at trace e1 = []);
  check "M6-T15: the level-1 hole has its line" (Trace.lines_at trace e2 <> []);
  check "M6-T15: the level-2 bound move has its line" (Trace.lines_at trace e4 <> []);
  check "M6-T15: the level-1 hole line is found by its value"
    (Trace.hole_line_of trace e2 4 <> None);
  check "M6-T15: dummy_entry is at no position"
    (Trace.position_of trace Store.dummy_entry = None);
  agree "dummy_entry" Store.dummy_entry;
  (* Wipe level 2. Until the trace is re-emitted the popped entries are still where the
     walk found them -- the old behaviour, and the new one must reproduce it. *)
  Store.backtrack store;
  List.iteri
    (fun i e -> expect (Printf.sprintf "after the wipe, e%d" i) e (Some i))
    [ e0; e1; e2; e3; e4 ];
  (* Re-push level 2 with different entries at the same positions, plus one more. *)
  Store.new_level store;
  let f3 = push (fun () -> Store.set_hi store y 3 factless) in
  let f4 = push (fun () -> Store.remove store x 5 factless) in
  let f5 = push (fun () -> Store.set_lo store x 2 factless) in
  check "M6-T15 scene: the re-pushed entries reuse positions 3 and 4"
    (f3.Store.pos = 3 && f4.Store.pos = 4 && f5.Store.pos = 5);
  (* Before the re-emit: the old entries still occupy done_, the new ones do not. *)
  expect "re-pushed, not yet emitted, old e3" e3 (Some 3);
  expect "re-pushed, not yet emitted, new f3" f3 None;
  expect "re-pushed, not yet emitted, new f5" f5 None;
  Trace.emit ctx trace store;
  List.iteri
    (fun i e -> expect (Printf.sprintf "after the re-emit, e%d" i) e (Some i))
    [ e0; e1; e2 ];
  expect "after the re-emit, the wiped e3" e3 None;
  expect "after the re-emit, the wiped e4" e4 None;
  expect "after the re-emit, f3" f3 (Some 3);
  expect "after the re-emit, f4" f4 (Some 4);
  expect "after the re-emit, f5" f5 (Some 5);
  check "M6-T15: the wiped bound move's lines are gone with it"
    (Trace.lines_at trace e4 = []);
  check "M6-T15: the re-pushed hole's line is found"
    (Trace.hole_line_of trace f4 5 <> None);
  (* Back to level 0 and re-emit: only e0 survives. *)
  Store.For_tests.backtrack_to store 0;
  Trace.emit ctx trace store;
  expect "back at level 0, e0" e0 (Some 0);
  List.iter
    (fun (tag, e) -> expect ("back at level 0, " ^ tag) e None)
    [ ("e1", e1); ("e2", e2); ("f3", f3); ("f4", f4); ("f5", f5) ];
  close_out oc;
  (try Sys.remove pbp with _ -> ());
  (* [add_fact_rev] against the old [acc @ [l]] on the same input: same list, same order,
     first occurrence kept. *)
  let old_add_fact acc l = if List.exists (Lit.equal l) acc then acc else acc @ [ l ] in
  let a = Lit.ge "x" 2 and b = Lit.le "y" 4 and c = Lit.ne "x" 3 and d = Lit.ge "y" 1 in
  let cases =
    [
      ([], [ a; b; a; c ]);
      ([ b; a ], [ c; a; d; b; c ]);
      ([ a; b; c ], []);
      ([ a; a ], [ a; d ]);
      ([], [ Lit.negate a; a; Lit.negate a ]);
    ]
  in
  List.iteri
    (fun k (base, adds) ->
      let want = List.fold_left old_add_fact base adds in
      let got = List.rev (List.fold_left Trace.add_fact_rev (List.rev base) adds) in
      check
        (Printf.sprintf "M6-T15 add_fact_rev case %d: same facts in the same order (%s)" k
           (String.concat " " (List.map Lit.to_string got)))
        (List.equal Lit.equal want got))
    cases;
  (* D-0216: [dedup_add] against [add_fact_rev] past the bound where it moves to a table:
     a base and adds over 3 * [dedup_list_max] distinct literals, each added twice and
     interleaved with the base's, so the switch happens mid-run with duplicates on both
     sides of it. Same list, same order. *)
  let span = 3 * Trace.dedup_list_max in
  let lits =
    List.init span (fun i -> if i mod 2 = 0 then Lit.ge "x" i else Lit.le "y" i)
  in
  let base = List.filteri (fun i _ -> i mod 5 = 0) lits in
  let adds = List.concat_map (fun l -> [ l; Lit.negate l; l ]) (List.rev lits) in
  let want = List.rev (List.fold_left Trace.add_fact_rev (List.rev base) adds) in
  let d = Trace.dedup_of (List.rev base) in
  List.iter (Trace.dedup_add d) adds;
  let got = List.rev d.Trace.racc in
  check
    (Printf.sprintf
       "D-0216 dedup_add: the same %d facts in the same order as add_fact_rev"
       (List.length want))
    (List.length want > Trace.dedup_list_max && List.equal Lit.equal want got)

(* M11-complexity-T5 (D-0145, D-0140 J3 and J5). [resync] starts its walk at the store's
   low-water mark, and [emit_to_page] reads each entry's level from a cursor over the
   marks. A random walk of levels, prunings, backtracks and emits on m6t15's model: before
   every emit, [resync]'s [n_done] against the walk from position 0 that it replaced, and
   after it, every entry's lines filed at [Store.level_of_index] and no line for a level
   start. Tiny domains (D-0028); the proof is not checked, the bookkeeping is. *)
let test_m11t5_resync_and_levels () =
  let pbp = Filename.temp_file "baguette_m11t5" ".pbp" in
  let m = F.Builder.of_string ~file:"m11t5" m6t15_source in
  let comp = F.Compile.compile m in
  let store = comp.F.Compile.store in
  let encoding = comp.F.Compile.encoding in
  let oc = open_out pbp in
  let writer = Writer.create ~audit:false oc in
  Encoding.start_proof encoding writer;
  let ctx = Justify.create ~writer ~encoding in
  let trace = Trace.create ~history:true () in
  let vars =
    [| Option.get (var_by_name store "x"); Option.get (var_by_name store "y") |]
  in
  let st = Random.State.make [| 3145 |] in
  let walk_from_0 () =
    let n = Stdlib.min trace.Trace.n_done (Store.trail_length store) in
    let rec go i =
      if i >= n then n
      else if Store.trail_entry store i == trace.Trace.done_.(i) then go (i + 1)
      else i
    in
    go 0
  in
  let bad_resync = ref 0 and bad_level = ref 0 and emits = ref 0 in
  for _ = 1 to 400 do
    match Random.State.int st 6 with
    | 0 when Store.level store < 5 -> Store.new_level store
    | 1 when Store.level store > 0 -> Store.backtrack store
    | 2 when Store.level store > 1 ->
        Store.For_tests.backtrack_to store (Random.State.int st 2)
    | 3 ->
        let want = walk_from_0 () in
        Trace.resync trace store;
        if trace.Trace.n_done <> want then incr bad_resync;
        Trace.emit ctx trace store;
        incr emits;
        for i = 0 to Store.trail_length store - 1 do
          let e = Store.trail_entry store i in
          let lines = Trace.lines_at trace e in
          if Store.is_level_start store i then (if lines <> [] then incr bad_level)
          else if
            not
              (List.for_all
                 (fun (w : Trace.written) ->
                   w.Trace.w_level = Store.level_of_index store i)
                 lines)
          then incr bad_level
        done
    | _ -> (
        let x = vars.(Random.State.int st 2) in
        let d = Store.get store x in
        let lo = Domain.lo d and hi = Domain.hi d in
        if hi - lo >= 2 then
          match Random.State.int st 3 with
          | 0 -> ignore (Store.set_lo store x (lo + 1) factless : Store.outcome)
          | 1 -> ignore (Store.set_hi store x (hi - 1) factless : Store.outcome)
          | _ -> ignore (Store.remove store x (lo + 1) factless : Store.outcome))
  done;
  close_out oc;
  (try Sys.remove pbp with _ -> ());
  check
    (Printf.sprintf "M11-T5: resync from the low-water mark = the walk from 0 (%d emits)"
       !emits)
    (!bad_resync = 0 && !emits > 20);
  check "M11-T5: every line filed at its entry's level, none for a level start"
    (!bad_level = 0);
  (* J4: the history is opt-in, and a trace without it refuses to answer rather than
     answering [[]]. *)
  check "M11-T5: the history trace listed the lines it wrote"
    (Trace.emitted_ids trace <> []);
  let bare = Trace.create () in
  let refuses f = match f () with _ -> false | exception Invalid_argument _ -> true in
  check "M11-T5: a trace made without ~history refuses emitted_ids and citations"
    (refuses (fun () -> Trace.emitted_ids bare)
    && refuses (fun () -> Trace.citations bare))

(* ------------------------------------------------- D-0311: BAGUETTE_TRACE_POL

   M11-complexity-T22. Three 0..1 variables under four linear rows with no solution: every
   pruning is [Linear]'s, over ORDER variables (a Boolean is an order variable of one rung), so
   with the switch off each one's trace line is a `rup`, and with it on each is the bits arm's
   `pol` pinned by `ia`. Both proofs are checked by veripb, and the switch must change neither the
   answer nor (off) a byte: the off run is compared with a second off run taken after the on
   run, so a switch left on would show. *)
let d0311_source =
  {|
var 0..1: a :: output_var;
var 0..1: b :: output_var;
var 0..1: c :: output_var;
constraint int_lin_le([1,1,1],[a,b,c],1);
constraint int_lin_le([-1,-1],[a,b],-1);
constraint int_lin_le([-1,-1],[b,c],-1);
constraint int_lin_le([-1,-1],[a,c],-1);
solve satisfy;
|}

let test_d0311_trace_pol () =
  let tag = "D-0311 BAGUETTE_TRACE_POL" in
  let run on =
    let dir = Filename.temp_file "baguette_trace_pol" "" in
    Sys.remove dir;
    Sys.mkdir dir 0o700;
    let opb = Filename.concat dir "model.opb" in
    let pbp = Filename.concat dir "model.pbp" in
    let m = F.Builder.of_string ~file:"d0311_trace_pol" d0311_source in
    let comp = F.Compile.compile m in
    let encoding = comp.F.Compile.encoding in
    let oc = open_out opb in
    Encoding.write_opb ~comments:[ tag ] encoding oc;
    close_out oc;
    let oc = open_out pbp in
    let writer = Writer.create ~audit:true oc in
    Encoding.start_proof encoding writer;
    let ctx = Justify.create ~writer ~encoding in
    let trace = Trace.create ~history:true () in
    let saved = !Trace.pol_everywhere in
    Trace.pol_everywhere := on;
    let outcome =
      Fun.protect
        ~finally:(fun () -> Trace.pol_everywhere := saved)
        (fun () ->
          Search.solve ~engine:comp.F.Compile.engine ~store:comp.F.Compile.store ~ctx
            ~check:(fun _ -> true)
            ~trace ())
    in
    close_out oc;
    let proof = read_file pbp in
    let count kind =
      List.length
        (List.filter
           (fun l ->
             match String.split_on_char ' ' l with
             | lab :: k :: _ -> starts_with "@c" lab && k = kind
             | _ -> false)
           (lines_of proof))
    in
    (outcome, proof, count "rup", count "pol", count "ia", run_veripb ~dir ~opb proof)
  in
  let o_off, p_off, rup_off, _, ia_off, v_off = run false in
  let o_on, _, rup_on, pol_on, ia_on, v_on = run true in
  let _, p_off2, _, _, _, _ = run false in
  check (tag ^ ": UNSAT with the switch off") (o_off = Search.Unsat);
  check (tag ^ ": UNSAT with the switch on") (o_on = Search.Unsat);
  check (tag ^ ": off, the linear prunings are rup lines") (rup_off > 0);
  check
    (Printf.sprintf "%s: on, they are pol lines pinned by ia (%d pol, %d ia; off %d ia)"
       tag pol_on ia_on ia_off)
    (pol_on > 0 && ia_on > ia_off);
  (* The rup count is not compared: the bits arm writes each variable's bridge and bound
     lemma once, as rup lines (tautologies the checker accepts without propagating), so a
     model this small has more rup lines with the switch on (14) than off (11). *)
  ignore (rup_on : int);
  check
    (tag ^ ": off again, the proof is the first off proof byte for byte")
    (p_off = p_off2);
  match (v_off, v_on) with
  | Some a, Some b ->
      check (tag ^ ": veripb accepts the proof with the switch off") a;
      check (tag ^ ": veripb accepts the proof with the switch on") b;
      if not b then Printf.printf "  veripb said:\n%s\n" !last_veripb_log
  | _ ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- nothing was checked. This is not a pass.\n" tag

(* D-0393, BAGUETTE_SETTLE_HINT. trace_settle_holes_sat.fzn's model (M1-T57): the settling
   push asks lo(x) >= 2 and the store walks it over the holes 2 and 3 to 4, on the bits arm,
   so the derivation's `ia` states the asked bound and the trace line, which claims the
   settled one, follows it. With the switch on that line carries the hint list `: ~ <hole
   lines> <ia> ;`. Four checks: the switch on writes at least one hinted line and veripb
   accepts the proof; removing the first hint of that line is REJECTED by the RUP check in
   the checker's own words (so the hint is what the checker read; the model is satisfiable,
   so the database is not contradictory and the line is not vacuous, D-0066); the switch off
   writes no hint; and the on proof with its hint lists removed is the off proof byte for byte
   (the switch changes the hints and nothing else). *)
let d0393_source =
  {|
var 2..4: y :: output_var;
var 0..5: x :: output_var;
var 0..4: w :: output_var;
var 0..2: z :: output_var;
var 3..3: p :: output_var;
constraint int_ne(x, y);
constraint int_ne(x, p);
constraint int_lin_le([-1,-1],[x,w],-4);
constraint int_lin_le([1,-1],[w,y],0);
constraint int_lin_le([1,-1],[x,z],2);
constraint int_lin_le([1,-1],[z,y],-2);
solve satisfy;
|}

let test_d0393_settle_hint () =
  let tag = "D-0393 BAGUETTE_SETTLE_HINT" in
  let dir = Filename.temp_file "baguette_settle_hint" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "model.opb" in
  let run on =
    let pbp = Filename.concat dir "model.pbp" in
    let m = F.Builder.of_string ~file:"d0393_settle_hint" d0393_source in
    (* the CLI's default encoding, the bits arm included (this suite pins the order one) *)
    let comp =
      F.Compile.compile
        ~encoding_config:
          {
            (Baguette_proof.Encoding.resolve_config None) with
            Baguette_proof.Encoding.bits_above = Some 0;
          }
        m
    in
    let encoding = comp.F.Compile.encoding in
    let oc = open_out opb in
    Encoding.write_opb ~comments:[ tag ] encoding oc;
    close_out oc;
    let oc = open_out pbp in
    let writer = Writer.create ~audit:true oc in
    Encoding.start_proof encoding writer;
    let ctx = Justify.create ~writer ~encoding in
    let trace = Trace.create ~history:true () in
    let saved = !Trace.settle_hint in
    Trace.settle_hint := on;
    let outcome =
      Fun.protect
        ~finally:(fun () -> Trace.settle_hint := saved)
        (fun () ->
          Search.solve ~engine:comp.F.Compile.engine ~store:comp.F.Compile.store ~ctx
            ~check:(fun _ -> true)
            ~trace ())
    in
    close_out oc;
    (outcome, read_file pbp)
  in
  let hinted l = contains " : ~ " l in
  let strip l =
    match String.index_opt l ':' with
    | Some i when hinted l -> String.sub l 0 i ^ ";"
    | _ -> l
  in
  let o_on, p_on = run true in
  let o_off, p_off = run false in
  let on_lines = lines_of p_on in
  let n_hinted = List.length (List.filter hinted on_lines) in
  check (tag ^ ": a solution in both runs") (o_on = o_off && o_on <> Search.Unsat);
  check (Printf.sprintf "%s: on, %d hinted settled line(s)" tag n_hinted) (n_hinted > 0);
  check (tag ^ ": off, no hinted line") (not (List.exists hinted (lines_of p_off)));
  check
    (tag ^ ": the on proof without its hint lists is the off proof byte for byte")
    (String.concat "\n" (List.map strip on_lines) = p_off);
  (match run_veripb ~dir ~opb p_on with
  | Some ok ->
      check (tag ^ ": veripb accepts the proof with the switch on") ok;
      if not ok then Printf.printf "  veripb said:\n%s\n" !last_veripb_log
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- nothing was checked. This is not a pass.\n" tag);
  (* the first hinted line with its first hint (a hole line) removed *)
  let dropped = ref false in
  let mutated =
    List.map
      (fun l ->
        if (not !dropped) && hinted l then
          let i = String.index l '~' in
          let rest = String.sub l (i + 2) (String.length l - i - 2) in
          match String.index_opt rest ' ' with
          | Some j ->
              dropped := true;
              String.sub l 0 (i + 1) ^ String.sub rest j (String.length rest - j)
          | None -> l
        else l)
      on_lines
  in
  check (tag ^ ": a hint was removed") !dropped;
  match run_veripb ~dir ~opb (String.concat "\n" mutated) with
  | Some ok ->
      check (tag ^ ": veripb REJECTS the line once its first hint is removed") (not ok);
      check_rejection_is ~tag ~what:"the hinted line fails its RUP check"
        rup_rejection_wordings
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- nothing was checked. This is not a pass.\n" tag

(* D-0397, BAGUETTE_HINTS: a line written with the lines it rests on as its hint list,
   found and shown sufficient by [Rup_hints] before it is written. Two satisfiable models
   (the database is not contradictory, so a `rup` is judged and not vacuous, D-0066), each
   run with one set of sites on and with none:

     - element_learn_hole_sat's (M7-T25), on the CLI's default encoding (the bits arm
       included): the 1UIP learned clauses and the PB analysis's reason clauses ("learned",
       "reason");
     - D-0393's model on the ORDER encoding, whose [Linear] prunings are trace lines over
       their rows ("trace").

   Five checks each: the sites on write hinted lines and veripb accepts the proof; the
   search is the same with them off (the same outcome), and off writes no hinted line;
   and the first hinted line with its LAST hint removed -- the line whose propagation
   conflicts, which the list always ends on -- is REJECTED by the RUP check at that very
   line, in the checker's own words. *)
let test_d0397_hints ~tag ~source ~bits ~sites () =
  let dir = Filename.temp_file "baguette_hints" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "model.opb" in
  let run on =
    let saved = Rup_hints.sites () in
    Rup_hints.set_sites (if on then sites else Rup_hints.no_sites);
    Fun.protect
      ~finally:(fun () -> Rup_hints.set_sites saved)
      (fun () ->
        let pbp = Filename.concat dir "model.pbp" in
        let m = F.Builder.of_string ~file:"d0397_hints" source in
        let comp =
          F.Compile.compile
            ~encoding_config:
              {
                (Baguette_proof.Encoding.resolve_config None) with
                Baguette_proof.Encoding.bits_above = bits;
              }
            m
        in
        let encoding = comp.F.Compile.encoding in
        let oc = open_out opb in
        Encoding.write_opb ~comments:[ tag ] encoding oc;
        close_out oc;
        let oc = open_out pbp in
        let writer = Writer.create ~audit:true oc in
        Encoding.start_proof encoding writer;
        let ctx = Justify.create ~writer ~encoding in
        let trace = Trace.create ~history:true () in
        (* the CLI's free search: the CDCL loop and the single PB analysis (D-0367) *)
        let config =
          Search.free_search_pb_defaults
            {
              Search.default_config with
              Search.search = Search.Alternate;
              restarts =
                (match Baguette_core.Restart.of_string "luby" with
                | Ok p -> p
                | Error m -> failwith m);
              phase_saving = true;
              cdcl = true;
            }
        in
        let outcome =
          Search.solve ~config ~engine:comp.F.Compile.engine ~store:comp.F.Compile.store
            ~ctx
            ~check:(fun _ -> true)
            ~trace ()
        in
        close_out oc;
        (outcome, read_file pbp))
  in
  let hinted l = contains " : ~ " l in
  let o_on, p_on = run true in
  let o_off, p_off = run false in
  let on_lines = lines_of p_on in
  let n_hinted = List.length (List.filter hinted on_lines) in
  check (tag ^ ": the same outcome on and off") (o_on = o_off && o_on <> Search.Unsat);
  check (Printf.sprintf "%s: on, %d hinted line(s)" tag n_hinted) (n_hinted > 0);
  check (tag ^ ": off, no hinted line") (not (List.exists hinted (lines_of p_off)));
  (match run_veripb ~dir ~opb p_on with
  | Some ok ->
      check (tag ^ ": veripb accepts the proof with the hints") ok;
      if not ok then Printf.printf "  veripb said:\n%s\n" !last_veripb_log
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- nothing was checked. This is not a pass.\n" tag);
  (* the first hinted line with its last hint removed *)
  let at = ref 0 in
  let mutated =
    List.mapi
      (fun k l ->
        if !at = 0 && hinted l then
          let semi = String.rindex l ';' in
          let body = String.trim (String.sub l 0 semi) in
          match String.rindex_opt body ' ' with
          | Some j when String.length body > j + 1 && body.[j + 1] = '@' ->
              at := k + 1;
              String.sub body 0 j ^ " ;"
          | _ -> l
        else l)
      on_lines
  in
  check (tag ^ ": a hint was removed") (!at > 0);
  match run_veripb ~dir ~opb (String.concat "\n" mutated) with
  | Some ok ->
      check (tag ^ ": veripb REJECTS the line once its last hint is removed") (not ok);
      check_rejection_is ~tag ~what:"the hinted line fails its RUP check"
        rup_rejection_wordings;
      check
        (Printf.sprintf "%s: the rejection is at the line whose hint was removed (%d)" tag
           !at)
        (contains (Printf.sprintf "check.pbp:%d" !at) !last_veripb_log)
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- nothing was checked. This is not a pass.\n" tag

(* The same checks through the CLI, for the learned clause and the PB analysis's reason
   clauses: they are written on the CLI's free search (the CDCL loop, the single PB
   analysis), which the CLI assembles (bin/main.ml), on a satisfiable test model with
   learned clauses (BAGUETTE_SAT_PROOF=full keeps every line of a SAT answer's proof, D-0313,
   so that the lines are judged; BAGUETTE_SETTLE_HINT=0 in both runs, so that every hinted
   line is this record's). bin/main.exe is found above the test's directory as
   test_pb.ml's D-0379 lane finds it; a missing binary or checker is a failure. *)
let d0397_find rel =
  let rec up d n =
    if n > 6 then None
    else
      let p = Filename.concat d rel in
      if Sys.file_exists p then Some p
      else up (Filename.concat d Filename.parent_dir_name) (n + 1)
  in
  up (Sys.getcwd ()) 0

let test_d0397_cli ~tag ~model ~sites () =
  let tag = tag ^ " " ^ model in
  match
    ( d0397_find (Filename.concat "bin" "main.exe"),
      d0397_find (Filename.concat "test" (Filename.concat "models" (model ^ ".fzn"))) )
  with
  | None, _ -> check (tag ^ ": bin/main.exe is found above the test's directory") false
  | _, None -> check (tag ^ ": the model is found") false
  | Some exe, Some fzn -> (
      let dir = Filename.temp_file "baguette_hints_cli" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let run env name =
        let p = Filename.concat dir name in
        let rc =
          Sys.command
            (Printf.sprintf
               "env %s BAGUETTE_SAT_PROOF=full BAGUETTE_SETTLE_HINT=0 %s --proof %s %s > \
                %s 2>/dev/null"
               env (Filename.quote exe) (Filename.quote p) (Filename.quote fzn)
               (Filename.quote (p ^ ".out")))
        in
        (rc, read_file (p ^ ".out"), read_file (p ^ ".pbp"), p ^ ".opb")
      in
      let rc_on, out_on, p_on, opb = run ("BAGUETTE_HINTS=" ^ sites) "on" in
      let rc_off, out_off, p_off, _ = run "BAGUETTE_HINTS=0" "off" in
      let hinted l = contains " : ~ " l in
      let on_lines = lines_of p_on in
      let n_hinted = List.length (List.filter hinted on_lines) in
      check
        (tag ^ ": the same answer on and off")
        (rc_on = 0 && rc_off = 0 && out_on = out_off);
      check (Printf.sprintf "%s: on, %d hinted line(s)" tag n_hinted) (n_hinted > 0);
      check (tag ^ ": off, no hinted line") (not (List.exists hinted (lines_of p_off)));
      (match run_veripb ~dir ~opb p_on with
      | Some ok ->
          check (tag ^ ": veripb accepts the proof with the hints") ok;
          if not ok then Printf.printf "  veripb said:\n%s\n" !last_veripb_log
      | None ->
          incr failures;
          Printf.printf
            "FAIL %s: veripb not found -- nothing was checked. This is not a pass.\n" tag);
      let at = ref 0 in
      let mutated =
        List.mapi
          (fun k l ->
            if !at = 0 && hinted l then
              let semi = String.rindex l ';' in
              let body = String.trim (String.sub l 0 semi) in
              match String.rindex_opt body ' ' with
              | Some j when String.length body > j + 1 && body.[j + 1] = '@' ->
                  at := k + 1;
                  String.sub body 0 j ^ " ;"
              | _ -> l
            else l)
          on_lines
      in
      check (tag ^ ": a hint was removed") (!at > 0);
      match run_veripb ~dir ~opb (String.concat "\n" mutated) with
      | Some ok ->
          check (tag ^ ": veripb REJECTS the line once its last hint is removed") (not ok);
          check_rejection_is ~tag ~what:"the hinted line fails its RUP check"
            rup_rejection_wordings;
          check
            (Printf.sprintf "%s: the rejection is at the line whose hint was removed (%d)"
               tag !at)
            (contains (Printf.sprintf "check.pbp:%d" !at) !last_veripb_log)
      | None ->
          incr failures;
          Printf.printf
            "FAIL %s: veripb not found -- nothing was checked. This is not a pass.\n" tag)

(* D-0397, the simulation itself ([Rup_hints.find]) on a hand-made scene, no checker: the
   order variables x in 0..5 and y in 0..3 of a compiled model (their ladder ids are the
   encoding's), and the row x + y <= 4 as a candidate under a made-up id. The line
   `~x_ge_3 \/ ~y_ge_2` (x >= 3 and y >= 2 cannot both hold) needs the row and, for each
   bound, the ladder rows carrying it down to the declared lower bound: x_ge_3 -> x_ge_2 ->
   x_ge_1 and y_ge_2 -> y_ge_1, then the row last. [Rup_hints.lin_fast_rows] gives the same
   list without the simulation. A line the row does not refute (x >= 2 and y >= 2) gets no
   list; nor does one about a variable the candidates do not mention. *)
let test_d0397_find () =
  let tag = "D-0397 Rup_hints.find" in
  let m =
    F.Builder.of_string ~file:"d0397_find"
      {|
var 0..5: x :: output_var;
var 0..3: y :: output_var;
var 0..3: z :: output_var;
constraint int_lin_le([1,1],[x,y],4);
constraint int_lin_le([1,1],[y,z],5);
solve satisfy;
|}
  in
  let comp =
    F.Compile.compile
      ~encoding_config:
        {
          (Baguette_proof.Encoding.resolve_config None) with
          Baguette_proof.Encoding.bits_above = None;
        }
      m
  in
  let enc = comp.F.Compile.encoding in
  let lad x v = Option.get (Encoding.consistency_id enc x v) in
  let saved = Rup_hints.sites () in
  Rup_hints.set_sites Rup_hints.all_sites;
  Fun.protect
    ~finally:(fun () -> Rup_hints.set_sites saved)
    (fun () ->
      (* the row through the registry, as [Linear.make] registers it *)
      Rup_hints.register_row 999_999 (fun () -> ([ (1, "x"); (1, "y") ], 4));
      let cand = Option.get (Rup_hints.row enc 999_999) in
      let clause = [ Lit.negate (Lit.ge "x" 3); Lit.negate (Lit.ge "y" 2) ] in
      let want = [ lad "x" 2; lad "x" 1; lad "y" 1; 999_999 ] in
      (match Rup_hints.find enc ~clause [ cand ] with
      | Some (hs, []) ->
          check
            (Printf.sprintf "%s: the ladder rows then the row (%s)" tag
               (String.concat " " (List.map string_of_int hs)))
            (List.sort compare hs = List.sort compare want
            && List.nth hs (List.length hs - 1) = 999_999)
      | Some (_, _ :: _) -> check (tag ^ ": no root unit is asked") false
      | None -> check (tag ^ ": a list is found") false);
      (match Rup_hints.lin_fast_rows enc ~clause [ cand ] with
      | Some (_, hs) ->
          check
            (tag ^ ": the one-row path gives the same list")
            (List.sort compare hs = List.sort compare want)
      | None -> check (tag ^ ": the one-row path finds it") false);
      check
        (tag ^ ": a line the row does not refute gets no list")
        (Rup_hints.find enc
           ~clause:[ Lit.negate (Lit.ge "x" 2); Lit.negate (Lit.ge "y" 2) ]
           [ cand ]
        = None);
      check
        (tag ^ ": nor a line about a variable no candidate mentions")
        (Rup_hints.find enc ~clause:[ Lit.negate (Lit.ge "z" 3) ] [ cand ] = None))

(* D-0393, the ladder lemma that closes a long overshoot ([Trace.ladder_lemma]): over a
   model holding one order variable x in 0..30 and nothing else (satisfiable, so the line is
   judged and not vacuous), the lemma `~x_ge_25 \/ x_ge_3` is one hinted `rup` citing the 22
   ladder rows between, written once (a second ask answers the same id and writes nothing),
   accepted by veripb, and REJECTED by the RUP check once one of its hints is removed. *)
let test_d0393_ladder_lemma () =
  let tag = "D-0393 ladder lemma" in
  let dir = Filename.temp_file "baguette_ladder_lemma" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "model.opb" in
  let pbp = Filename.concat dir "model.pbp" in
  let m =
    F.Builder.of_string ~file:"d0393_lemma"
      "var 0..30: x :: output_var;\nsolve satisfy;\n"
  in
  let comp = F.Compile.compile m in
  let encoding = comp.F.Compile.encoding in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ tag ] encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof encoding writer;
  let ctx = Justify.create ~writer ~encoding in
  let trace = Trace.create () in
  let a = Trace.ladder_lemma ctx trace ~name:"x" ~high:25 ~low:3 in
  let b = Trace.ladder_lemma ctx trace ~name:"x" ~high:25 ~low:3 in
  Writer.conclusion ~audit:false writer Writer.No_conclusion;
  close_out oc;
  let proof = read_file pbp in
  let lemma_lines =
    List.filter
      (fun l -> contains "rup +1 ~x_ge_25 +1 x_ge_3 >= 1 : ~" l)
      (lines_of proof)
  in
  check (tag ^ ": written") (a <> None);
  check (tag ^ ": asked twice, one id") (a = b);
  check (tag ^ ": one line") (List.length lemma_lines = 1);
  let n_hints =
    match lemma_lines with
    | [ l ] ->
        List.length
          (List.filter (fun w -> starts_with "@c" w) (String.split_on_char ' ' l))
        - 1
    | _ -> 0
  in
  check (Printf.sprintf "%s: 22 ladder rows cited (%d)" tag n_hints) (n_hints = 22);
  (match run_veripb ~dir ~opb proof with
  | Some ok ->
      check (tag ^ ": veripb accepts it") ok;
      if not ok then Printf.printf "  veripb said:\n%s\n" !last_veripb_log
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- nothing was checked. This is not a pass.\n" tag);
  (* the 11th hint dropped *)
  let mutated =
    List.map
      (fun l ->
        if contains "rup +1 ~x_ge_25 +1 x_ge_3 >= 1 : ~" l then
          let ws = String.split_on_char ' ' l in
          let k = ref 0 in
          String.concat " "
            (List.filter
               (fun w ->
                 if starts_with "@c" w then (
                   incr k;
                   !k <> 12)
                 else true)
               ws)
        else l)
      (lines_of proof)
  in
  match run_veripb ~dir ~opb (String.concat "\n" mutated) with
  | Some ok ->
      check
        (tag ^ ": veripb REJECTS it once one ladder row is removed from its hints")
        (not ok);
      check_rejection_is ~tag ~what:"the lemma fails its RUP check" rup_rejection_wordings
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- nothing was checked. This is not a pass.\n" tag

let () =
  print_endline "";
  (match veripb with
  | None ->
      print_endline
        "  (veripb is not on PATH and not at ~/.local/bin/veripb -- every I-X1 check \
         below will FAIL, which is the intended behaviour: see docs/INVARIANTS.md.)"
  | Some _ -> ());
  let chain_proof = ref "" in
  List.iteri
    (fun i m ->
      let proof, _ = run_model m in
      if i = 0 then chain_proof := proof)
    models;
  byte_contract !chain_proof;
  List.iter run_fzn fzn_cases;
  test_ix10_closure ();
  test_ix10_content ();
  test_ix10_derive_ahead ~tag:"(M4-T1, a bound move)" ~src:ix10_hall_source
    ~claim:ix10_hall_line ~outcome:`Unsat ();
  test_ix10_derive_ahead ~tag:"(M4-T2, a hole)" ~src:ix10_regin_source
    ~claim:ix10_regin_line ~outcome:`Unsat ();
  test_ix10_derive_ahead ~tag:"(M7-T16, a gcc capacity push)" ~src:ix10_gcc_source
    ~claim:ix10_gcc_line ~outcome:`Sat ();
  test_ix10_derive_ahead ~use_order:true ~tag:"(M7-T21, a gcc rule C lower push)"
    ~src:m7t21_gcc_source ~claim:m7t21_gcc_line ~outcome:`Sat ();
  test_ix10_derive_ahead ~use_order:true ~tag:"(M7-T24, a gcc saturation hole)"
    ~src:m7t24_hole_source ~claim:m7t24_hole_line ~outcome:`Sat ();
  test_ix10_derive_ahead ~use_order:true ~tag:"(M4-T10, a cumulative time-table push)"
    ~src:ix10_cumul_source ~claim:ix10_cumul_line ~outcome:`Sat ();
  (let module E = Baguette_core.Cumulative_energy in
  let default = !E.level in
  E.level := E.Edge_finding;
  test_ix10_derive_ahead ~use_order:true ~tag:"(M25-gap-T3, an edge-finding push)"
    ~src:ix10_energy_source ~claim:ix10_energy_line ~outcome:`Unsat ();
  E.level := default);
  test_ix10_derive_ahead ~use_order:true ~tag:"(M7-T28, a member value two holes exclude)"
    ~src:ix10_member_source ~claim:ix10_member_line ~outcome:`Sat ();
  test_ix10_derive_ahead ~use_order:true ~tag:"(M18-coverage-T3, a circuit prevent)"
    ~src:ix10_circuit_source ~claim:ix10_circuit_line ~outcome:`Sat ();
  test_m7t21_element ();
  test_is4_gate ();
  test_m6t15_position_of ();
  test_m11t5_resync_and_levels ();
  test_d0311_trace_pol ();
  test_d0393_settle_hint ();
  test_d0397_cli ~tag:"D-0397 BAGUETTE_HINTS=learned,reason (bin/main.exe)"
    ~model:"element_learn_hole_sat" ~sites:"learned,reason" ();
  test_d0397_cli ~tag:"D-0397 BAGUETTE_HINTS=learned,reason (bin/main.exe)"
    ~model:"alldiff_regin_conflict_learn_sat" ~sites:"learned,reason" ();
  test_d0397_find ();
  test_d0397_hints ~tag:"D-0397 BAGUETTE_HINTS=trace" ~source:d0393_source ~bits:None
    ~sites:{ Rup_hints.no_sites with Rup_hints.trace = true }
    ();
  test_d0393_ladder_lemma ();
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "\ntrace unit tests passed"
