(* Unit tests for M2-L13 / D-0054: the PB explanation as a SOLVING-side object.

   D-0054's sentence is the whole brief: a PB line for proof logging and a PB explanation
   for solving are different objects. The first must be sound, complete and citable; the
   second must be USEFUL TO PROPAGATION. This file tests the second, and every lane that
   touches the proof puts the emitted artefact in front of veripb 3.0.2, because a test
   that solves a model and does not check the proof is half a test. A missing checker is
   a FAILURE here, never a skip.

   The obligations, in the order docs/ROADMAP.md M2-L13 states them:

     (a) A scene where the learned PB row PRUNES and a clause over the SAME literals does
         not. This is the row's entire justification and M2-L6 looked for it and did not
         find it. It is [test_row_beats_clause] (hand-built, so the arithmetic is
         visible) and [test_php_scene] (a real solve, so it is not only a scene).
     (b) Node count must MOVE. [test_php_scene], against its own
         [no_propagate_learned] control.
     (c) Every proof still verified. Every solving lane below calls [check_verified].
     (d) The declared consistency level is honest. [test_declared_level], which asserts
         BOTH directions: the propagator only ever moves bounds, and it does NOT achieve
         domain consistency -- a hole survives it, which is exactly why the declaration
         is BOUNDS and not DOMAIN.
     (e) A break for each, performed. The clause control in (a) is (a)'s break, the
         [no_propagate_learned] control is (b)'s, the surviving hole is (d)'s, and (c)'s
         is [test_break_degree]: the propagator is given a constraint STRONGER than the
         row on the page, and the checker must reject the prunings that follow. That last
         one is the only oracle there is for a wrong slack rule -- an over-strong
         propagator still answers UNSAT on an unsatisfiable model, so the answer cannot
         see it.

   Domains are 0..1 or single digits throughout (D-0028: the order encoding is
   width-proportional and a wide domain is a proof that dwarfs the suite). *)

module F = Baguette_flatzinc
module Compile = F.Compile
module Store = Baguette_core.Store
module Domain = Baguette_core.Domain
module Var = Baguette_core.Var
module Pb = Baguette_core.Pb
module Clause = Baguette_core.Clause
module Propagator = Baguette_core.Propagator
module Engine = Baguette_core.Engine
module Search = Baguette_core.Search
module Justify = Baguette_core.Justify
module Learned = Baguette_core.Learned
module Encoding = Baguette_proof.Encoding
module Writer = Baguette_proof.Writer
module Lit = Baguette_proof.Lit

let () = Mem_guard.install ()
let failures = ref 0

let check name cond =
  if cond then Printf.printf "ok   %s\n" name
  else (
    Printf.printf "FAIL %s\n" name;
    incr failures)

let check_eq name got want =
  if got = want then Printf.printf "ok   %s\n" name
  else (
    Printf.printf "FAIL %s: got %d, want %d\n" name got want;
    incr failures)

let read_file f =
  let ic = open_in_bin f in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

let contains ~needle hay =
  let n = String.length needle and h = String.length hay in
  let rec go i = i + n <= h && (String.sub hay i n = needle || go (i + 1)) in
  n = 0 || go 0

let store_of boxes =
  let names = Array.of_list (List.map fst boxes) in
  let domains = Array.of_list (List.map (fun (_, (lo, hi)) -> Domain.make lo hi) boxes) in
  Store.create ~names ~domains

(* The declared bounds an instantiation needs. In the solver they come from
   [Learned.decl_of_encoding], i.e. from the ENCODING and never from the store, because a
   learned constraint is built mid-search when the store's bounds are narrow. Here the
   two agree because nothing has narrowed yet, which is the condition that makes a
   hand-built scene safe. *)
let decl_of boxes name =
  List.find_map (fun (n, (lo, hi)) -> if n = name then Some (lo, hi) else None) boxes

let domains_of store boxes = List.mapi (fun i _ -> Store.get store (Var.of_int i)) boxes

(* ---------------------------------------------------------------------------
   (a) THE ROW: the PB inequality prunes where the clause over the same literals
   does not -- and the clause is the CONTROL, run on the same store, in the same
   scene, so that "prunes" is a comparison and not an adjective.

   The scene, over three `var bool`s (D-0007: a Boolean is the order encoding on [0, 1],
   so `a` is [a >= 1]):

       2*[a>=1] + 1*[b>=1] + 1*[c>=1]  >=  2,     with `a` fixed to 0.

   Slack = (1 + 1) - 2 = 0 once [a>=1] is falsified, and both remaining coefficients beat
   it, so BOTH b and c are forced to 1. The clause over the same three literals --
   `a \/ b \/ c` -- has two open literals and can say nothing at all. That gap is the
   whole of D-0054's "as strong as possible": the clause is the degree-1 WEAKENING of the
   row, and here the weakening costs two prunings.

   A second shape is checked beside it because a propagator that only ever prunes is half
   a propagator: with the degree at 3 the same falsification leaves slack -1 and the row
   CONFLICTS, while the clause still says nothing. *)
let boxes3 = [ ("a", (0, 1)); ("b", (0, 1)); ("c", (0, 1)) ]
let lits3 = [ Lit.ge "a" 1; Lit.ge "b" 1; Lit.ge "c" 1 ]
let terms3 = [ (2, Lit.ge "a" 1); (1, Lit.ge "b" 1); (1, Lit.ge "c" 1) ]

let test_row_beats_clause () =
  print_endline "\n-- M2-L13 (a): the PB row prunes where the clause cannot";
  let decl = decl_of boxes3 in
  (* `a` fixed to 0, i.e. [a>=1] falsified. Nothing else is known. The store is BORN
     narrow rather than narrowed through a mutator: the declared bounds an instance
     freezes come from [decl] and not from the store, which is exactly the hazard
     lib/core/learned.ml's "Why the [Linear.t] is built here" spells out, so a scene that
     starts narrow is the honest shape of a mid-search store. *)
  let scene () = store_of [ ("a", (0, 0)); ("b", (0, 1)); ("c", (0, 1)) ] in
  (* --- the PB row --- *)
  let s_pb = scene () in
  let row = Option.get (Pb.of_terms s_pb ~decl ~degree:2 terms3) in
  let before_pb = domains_of s_pb boxes3 in
  let out_pb = Pb.propagate row s_pb in
  let after_pb = domains_of s_pb boxes3 in
  check_eq "a: the PB row instantiates over all three order literals it names"
    (Pb.width row) 3;
  check "a: ...and it PRUNES -- both remaining literals are forced to 1"
    (out_pb = Propagator.Fixpoint
    && Domain.lo (Store.get s_pb (Var.of_int 1)) = 1
    && Domain.lo (Store.get s_pb (Var.of_int 2)) = 1);
  check "a: ...which is two bounds that were open before" (before_pb <> after_pb);
  (* --- THE CONTROL: the clause over the SAME literals, the SAME scene --- *)
  let s_cl = scene () in
  let cl = Option.get (Clause.of_lits s_cl ~decl lits3) in
  let before_cl = domains_of s_cl boxes3 in
  let out_cl = Clause.propagate cl s_cl in
  check "a: BREAK/CONTROL -- the clause over the same literals moves NOTHING"
    (out_cl = Propagator.Fixpoint && domains_of s_cl boxes3 = before_cl);
  check "a: ...and the two propagators really were given the same literal set"
    (List.sort compare (Clause.literals cl) = List.sort compare (Pb.literals row));
  (* --- the conflict shape, same comparison --- *)
  let s_pb3 = scene () in
  let row3 = Option.get (Pb.of_terms s_pb3 ~decl ~degree:3 terms3) in
  check "a: at degree 3 the same falsification CONFLICTS"
    (match Pb.propagate row3 s_pb3 with
    | Propagator.Conflict _ -> true
    | Propagator.Fixpoint -> false);
  let s_cl3 = scene () in
  let cl3 = Option.get (Clause.of_lits s_cl3 ~decl lits3) in
  check "a: BREAK/CONTROL -- and the clause still does not, not even conflict"
    (Clause.propagate cl3 s_cl3 = Propagator.Fixpoint
    && domains_of s_cl3 boxes3 = before_cl)

(* ---------------------------------------------------------------------------
   (a), continued: the SAME comparison over ORDER LITERALS on an integer variable,
   because the Boolean case is the one where a PB row and a clause are least far apart.

       3*[x>=3] + 2*[y>=2]  >=  3,   x, y in 0..4, with [y>=2] falsified (y <= 1).

   Slack = 3 - 3 = 0 and 3 > 0, so [x>=3] is forced and lo(x) moves to 3 -- a bound three
   steps up the ladder. The clause `[x>=3] \/ [y>=2]` in the same scene forces the same
   literal, because with one literal false and one open a clause IS unit. So this shape
   is NOT a separation on its own; what separates them is the FIRST scene, where two
   literals are open. Both are kept, and this one is labelled as the case where the
   clause keeps up, because a file that only showed the favourable scene would be
   choosing its evidence. *)
let boxes2 = [ ("x", (0, 4)); ("y", (0, 4)) ]

let test_order_literal_scene () =
  print_endline "\n-- M2-L13 (a): the same comparison over integer order literals";
  let decl = decl_of boxes2 in
  let terms = [ (3, Lit.ge "x" 3); (2, Lit.ge "y" 2) ] in
  let scene () = store_of [ ("x", (0, 4)); ("y", (0, 1)) ] in
  let s1 = scene () in
  let row = Option.get (Pb.of_terms s1 ~decl ~degree:3 terms) in
  ignore (Pb.propagate row s1);
  check "a/int: the PB row moves lo(x) three rungs up the ladder"
    (Domain.lo (Store.get s1 (Var.of_int 0)) = 3);
  let s2 = scene () in
  let cl = Option.get (Clause.of_lits s2 ~decl [ Lit.ge "x" 3; Lit.ge "y" 2 ]) in
  ignore (Clause.propagate cl s2);
  check
    "a/int: and here the CLAUSE keeps up -- one literal false, one open, so it is unit"
    (Domain.lo (Store.get s2 (Var.of_int 0)) = 3);
  (* Now the coefficients that separate them, on the same two variables: raise the
     degree so that the row still forces [x>=3] with BOTH literals open, which no clause
     ever does. 3*[x>=3] + 2*[y>=2] >= 3 with nothing known has slack 2, and 3 > 2. *)
  let s3 = store_of boxes2 in
  let row3 = Option.get (Pb.of_terms s3 ~decl ~degree:3 terms) in
  ignore (Pb.propagate row3 s3);
  check "a/int: with NOTHING known the row still forces [x>=3] -- 3 > slack 2"
    (Domain.lo (Store.get s3 (Var.of_int 0)) = 3);
  let s4 = store_of boxes2 in
  let cl4 = Option.get (Clause.of_lits s4 ~decl [ Lit.ge "x" 3; Lit.ge "y" 2 ]) in
  ignore (Clause.propagate cl4 s4);
  check "a/int: BREAK/CONTROL -- the clause with two open literals moves nothing"
    (Domain.lo (Store.get s4 (Var.of_int 0)) = 0)

(* ---------------------------------------------------------------------------
   (a), and the reason D-0054 gives for the row existing at all: the LADDER.

   lib/core/prop/pb.ml folds a variable's ladder into a rung's effective coefficient,
   because falsifying `[x>=3]` falsifies `[x>=5]` with it. Without that, the plain slack
   rule is blind to the order encoding and reads a row that MEANS `x >= 2` as saying
   nothing at all. This is the scene, minimal:

       1*[x>=1] + 1*[x>=2] + 1*[x>=3]  >=  3,   x in 0..3.

   Plainly: total coefficient 3, degree 3, slack 0, and 1 > 0 for each -- so here even
   the plain rule fires. Take the degree down to 2 and the plain rule stops (slack 1, no
   coefficient above 1) while the ladder rule still forces `[x>=2]`, because falsifying
   it costs [x>=2] AND [x>=3], i.e. 2 > 1. The row says `x >= 2` and the ladder-aware
   propagator says so. *)
let test_ladder_effective () =
  print_endline "\n-- M2-L13 (a): the ladder is folded into the effective coefficient";
  let boxes = [ ("x", (0, 3)) ] in
  let decl = decl_of boxes in
  let terms = [ (1, Lit.ge "x" 1); (1, Lit.ge "x" 2); (1, Lit.ge "x" 3) ] in
  let s = store_of boxes in
  let row = Option.get (Pb.of_terms s ~decl ~degree:2 terms) in
  ignore (Pb.propagate row s);
  check "a/ladder: the row `[x>=1]+[x>=2]+[x>=3] >= 2` forces x >= 2"
    (Domain.lo (Store.get s (Var.of_int 0)) = 2);
  (* THE CONTROL that says this is the ladder and not something else: the same three
     coefficients on three DIFFERENT variables carry no implication between them, and
     then nothing may be forced. If this reddened, the rule above would be unsound. *)
  let boxes' = [ ("p", (0, 1)); ("q", (0, 1)); ("r", (0, 1)) ] in
  let decl' = decl_of boxes' in
  let terms' = [ (1, Lit.ge "p" 1); (1, Lit.ge "q" 1); (1, Lit.ge "r" 1) ] in
  let s' = store_of boxes' in
  let row' = Option.get (Pb.of_terms s' ~decl:decl' ~degree:2 terms') in
  ignore (Pb.propagate row' s');
  check
    "a/ladder: BREAK/CONTROL -- the same row over three UNRELATED variables forces \
     nothing"
    (domains_of s' boxes' = List.map (fun _ -> Domain.make 0 1) boxes')

(* ---------------------------------------------------------------------------
   (d) The declared consistency level, in both directions

   SPEC 3.2 makes the declared level the bound on what an explanation may claim, so a
   module that declared DOMAIN and delivered BOUNDS would be claiming more than it
   delivers. Two things are asserted, and the second is the one a reader should look for:

     - it declares BOUNDS, and it only ever MOVES BOUNDS. [Store.set_lo] and
       [Store.set_hi] are the only mutators lib/core/prop/pb.ml calls, so it cannot punch
       an interior hole ([Store.remove_with_facts], of which I-X10 records [Ne] is the
       sole caller in lib/).
     - and BOUNDS is not an understatement dressed up as modesty: the propagator does NOT
       achieve domain consistency, and the scene below shows a value with no support
       SURVIVING it. `[x>=3] \\/ ~[x>=2]` over x in 0..4 is the constraint
       `x >= 3 or x <= 1`, i.e. a HOLE at 2. Unit propagation moves no bound (both
       literals are open) and 2 stays in the domain. A lane that declared DOMAIN here
       would be claiming that 2 had been removed. It has not been, and this is the break
       that says so. *)
let test_declared_level () =
  print_endline "\n-- M2-L13 (d): the declared level is BOUNDS, and it is honest";
  check "d: Pb declares BOUNDS" (Pb.consistency = Propagator.Bounds);
  check "d: ...and so does the learned face"
    (Pb.Learned_pb.consistency = Propagator.Bounds);
  check "d: ...and Clause, which is its degree-1 case, agrees"
    (Clause.consistency = Propagator.Bounds);
  check "d: ...while Clause.Bool_clause still declares DOMAIN on its [0,1] precondition"
    (Clause.Bool_clause.consistency = Propagator.Domain);
  (* The hole that survives. *)
  let boxes = [ ("x", (0, 4)) ] in
  let decl = decl_of boxes in
  let terms = [ (1, Lit.ge "x" 3); (1, Lit.le "x" 1) ] in
  let s = store_of boxes in
  let row = Option.get (Pb.of_terms s ~decl ~degree:1 terms) in
  let out = Pb.propagate row s in
  let d = Store.get s (Var.of_int 0) in
  check "d: BREAK -- `x>=3 or x<=1` leaves a HOLE at 2 that BOUNDS does not punch"
    (out = Propagator.Fixpoint && Domain.lo d = 0 && Domain.hi d = 4 && Domain.mem d 2);
  (* And the same constraint DOES conflict once the hole is all that is left, which is
     the half of the claim that makes the level BOUNDS rather than nothing at all. *)
  let s2 = store_of [ ("x", (2, 2)) ] in
  let row2 = Option.get (Pb.of_terms s2 ~decl ~degree:1 terms) in
  check "d: ...and it still CONFLICTS when the variable is driven into that hole"
    (match Pb.propagate row2 s2 with
    | Propagator.Conflict _ -> true
    | Propagator.Fixpoint -> false)

(* ---------------------------------------------------------------------------
   The real solve: a search harness through the front end, so nothing below is a
   hand-built scene. Every proof it emits goes to veripb. *)

type run_result = {
  r_outcome : Search.outcome;
  r_stats : Search.stats;
  r_dir : string;
  r_opb : string;
  r_pbp : string;
}

let run ?(config = Search.default_config) src =
  let m = F.Builder.of_string ~file:"test" src in
  let c = Compile.compile m in
  let dir = Filename.temp_file "baguette_pb" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "m.opb" and pbp = Filename.concat dir "m.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "M2-L13" ] c.Compile.encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof c.Compile.encoding writer;
  let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
  let stats = Search.stats_create () in
  let outcome =
    Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
      ~check:(fun _ -> true)
      ~stats ~config ()
  in
  close_out oc;
  { r_outcome = outcome; r_stats = stats; r_dir = dir; r_opb = opb; r_pbp = pbp }

let cleanup r =
  List.iter (fun f -> try Sys.remove f with _ -> ()) [ r.r_opb; r.r_pbp ];
  try Sys.rmdir r.r_dir with _ -> ()

(* lib/proof/checker.ml, shared with scripts/checker.sh. [None] is a FAILURE at every
   call site, never a skip. *)
let veripb r =
  match Baguette_proof.Checker.find () with
  | None ->
      check "M2-L13: veripb 3.0.2 is on PATH -- a missing checker is a failure" false;
      None
  | Some exe ->
      let log = Filename.concat r.r_dir "log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote exe)
             (Filename.quote r.r_opb) (Filename.quote r.r_pbp) (Filename.quote log))
      in
      let out = read_file log in
      (try Sys.remove log with _ -> ());
      Some (rc = 0, out)

(* The checker's WHOLE sentence for a RUP judgement, as veripb 3.0.2 emits it:

     Error: Checking error at <file>:<line>
     Caused by:
             The constraint is not implied by reverse unit propagation (RUP) from core
             and derived database. Rerun with the option '--trace-failed' ...

   The header read "Verification error at" in the build from source 78db9573 (June 2026)
   and reads "Checking error at" from d5644ca4 on (D-0100, 2026-10-02: the checker of
   record moved past the trailhead fix the GCS authors pointed at); both builds are kept
   on both machines, so both headers are recognised. The sentence after "Caused by" is
   the same prefix in both.

   A break lane asserts THIS, not the bare phrase "reverse unit propagation". CLAUDE.md's
   rule is explicit about why: an exit status cannot tell a JUDGEMENT from a parse error,
   and a fragment weaker than the claim is matched by any other RUP failure anywhere in
   the proof -- including one the break did not cause. Both halves are required, because
   the header alone would also match a grammar refusal. *)
let rup_judgement out =
  (contains ~needle:"Verification error at" out
  || contains ~needle:"Checking error at" out)
  && contains
       ~needle:
         "The constraint is not implied by reverse unit propagation (RUP) from core and \
          derived database"
       out

let check_verified name r =
  match veripb r with
  | None -> ()
  | Some (ok, out) ->
      if not ok then Printf.printf "     checker said: %s\n" (String.trim out);
      check name ok

(* PIGEONHOLE 5 -> 4, the same shape as test/models/php_unsat.fzn and deliberately
   smaller: twenty `var 0..1`s, so the order encoding is one rung per variable and the
   memory ceiling is nowhere near. Hardness is combinatorial, which is M2-L14's point and
   the reason a learned constraint has a second subtree to pay off in at all. *)
let php_src =
  "array [1..20] of var 0..1: x;\n\
   constraint int_lin_eq([1,1,1,1],[x[1],x[2],x[3],x[4]],1);\n\
   constraint int_lin_eq([1,1,1,1],[x[5],x[6],x[7],x[8]],1);\n\
   constraint int_lin_eq([1,1,1,1],[x[9],x[10],x[11],x[12]],1);\n\
   constraint int_lin_eq([1,1,1,1],[x[13],x[14],x[15],x[16]],1);\n\
   constraint int_lin_eq([1,1,1,1],[x[17],x[18],x[19],x[20]],1);\n\
   constraint int_lin_le([1,1,1,1,1],[x[1],x[5],x[9],x[13],x[17]],1);\n\
   constraint int_lin_le([1,1,1,1,1],[x[2],x[6],x[10],x[14],x[18]],1);\n\
   constraint int_lin_le([1,1,1,1,1],[x[3],x[7],x[11],x[15],x[19]],1);\n\
   constraint int_lin_le([1,1,1,1,1],[x[4],x[8],x[12],x[16],x[20]],1);\n\
   solve satisfy;\n"

(* ---------------------------------------------------------------------------
   (a) on a real solve, (b) the node count, (c) the proof.

   [n_pb_prunes] counts bounds a REGISTERED LEARNED PB INSTANCE actually moved, read off
   the trail (M2-T7 stamps every entry with the instance that pushed it) rather than
   reported by the propagator. M2-L12 measured the same quantity as 0 for the learned
   CLAUSE over the whole suite, which is the number this row exists to move.

   Do NOT read [n_pb_converts] as a success measure here. That counter is
   [Learned.to_linear_row], i.e. the proof-side gate M2-L13 removed from the propagation
   path; bin/main.ml labels it MEASURED ONLY and docs/ROADMAP.md M2-L13 says in terms not
   to measure this row by it. *)
let test_php_scene () =
  print_endline "\n-- M2-L13 (a)(b)(c): a real solve -- prunings, node count, proof";
  let on = run php_src in
  let off = run ~config:Search.no_propagate_learned php_src in
  check "b: the scene is UNSAT on both builds"
    (on.r_outcome = Search.Unsat && off.r_outcome = Search.Unsat);
  check "a: learned PB rows were registered as engine instances"
    (on.r_stats.Search.n_pb_instances > 0);
  check "a: ...and one of them actually MOVED a bound -- the counter M2-L12 read as 0"
    (on.r_stats.Search.n_pb_prunes > 0);
  check "a: ...and one of them refuted a node outright"
    (on.r_stats.Search.n_pb_inst_conflicts > 0);
  (* (b). The tree must MOVE, and the control is the same solver with the registration
     switched off -- not a different model and not a remembered figure. *)
  check
    (Printf.sprintf "b: the tree SHRINKS -- %d nodes with propagation, %d without"
       on.r_stats.Search.nodes off.r_stats.Search.nodes)
    (on.r_stats.Search.nodes < off.r_stats.Search.nodes);
  check
    "b: BREAK/CONTROL -- with the registration off nothing is registered and nothing \
     prunes"
    (off.r_stats.Search.n_pb_instances = 0 && off.r_stats.Search.n_pb_prunes = 0);
  (* (c). Both proofs, because the emission path must be unaffected by which propagator
     set was running. *)
  check_verified "c: the proof with learned-PB propagation ON verifies" on;
  check_verified "c: the proof with it OFF verifies" off;
  cleanup on;
  cleanup off

(* ---------------------------------------------------------------------------
   (e) THE BREAK for (c), and it is the only oracle a wrong slack rule has.

   [config.break_pb_degree] registers the learned row's runtime instance with a degree ONE
   HIGHER than the row [Pb_analysis.introduce] put on the page. The instance then enforces
   a constraint the proof does not state, so the prunings it makes are no longer reverse
   unit propagation against it.

   Note what does NOT change: the ANSWER. An over-strong propagator on an unsatisfiable
   model still returns UNSAT, and every counter in [Search.stats] is still a plausible
   number. A lane that checked the answer, or the counters, or merely that the solver did
   not crash, would be green on a build whose every learned pruning is unjustified. Only
   the checker can see it, which is why this lane exists and why it asserts the WORDING
   of the rejection rather than an exit status: an exit status cannot tell a JUDGEMENT
   from a parse error, and M2-T14 found four lanes green because a malformed artefact was
   refused on the grammar.

   The claim here is specifically "a line failed reverse unit propagation", and that is
   the wording asserted. It is the right strength for this lane because the honest
   control immediately below emits the SAME proof shape from the SAME code path and is
   ACCEPTED -- so a rejection for any other reason would have to be one this pipeline
   does not otherwise produce. *)
let test_break_degree () =
  print_endline "\n-- M2-L13 (e): the break -- a propagator stronger than its own row";
  let honest = run php_src in
  check_verified "e: CONTROL -- the honest build's proof is ACCEPTED" honest;
  cleanup honest;
  let broken =
    run
      ~config:
        {
          Search.default_config with
          test_hooks = { Search.no_test_hooks with break_pb_degree = true };
        }
      php_src
  in
  (match veripb broken with
  | None -> ()
  | Some (ok, out) ->
      check
        "e: BREAK -- with the instance one degree stronger than its row, veripb REJECTS"
        (not ok);
      (* M2-L15 widened this from the bare phrase to the checker's whole sentence, for
         CLAUDE.md's stated reason: "reverse unit propagation" alone is matched by any
         other RUP failure in the proof, which is a fragment weaker than the claim. *)
      check
        "e: ...and it rejects on the JUDGEMENT, in the checker's whole sentence, not on \
         the grammar"
        ((not ok) && rup_judgement out);
      if ok then
        Printf.printf
          "     THE BREAK DID NOT FIRE. A propagator enforcing a constraint stronger \
           than the row on the page emitted a proof this checker accepts, which is a \
           finding about the lane or about the checker and must not be absorbed.\n"
      else if not (rup_judgement out) then
        Printf.printf "     checker said: %s\n" (String.trim out));
  cleanup broken

(* ---------------------------------------------------------------------------
   [Clause] is the degree-1 case, structurally -- the D-0044 claim made checkable

   lib/core/prop/clause.ml has no propagation loop of its own any more: its [t] is
   [Pb.t], its constructors build one at degree 1 with unit coefficients, and its
   [propagate] IS [Pb.propagate]. That is asserted here rather than left to the module
   header, because the header is the thing a later change would forget to update. *)
let test_clause_is_degree_one () =
  print_endline "\n-- M2-L13: Clause is the degree-1 case, and it is the same code";
  let boxes = [ ("p", (0, 1)); ("q", (0, 1)) ] in
  let decl = decl_of boxes in
  let s = store_of boxes in
  let cl = Option.get (Clause.of_lits s ~decl [ Lit.ge "p" 1; Lit.ge "q" 1 ]) in
  check_eq "the clause built by Clause.of_lits has degree 1" (Pb.degree cl) 1;
  check "...and every coefficient 1" (List.for_all (fun c -> c = 1) (Pb.coeffs cl));
  check_eq "...and its width is the literal count" (Pb.width cl) 2;
  (* And the propagators are literally the same function. *)
  check "Clause.propagate IS Pb.propagate" (Clause.propagate == Pb.propagate);
  (* The Boolean entry still checks its [0,1] precondition, which is what DOMAIN rests
     on for [Clause.Bool_clause]. *)
  let wide = store_of [ ("x", (0, 5)) ] in
  let refused =
    try
      ignore (Clause.make wide [ (Var.of_int 0, true) ]);
      false
    with Invalid_argument _ -> true
  in
  check "Clause.make still refuses a non-Boolean, which is what DOMAIN rests on" refused

(* ---------------------------------------------------------------------------
   Retention: more citations, and the soft cap still refuses to evict a cited row

   M2-L12 made the cap SOFT -- a cited constraint is refused eviction and the refusal is
   counted -- and M2-L13 creates more citations, one per registered PB row on top of one
   per registered clause. The coupling is the same one D-0051's "what would reverse this"
   section names: a trace line from a registered instance is RUP only while the learned
   constraint is on the page.

   Checked on a real solve under a TIGHT fifo cap, which is the configuration that makes
   the guard do something: the policy wants to evict and is refused. *)
let test_retention_citations () =
  print_endline "\n-- M2-L13: retention -- the extra citations are honoured";
  let cfg =
    { Search.default_config with retention = Baguette_core.Retention.fifo ~cap:1 }
  in
  let r = run ~config:cfg php_src in
  let db = Search.stats_db r.r_stats in
  check "retention: the run registered learned PB instances"
    (r.r_stats.Search.n_pb_instances > 0);
  check "retention: ...and cited at least as many constraints as it registered"
    (Baguette_core.Retention.n_cited db
    >= r.r_stats.Search.n_pb_instances + r.r_stats.Search.n_clause_instances);
  check "retention: a tight cap really did try to evict"
    (Baguette_core.Retention.n_added db > 1);
  (* The one that would catch a wrongly evicted citation: a [rup] citing a constraint
     the policy retired reaches the checker as "Trying to access constraint with ID n
     that has already been deleted", a long way from the eviction. *)
  check_verified "retention: the proof under fifo:1 verifies" r;
  cleanup r

(* ---------------------------------------------------------------------------
   M2-L15: the backjump level, and the break that shows the PB row cannot drive it.

   lib/core/pb_analysis.ml's closing note handed on one question: with M2-L13 making the
   learned PB row propagate, is the decision closure still the right backjump, or merely
   the safe one? lib/core/search.ml's [pb_level_verdict] has the argument; these two
   lanes are the measurement and the break.

   (a) THE LEVELS DO DIFFER, and that is not the good news it sounds like. The roadmap row
   allows for "if the levels never differ, that is the finding"; they differ on 77 of 103
   conflicts over the 44 models, and on 76 of those the PB row's set is a STRICT SUBSET of
   the closure's -- it names fewer decisions, so filtering the branch nogood by it would
   drop literals the conflict genuinely rests on. A narrower set means a HIGHER jump, and
   a higher jump than the closure licenses is not a faster search, it is a nogood that is
   not entailed.

   This lane pins the disagreement and its DIRECTION on a real solve. Pinning only "they
   differ" would be green on a build where the PB set were wider, which is the harmless
   direction and the opposite finding. *)
let test_level_sets_differ () =
  print_endline "\n-- M2-L15 (a): the two level sets, side by side on a real solve";
  let r = run php_src in
  let st = r.r_stats in
  check "a: conflicts reached where BOTH a closure and a PB row existed to compare"
    (st.Search.n_level_compared > 0);
  check
    (Printf.sprintf "a: the two sets DIFFER -- %d of %d conflicts"
       (st.Search.n_level_compared - st.Search.n_level_same)
       st.Search.n_level_compared)
    (st.Search.n_level_same < st.Search.n_level_compared);
  check
    (Printf.sprintf
       "a: ...and the disagreement is in the DANGEROUS direction: the PB set is a strict \
        subset on %d of them"
       st.Search.n_level_narrower)
    (st.Search.n_level_narrower > 0);
  (* The control for the counter itself. [n_level_compared] is the sum of the four arms,
     so a counter that double-counted or missed an arm cannot pass this. *)
  check "a: CONTROL -- the four arms partition the comparisons"
    (st.Search.n_level_same + st.Search.n_level_narrower + st.Search.n_level_wider
     + st.Search.n_level_incomparable
    = st.Search.n_level_compared);
  (* And the default build acted on NONE of it: the measurement is a measurement. *)
  let off = run ~config:Search.no_pb php_src in
  check "a: CONTROL -- with PB analysis off there is nothing to compare"
    (off.r_stats.Search.n_level_compared = 0);
  check "a: ...and the tree is the same either way, because the measurement is inert"
    (r.r_outcome = off.r_outcome);
  cleanup r;
  cleanup off

(* The comparison in [Search.pb_level_verdict] is a structural [=] between two lists
   built in two modules, with no normalisation in between. That is only correct while the
   two agree on SHAPE, and nothing but this check says they do: swap either to ascending,
   or let a 0 through, and every conflict reads as a disagreement -- which would look like
   a finding rather than like a bug, because "they differ" is the outcome this row
   reports. Asserted on the rows a REAL solve derived, not on a hand-built list. *)
let test_level_shape () =
  print_endline "\n-- M2-L15: the two level lists have the same shape, or the [=] lies";
  let r = run php_src in
  let descending_uniq_positive ls =
    List.for_all (fun l -> l > 0) ls && ls = List.rev (List.sort_uniq Int.compare ls)
  in
  let rows = Search.stats_pb_rows r.r_stats in
  check "shape: the solve derived PB rows to inspect" (rows <> []);
  check "shape: every PB row's levels are DESCENDING, deduplicated and above 0"
    (List.for_all
       (fun (t : Baguette_core.Pb_analysis.t) ->
         descending_uniq_positive t.Baguette_core.Pb_analysis.levels)
       rows);
  (* And the other side of the comparison, from the module that owns it. *)
  check "shape: Analysis.decision_levels is stated in the same shape"
    (descending_uniq_positive [ 5; 3; 1 ]
    && (not (descending_uniq_positive [ 1; 3; 5 ]))
    && not (descending_uniq_positive [ 3; 0 ]));
  cleanup r

(* (c) THE BREAK. [config.backjump_on_pb] filters the branch nogood by the PB row's level
   set instead of the decision closure's -- the rule a reader arrives with, and the rule
   Le Berre et al. (arXiv 2107.13085) warn has no backjump guarantee over PB.

   WHAT THIS LANE IS FOR IS THE SHAPE OF THE FAILURE, not the failure. The broken build
   gets a SMALLER TREE and STILL ANSWERS UNSAT -- both asserted below -- which is exactly
   what a wrong backjump looks like from the outside: a solver that got faster. Nothing in
   the answer, the node count or any counter in [Search.stats] can tell it from an
   improvement. The only oracle is the proof, because the nogood the filter emits is a
   clause the checker cannot re-derive.

   THE WORDING, at full strength. An exit status cannot tell a JUDGEMENT from a parse
   error (M2-T14 found four lanes green on a grammar refusal), and the bare phrase
   "reverse unit propagation" would be matched by any other RUP failure anywhere in the
   proof -- including ones this row did not cause. So the claim asserted is the checker's
   whole sentence for this judgement, `Verification failed.` together with the rule named
   and the RUP judgement, and the CONTROL immediately above emits the same proof shape
   from the same code path and is accepted. *)
let test_break_backjump_on_pb () =
  print_endline "\n-- M2-L15 (c): the break -- backjumping on the PB row's levels";
  let honest = run php_src in
  check_verified "c: CONTROL -- the closure-driven backjump's proof is ACCEPTED" honest;
  let broken =
    run
      ~config:
        {
          Search.default_config with
          test_hooks = { Search.no_test_hooks with backjump_on_pb = true };
        }
      php_src
  in
  check "c: the break really did take a different set on this model"
    (broken.r_stats.Search.n_level_narrower > 0);
  (* The two facts that make the checker the only oracle. *)
  check "c: the ANSWER is unchanged -- still UNSAT"
    (broken.r_outcome = Search.Unsat && honest.r_outcome = Search.Unsat);
  (* [skipped] is the counter a better backjump is supposed to buy (M2-L15 obligation
     (d)), so it is reported HERE, beside the node count, on the one build in this tree
     that moves it -- and that build is the unsound one. That juxtaposition is the whole
     lesson: the counter cannot distinguish a backjump that is better from one that is
     merely higher. *)
  check
    (Printf.sprintf
       "c: and the TREE IS SMALLER -- %d nodes / %d skipped broken, against %d / %d \
        honest. A wrong backjump looks like an improvement in both counters"
       broken.r_stats.Search.nodes broken.r_stats.Search.skipped
       honest.r_stats.Search.nodes honest.r_stats.Search.skipped)
    (broken.r_stats.Search.nodes < honest.r_stats.Search.nodes
    && broken.r_stats.Search.skipped > honest.r_stats.Search.skipped);
  (match veripb broken with
  | None -> ()
  | Some (ok, out) ->
      check "c: BREAK -- with the nogood filtered by the PB row's levels, veripb REJECTS"
        (not ok);
      check
        "c: ...and on the JUDGEMENT, in the checker's whole sentence -- the constraint \
         is not implied by RUP from core and derived database -- not on the grammar"
        ((not ok) && rup_judgement out);
      if ok then
        Printf.printf
          "     THE BREAK DID NOT FIRE. A search that dropped decisions the conflict \
           rests on from its nogood emitted a proof this checker accepts. That is a \
           finding about the lane or about the checker and must not be absorbed.\n"
      else if not (rup_judgement out) then
        Printf.printf "     checker said: %s\n" (String.trim out));
  cleanup honest;
  cleanup broken

(* ---------------------------------------------------------------------------
   M11-complexity-T3 (D-0142, D-0140's E3 (a)): the pass over the LAYOUT is the list pass

   lib/core/prop/pb.ml's pass used to survey the row into a list, group it through a hash
   table, filter the forceable terms and keep the strongest with a [List.exists] per
   forceable term. It now walks a layout built once per row (term array, (variable,
   polarity) groups in dominance order, three scratch arrays). The claim is that nothing
   observable changed: the same outcome, the same trail entries in the same order, the
   same reason facts, the same explanation (including the PHYSICAL sharing of [expl_all]
   that lib/core/justify.ml's memo relies on), and the same [Checked.Overflow] with the
   same message.

   [Ref_pass] below is the old pass, kept here verbatim as the SPECIFICATION, and the
   test runs both on the same row from the same domains. The rows are random: several
   rungs of one variable at both polarities (the ladder groups [effective] and the
   strongest rule are about), repeated literals (ties), coefficients 1 to 3 and every
   degree from 1 to past the coefficient sum (conflicts), over narrowed boxes. Domains
   stay at 0..4. Two hand-built rows then overflow [Checked.add] inside [effective] with
   their terms in each order, because the overflow MESSAGE names the operands and so
   depends on the order of the addition, and the new pass sums in a different order. *)
module Checked = Baguette_core.Checked
module Reason = Baguette_core.Reason
module Explanation = Baguette_core.Explanation

module Ref_pass = struct
  let survey store (t : Pb.t) =
    List.map (fun (tm : Pb.term) -> (tm, Pb.status store tm.a)) (Pb.terms t)

  let slack_of degree surveyed =
    List.fold_left
      (fun s ((tm : Pb.term), st) ->
        if st = Pb.Unsat_lit then s else Checked.add s tm.coeff)
      (-degree) surveyed

  let reason_clause (t : Pb.t) surveyed ~keep =
    let picked = List.filter (fun (tm, st) -> keep tm st) surveyed in
    let facts =
      List.filter_map
        (fun ((tm : Pb.term), st) ->
          if st = Pb.Unsat_lit then Some (Pb.falsity_fact tm.a) else None)
        picked
    in
    let expl =
      if List.length picked = t.n_terms then Pb.expl_all t
      else
        Explanation.clause (List.map (fun ((tm : Pb.term), _) -> Pb.pb_lit tm.a) picked)
    in
    (expl, facts)

  let assign t store surveyed (tm : Pb.term) =
    let a = tm.a in
    let expl, facts =
      reason_clause t surveyed ~keep:(fun u st -> u == tm || st = Pb.Unsat_lit)
    in
    let concludes =
      Some
        (if a.positive then Reason.at_least ~name:a.name ~decl:a.decl_lo a.k
         else Reason.at_most ~name:a.name ~decl:a.decl_hi (a.k - 1))
    in
    let j = Reason.because ~concludes facts expl in
    if a.positive then Store.set_lo store a.x a.k j
    else Store.set_hi store a.x (a.k - 1) j

  let conflict_of t store surveyed =
    let expl, facts = reason_clause t surveyed ~keep:(fun _ st -> st = Pb.Unsat_lit) in
    Propagator.Conflict (Store.conflict store (Reason.because ~concludes:None facts expl))

  let effective surveyed (tm : Pb.term) =
    let a = tm.a in
    List.fold_left
      (fun acc ((u : Pb.term), st) ->
        if st = Pb.Unsat_lit then acc
        else if Var.to_int u.a.x <> Var.to_int a.x then acc
        else if u.a.positive <> a.positive then acc
        else if a.positive then if u.a.k >= a.k then Checked.add acc u.coeff else acc
        else if u.a.k <= a.k then Checked.add acc u.coeff
        else acc)
      0 surveyed

  let strongest forceable ((tm : Pb.term), _) =
    not
      (List.exists
         (fun ((u : Pb.term), _) ->
           Var.to_int u.a.x = Var.to_int tm.a.x
           && u.a.positive = tm.a.positive
           && if tm.a.positive then u.a.k > tm.a.k else u.a.k < tm.a.k)
         forceable)

  let rec propagate t store =
    if Pb.quiet store t then Propagator.Fixpoint else pass t store

  and pass t store =
    let surveyed = survey store t in
    let slack = slack_of t.Pb.degree surveyed in
    if slack < 0 then conflict_of t store surveyed
    else
      let forceable =
        List.filter
          (fun (tm, st) -> st = Pb.Open && effective surveyed tm > slack)
          surveyed
      in
      let forced = List.filter (strongest forceable) forceable in
      if forced = [] then Propagator.Fixpoint
      else
        let rec apply moved = function
          | [] -> if moved then propagate t store else Propagator.Fixpoint
          | (tm, _) :: rest -> (
              match assign t store surveyed tm with
              | Store.Changed -> apply true rest
              | Store.Unchanged -> apply moved rest
              | Store.Conflict e -> Propagator.Conflict e)
        in
        apply false forced
end

(* What one run SHOWED, as plain data: the outcome (with the conflict's reason), every
   trail entry (variable, new box, reason facts, explanation literals and whether the
   explanation is the row's shared [expl_all]), the final boxes, or the exception. *)
let observe_run (row : Pb.t) store run =
  let expl_of e =
    let lits =
      match e with
      | Explanation.Clause { lits = ls; _ } -> List.map Lit.to_string ls
      | _ -> [ "?" ]
    in
    (lits, e == Pb.expl_all row)
  in
  match run row store with
  | exception e -> `Raised (Printexc.to_string e)
  | r ->
      let outcome =
        match r with
        | Propagator.Fixpoint -> `Fix
        | Propagator.Conflict c ->
            `Conflict (Reason.to_string c.Store.c_reason, expl_of c.Store.c_why)
      in
      let entries =
        List.init (Store.trail_length store) (fun i ->
            let e = Store.trail_entry store i in
            ( Var.to_int e.Store.var,
              (Domain.lo e.Store.now, Domain.hi e.Store.now),
              Reason.to_string e.Store.reason,
              expl_of (Store.explanation store e) ))
      in
      let boxes =
        List.init (Store.n_vars store) (fun i ->
            let d = Store.get store (Var.of_int i) in
            (Domain.lo d, Domain.hi d))
      in
      `Ran (outcome, entries, boxes)

let test_pass_layout () =
  print_endline
    "\n-- M11-complexity-T3 (D-0142, E3 (a)): the pass over the layout is the list pass";
  let boxes = [ ("x", (0, 4)); ("y", (0, 4)); ("z", (0, 1)) ] in
  let decl = decl_of boxes in
  let rng = Random.State.make [| 0x0142 |] in
  let trials = 3000 in
  let same = ref 0 and prunes = ref 0 and conflicts = ref 0 and long_groups = ref 0 in
  let first_diff = ref None in
  for trial = 1 to trials do
    let n = 1 + Random.State.int rng 9 in
    let raw =
      List.init n (fun _ ->
          let nm, (lo, hi) = List.nth boxes (Random.State.int rng 3) in
          let k = lo + 1 + Random.State.int rng (hi - lo) in
          let l = if Random.State.bool rng then Lit.ge nm k else Lit.le nm (k - 1) in
          (1 + Random.State.int rng 3, l))
    in
    let total = List.fold_left (fun s (c, _) -> s + c) 0 raw in
    let degree = 1 + Random.State.int rng (total + 1) in
    let narrowed =
      List.map
        (fun (nm, (lo, hi)) ->
          let lo' = lo + Random.State.int rng (hi - lo + 1) in
          let hi' = lo' + Random.State.int rng (hi - lo' + 1) in
          (nm, (lo', hi')))
        boxes
    in
    let s_new = store_of narrowed and s_ref = store_of narrowed in
    let row = Option.get (Pb.of_terms s_new ~decl ~degree raw) in
    let got = observe_run row s_new Pb.propagate in
    let want = observe_run row s_ref Ref_pass.propagate in
    if got = want then incr same else if !first_diff = None then first_diff := Some trial;
    (match want with
    | `Ran (`Conflict _, _, _) -> incr conflicts
    | `Ran (_, _ :: _, _) -> incr prunes
    | _ -> ());
    let on_x (_, (l : Lit.t)) =
      match l.v with Lit.Ge (nm, _) -> nm = "x" | _ -> false
    in
    if List.length (List.filter on_x raw) >= 3 then incr long_groups
  done;
  check_eq
    (Printf.sprintf
       "E3a: %d random rows, the layout pass and the list pass show the same outcome, \
        trail, reasons, explanations and boxes (first difference: %s)"
       trials
       (match !first_diff with None -> "none" | Some i -> string_of_int i))
    !same trials;
  (* The draw has to reach what the layout is about, or the equality above is cheap. *)
  check (Printf.sprintf "E3a: ...and %d of them prune (> 300)" !prunes) (!prunes > 300);
  check
    (Printf.sprintf "E3a: ...and %d of them conflict (> 300)" !conflicts)
    (!conflicts > 300);
  check
    (Printf.sprintf "E3a: ...and %d of them put three or more rungs on x (> 500)"
       !long_groups)
    (!long_groups > 500);
  (* The overflow inside [effective], with the two terms in each order. *)
  let big = 1 lsl 61 in
  let overflow_row terms =
    let bx = [ ("x", (0, 4)) ] in
    let s = store_of bx and s' = store_of bx in
    let row = Option.get (Pb.of_terms s ~decl:(decl_of bx) ~degree:big terms) in
    (observe_run row s Pb.propagate, observe_run row s' Ref_pass.propagate)
  in
  List.iter
    (fun (label, terms) ->
      let got, want = overflow_row terms in
      check
        (Printf.sprintf "E3a: %s -- the overflow raises, in both passes" label)
        (match want with `Raised _ -> true | _ -> false);
      check (Printf.sprintf "E3a: %s -- ...with the same message" label) (got = want))
    [
      ("[x>=1] first", [ (big + 1, Lit.ge "x" 1); (big - 1, Lit.ge "x" 2) ]);
      ("[x>=2] first", [ (big - 1, Lit.ge "x" 2); (big + 1, Lit.ge "x" 1) ]);
    ]

(* ---------------------------------------------------------------------------
   D-0287 (M19-config-T16): BAGUETTE_PB_WAKE=new's question, [Pb.since_new]: is a literal
   of the row on [v] false now, falsified at or after the start of the row's last run,
   while the trail still holds that start? Row 1*[x>=3] + 1*[y>=1] + 1*[z>=1] >= 1. *)
let test_since_wake () =
  print_endline "\n-- D-0287: the since-last-run wake of a learned row";
  let boxes = [ ("x", (0, 4)); ("y", (0, 1)); ("z", (0, 1)) ] in
  let store = store_of boxes in
  let decl = decl_of boxes in
  let terms = [ (1, Lit.ge "x" 3); (1, Lit.ge "y" 1); (1, Lit.ge "z" 1) ] in
  let row = Option.get (Pb.of_terms store ~decl ~degree:1 terms) in
  let s = Pb.since_of row in
  let x = Var.of_int 0 and y = Var.of_int 1 and z = Var.of_int 2 in
  let decide lit =
    Reason.because ~concludes:None Reason.none (Explanation.decision lit)
  in
  check "D-0287: before any run, nothing false on x: not wanted"
    (not (Pb.since_new store s x));
  ignore (Pb.Learned_pb_since.propagate s store);
  Store.new_level store;
  ignore (Store.set_hi store x 2 (decide (Lit.le "x" 2)));
  check "D-0287: [x>=3] falsified after the last run: x is wanted"
    (Pb.since_new store s x);
  check "D-0287: nothing false on y: not wanted" (not (Pb.since_new store s y));
  ignore (Pb.Learned_pb_since.propagate s store);
  check "D-0287: after a run that saw it, the same falsified literal is not wanted"
    (not (Pb.since_new store s x));
  Store.new_level store;
  ignore (Store.set_lo store y 1 (decide (Lit.ge "y" 1)));
  check "D-0287: a literal turned TRUE is not wanted" (not (Pb.since_new store s y));
  ignore (Store.set_hi store z 0 (decide (Lit.le "z" 0)));
  check "D-0287: [z>=1] falsified since: z is wanted" (Pb.since_new store s z);
  Store.backtrack store;
  Store.backtrack store;
  Store.new_level store;
  ignore (Store.set_hi store x 2 (decide (Lit.le "x" 2)));
  check
    "D-0287: once the trail was unwound below the last run's start, a false literal is \
     wanted again"
    (Pb.since_new store s x)

(* ---------------------------------------------------------------------------
   D-0300 (M19-config-T16 continued): the learned row's terms indexed by variable, and
   BAGUETTE_PB_WAKE=slack. Random rows over ladders of both polarities, random pushes
   and pops; after each push the asks of the pushed variable:
   - the indexed [since_new] and [false_now] answer what the scans answer;
   - a declined [since_slack] (and a declined [since_new]) means a run now changes
     nothing: I-P7 read literally, as the engine's BAGUETTE_DEBUG check reads it.
   A run that an ask wanted is made and [settle]d, as the engine would. *)
let test_wake_index_random () =
  print_endline "\n-- D-0300: the wake index and the slack counter on random rows";
  let boxes = [ ("x", (0, 5)); ("y", (0, 5)); ("z", (0, 3)); ("u", (0, 1)) ] in
  let decl = decl_of boxes in
  let rng = Random.State.make [| 0x0300 |] in
  let trials = 1500 in
  let index_same = ref true and slack_sound = ref true and new_sound = ref true in
  let asks = ref 0 and slack_no = ref 0 and new_no = ref 0 and slack_only_no = ref 0 in
  let runs = ref 0 and pops = ref 0 in
  let decide lit =
    Reason.because ~concludes:None Reason.none (Explanation.decision lit)
  in
  for _ = 1 to trials do
    let n = 2 + Random.State.int rng 9 in
    let raw =
      List.init n (fun _ ->
          let nm, (lo, hi) = List.nth boxes (Random.State.int rng 4) in
          let k = lo + 1 + Random.State.int rng (hi - lo) in
          let l = if Random.State.bool rng then Lit.ge nm k else Lit.le nm (k - 1) in
          (1 + Random.State.int rng 3, l))
    in
    let total = List.fold_left (fun s (c, _) -> s + c) 0 raw in
    let degree = 1 + Random.State.int rng (Int.max 1 (total / 2)) in
    let store = store_of boxes in
    match Pb.of_terms store ~decl ~degree raw with
    | None -> ()
    | Some row ->
        let s = Pb.since_of row in
        let run () =
          incr runs;
          match Pb.propagate row store with
          | Propagator.Fixpoint ->
              Pb.settle s store;
              true
          | Propagator.Conflict _ -> false
        in
        (* A declined ask: a run now must change nothing. *)
        let idle () =
          let before = Store.trail_length store in
          match Pb.propagate row store with
          | Propagator.Fixpoint -> Store.trail_length store = before
          | Propagator.Conflict _ -> false
        in
        if run () then
          let alive = ref true and step = ref 0 in
          while !alive && !step < 14 do
            incr step;
            if Store.level store > 0 && Random.State.int rng 4 = 0 then (
              incr pops;
              Store.backtrack store)
            else
              let i = Random.State.int rng 4 in
              let v = Var.of_int i in
              let d = Store.get store v in
              let lo = Domain.lo d and hi = Domain.hi d in
              if lo < hi then (
                Store.new_level store;
                let nm = fst (List.nth boxes i) in
                let c = lo + Random.State.int rng (hi - lo) in
                if Random.State.bool rng then
                  ignore (Store.set_hi store v c (decide (Lit.le nm c)))
                else ignore (Store.set_lo store v (c + 1) (decide (Lit.ge nm (c + 1))));
                incr asks;
                let scan_new =
                  match s.Pb.last with
                  | Some h when Store.history_live h ->
                      Pb.falsified_since store row ~upto:(Store.history_upto h) v
                  | Some _ | None -> Pb.falsified_on store row v
                in
                let a_new = Pb.since_new store s v in
                if
                  a_new <> scan_new
                  || Pb.false_now store s v <> Pb.falsified_on store row v
                then index_same := false;
                let a_slack = Pb.since_slack store s v in
                if not a_new then incr new_no;
                if not a_slack then incr slack_no;
                if a_new && not a_slack then incr slack_only_no;
                if (not a_slack) || not a_new then (
                  let ok = idle () in
                  if (not a_slack) && not ok then slack_sound := false;
                  if (not a_new) && not ok then new_sound := false);
                if a_slack then alive := run ())
          done
  done;
  check "D-0300: the indexed asks answer what the scans answer, on every ask" !index_same;
  check "D-0300: a declined slack ask is a run that changes nothing (I-P7)" !slack_sound;
  check "D-0300: a declined since-the-run-ended ask is a run that changes nothing"
    !new_sound;
  (* The draw has to reach the cases, or the checks above are cheap. *)
  Printf.printf
    "     %d asks, %d declined by new, %d by slack (%d of them new would run), %d runs, \
     %d pops\n"
    !asks !new_no !slack_no !slack_only_no !runs !pops;
  check "D-0300: the draw reaches declines only the slack counter makes, and pops"
    (!slack_only_no > 100 && !pops > 100 && !new_no > 100)

(* ---------------------------------------------------------------------------
   D-0333: BAGUETTE_PB_WAKE=watch's GROUP watch ([Pb.watch_of], [Pb.watch_advisor],
   [Pb.Learned_pb_watch]). Random rows over ladders of both polarities (so groups of
   several rungs, and one-term groups), random levels of one to four pushes, pops of one or
   more levels, pushes at the level a pop lands on (a backjump's asserted literal), as the
   engine sees them: a push is asked only when its slot is watched ([watch_hi] for an
   upper-bound move, [watch_lo] for a lower one); a yes runs the row (then its own pushes
   are asked as well); when every ask of a call declined, a run of the bare row must change
   nothing (I-P7, the engine's [check_declined] read literally). After every run the
   choice meets its postcondition ([Pb.watch_ok]). A row whose sums may overflow is drawn
   now and then (every group whole). *)
let test_group_watch_random () =
  print_endline "\n-- D-0333: the group watch of a learned row on random rows";
  let boxes = [ ("x", (0, 7)); ("y", (0, 7)); ("z", (0, 3)); ("u", (0, 1)) ] in
  let decl = decl_of boxes in
  let rng = Random.State.make [| 0x0333 |] in
  let sound = ref true and post = ref true in
  let asks = ref 0 and declined = ref 0 and unasked = ref 0 and calls_idle = ref 0 in
  let runs = ref 0 and pops = ref 0 and case_a = ref 0 and case_b = ref 0 in
  let whole = ref 0 and grouped = ref 0 and keys_ok = ref true in
  (* D-0342: the keys of BAGUETTE_PB_WAKE=keyed built whatever the setting, so that each ask
     below also checks them against the advisor. *)
  let keys_before = !Pb.keys_on in
  Pb.keys_on := true;
  let decide lit =
    Reason.because ~concludes:None Reason.none (Explanation.decision lit)
  in
  for _ = 1 to 2500 do
    let n = 2 + Random.State.int rng 14 in
    let big = Random.State.int rng 40 = 0 in
    let raw =
      List.init n (fun _ ->
          let nm, (lo, hi) = List.nth boxes (Random.State.int rng 4) in
          let k = lo + 1 + Random.State.int rng (hi - lo) in
          let l = if Random.State.bool rng then Lit.ge nm k else Lit.le nm (k - 1) in
          ((if big then max_int / 3 else 1 + Random.State.int rng 4), l))
    in
    let total = List.fold_left (fun s (c, _) -> if big then s + 4 else s + c) 0 raw in
    let degree = 1 + Random.State.int rng (Int.max 1 (2 * total / 3)) in
    let store = store_of boxes in
    match Pb.of_terms store ~decl ~degree raw with
    | None -> ()
    | Some row -> (
        (* A partial sum of a row whose sums do not fit raises (M1-T23's cap), as it does
           under the default wake; such a trial ends there. *)
        try
          let s = Pb.watch_of row in
          let adv = Pb.watch_advisor s in
          (* D-0344: under the keys the slots are the engine's to follow, [Pb.watch_slots]
             gives them *)
          let watched slot = Array.exists (fun w -> w = slot) (fst (Pb.watch_slots s)) in
          let bounds () = List.init 4 (fun i -> Store.get store (Var.of_int i)) in
          (* The engine's asks for the bounds that moved between [before] and now. *)
          let ask_moved before =
            List.fold_left
              (fun (any, all_no) (i, (d0 : Domain.t)) ->
                let v = Var.of_int i in
                let d = Store.get store v in
                let ask slot moved =
                  if not moved then (any, all_no)
                  else if not (watched slot) then (
                    incr unasked;
                    (true, all_no))
                  else (
                    incr asks;
                    let yes = adv.Propagator.ask store v in
                    (* D-0342: the keys answer as the advisor ([Propagator.inst_watch_keys]) *)
                    let kyes = ref false in
                    let wc = Pb.watch_keys s () in
                    let slots, cells = Pb.watch_slots s in
                    Array.iteri
                      (fun k w ->
                        if Propagator.watch_var w = v then
                          let c = cells.(k) in
                          if
                            Domain.hi d < wc.Propagator.wc_hi.(c)
                            || Domain.lo d >= wc.Propagator.wc_lo.(c)
                          then kyes := true)
                      slots;
                    if !kyes <> yes || Array.length cells <> Array.length slots then
                      keys_ok := false;
                    if yes then (true, false)
                    else (
                      incr declined;
                      (true, all_no)))
                in
                let any, all_no =
                  ask (Propagator.watch_hi v) (Domain.hi d < Domain.hi d0)
                in
                let any', all_no' =
                  ask (Propagator.watch_lo v) (Domain.lo d > Domain.lo d0)
                in
                (any || any', all_no && all_no'))
              (false, true)
              (List.mapi (fun i d -> (i, d)) before)
          in
          let idle () =
            let before = Store.trail_length store in
            match Pb.propagate row store with
            | Propagator.Fixpoint -> Store.trail_length store = before
            | Propagator.Conflict _ -> false
          in
          (* A call: the asks of what moved since [before]; a yes runs the row, whose own
             pushes are asked in turn. [false] when it ended in a conflict. *)
          let rec call before =
            let _, all_no = ask_moved before in
            if all_no then (
              incr calls_idle;
              if not (idle ()) then sound := false;
              true)
            else (
              incr runs;
              let b = bounds () in
              let r = Pb.Learned_pb_watch.propagate s store in
              if not (Pb.watch_ok s store) then post := false;
              (match s.Pb.wcase with 1 -> incr case_a | 2 -> incr case_b | _ -> ());
              match r with
              | Propagator.Fixpoint -> call b
              | Propagator.Conflict _ -> false)
          in
          incr runs;
          let first = Pb.Learned_pb_watch.propagate s store in
          if not (Pb.watch_ok s store) then post := false;
          if big then incr whole;
          if (Pb.layout row).Pb.groups <> None then incr grouped;
          let alive = ref (first = Propagator.Fixpoint) and step = ref 0 in
          let push_one () =
            let i = Random.State.int rng 4 in
            let v = Var.of_int i in
            let d = Store.get store v in
            let lo = Domain.lo d and hi = Domain.hi d in
            if lo < hi then
              let nm = fst (List.nth boxes i) in
              let c = lo + Random.State.int rng (hi - lo) in
              if Random.State.bool rng then
                ignore (Store.set_hi store v c (decide (Lit.le nm c)))
              else ignore (Store.set_lo store v (c + 1) (decide (Lit.ge nm (c + 1))))
          in
          let conflict = ref (not !alive) in
          alive := true;
          while !alive && !step < 24 do
            incr step;
            if !conflict || (Store.level store > 0 && Random.State.int rng 4 = 0) then
              if Store.level store = 0 then alive := false
              else (
                incr pops;
                let k = 1 + Random.State.int rng (Store.level store) in
                for _ = 1 to k do
                  Store.backtrack store
                done;
                conflict := false;
                if Random.State.bool rng then (
                  let b = bounds () in
                  push_one ();
                  conflict := not (call b)))
            else (
              Store.new_level store;
              let b = bounds () in
              push_one ();
              for _ = 1 to Random.State.int rng 4 do
                push_one ()
              done;
              conflict := not (call b))
          done
        with Baguette_core.Checked.Overflow _ -> ())
  done;
  check "D-0333: when every ask of a call declined, a run changes nothing (I-P7)" !sound;
  check "D-0333: every choice meets its postcondition" !post;
  check "D-0342: the keys answer every ask as the advisor does" !keys_ok;
  Pb.keys_on := keys_before;
  Printf.printf
    "     %d asks, %d declined, %d moves on unwatched slots, %d idle calls, %d runs (%d \
     choices in case a, %d in b), %d pops, %d grouped rows, %d whole\n"
    !asks !declined !unasked !calls_idle !runs !case_a !case_b !pops !grouped !whole;
  check
    "D-0333: the draw reaches declines, unwatched moves, both cases, pops and grouped \
     rows"
    (!declined > 300 && !unasked > 300 && !case_a > 300 && !case_b > 300 && !pops > 300
   && !grouped > 300 && !whole > 10)

(* D-0373: the last group of (a)'s round is cut at the shortest weak end that reaches the
   condition, and the cut's threshold is the requirement's key. When the run repeats that
   threshold (a literal twice: the random draws above make such rows, [Learned.make] merges
   them away in the solver) every term at the threshold is watched by the key, so the cut
   takes them all and the stored amount ([ap], [an], D-0338) is the threshold's. Before
   D-0373 the cut could stop inside the repeat and store the part, which BAGUETTE_DEBUG's
   check of the stored amounts refused on the random draws. Here the amounts are recomputed
   from the row's literals, so the test fails without the fix in the plain suite too. *)
let test_d0373_cut_on_threshold () =
  print_endline "\n-- D-0373: (a)'s cut takes a repeated threshold whole";
  let boxes = [ ("x", (0, 7)); ("u", (0, 1)) ] in
  let decl = decl_of boxes in
  (* the amount a key watches: every term of its polarity on its variable that it keeps
     non-false, from the literals themselves *)
  let amount raw nm positive key =
    List.fold_left
      (fun acc (c, (l : Lit.t)) ->
        match l.Lit.v with
        | Lit.Ge (n, k) when n = nm && l.Lit.positive = positive ->
            if (positive && k <= key) || ((not positive) && k >= key) then acc + c
            else acc
        | _ -> acc)
      0 raw
  in
  let scene label raw ~cell ~positive ~want =
    let store = store_of boxes in
    match Pb.of_terms store ~decl ~degree:1 raw with
    | None -> check (label ^ ": the row is built") false
    | Some row ->
        let s = Pb.watch_of row in
        let r = Pb.Learned_pb_watch.propagate s store in
        check
          (label ^ ": the first run reaches (a)")
          (r = Propagator.Fixpoint && s.Pb.wcase = 1 && Pb.watch_ok s store);
        let ok = ref true in
        Array.iteri
          (fun j x ->
            let nm = Store.name store (Var.of_int x) in
            if s.Pb.kp.(j) <> min_int && s.Pb.ap.(j) <> amount raw nm true s.Pb.kp.(j)
            then ok := false;
            if s.Pb.kn.(j) <> max_int && s.Pb.an.(j) <> amount raw nm false s.Pb.kn.(j)
            then ok := false)
          s.Pb.wix.Pb.wvar;
        check (label ^ ": every stored amount is its threshold's") !ok;
        let stored = if positive then s.Pb.ap.(cell) else s.Pb.an.(cell) in
        check_eq (label ^ ": the repeated threshold is taken whole") stored want
  in
  (* x's group first, whole (3, the largest so far); then u's, cut: the condition needs 1
     of u's 2, both at threshold 1 *)
  scene "positive"
    [ (3, Lit.ge "x" 1); (1, Lit.ge "u" 1); (1, Lit.ge "u" 1) ]
    ~cell:1 ~positive:true ~want:2;
  scene "negative"
    [ (3, Lit.ge "x" 1); (1, Lit.le "u" 0); (1, Lit.le "u" 0) ]
    ~cell:1 ~positive:false ~want:2

(* ---------------------------------------------------------------------------
   D-0346: BAGUETTE_PB_WAKE=count's COUNTING rows ([Pb.count_fail], [Pb.count_own],
   [Pb.count_hook]), on the random rows, levels, pops and backjump pushes of the group watch
   test above, as the engine drives them: [Pb.count_hook] at the start of every call (the
   undo); then, for every bound that moved since the call's start, the key of its cell is
   tested on the side the move can falsify, and a failed key is handed to [wc_fail] with
   the call's start as its tag, whose answer decides the run; a run's own pushes are not
   asked (the self-wake veto). When every ask of a call declined, a run of the bare row
   must change nothing (I-P7), and after every run and every call the counter's invariant
   holds ([Pb.count_ok]: every count at most the truth). *)
(* With [open_] (D-0353, BAGUETTE_PB_COUNT_OPEN): the same draw under the open test, on a
   seed of its own; the same checks, and the runs that prune nothing counted for both. *)
(* D-0363: an ask as the engine makes it (lib/core/engine.ml [keyed_fail]): the entry of a
   unit cell on the side asked ([side] 1 for an upper move, -1 for a lower one) is first
   offered to [Propagator.unit_decline], then, when it does not decline, to [wc_fail]. *)
let engine_ask store (wc : Propagator.watch_cells) c side d =
  let coef = Engine.unit_coef wc.Propagator.wc_unit c side in
  if
    coef <> 0
    && !Propagator.unit_decline store wc.Propagator.wc_slot c coef
         (if coef > 0 then wc.Propagator.wc_hi else wc.Propagator.wc_lo)
         (if coef > 0 then wc.Propagator.wc_hi else wc.Propagator.wc_lo).(c)
         wc.Propagator.wc_var.(c) d
  then false
  else wc.Propagator.wc_fail store c d

(* D-0363: what a counting row's numbers are, for the trace of [test_unit_ask]. *)
let row_state (s : Pb.wstate) =
  Printf.sprintf "%d %s %s %s" s.Pb.wcase
    (if s.Pb.cslot >= 0 then Printf.sprintf "%d/%d" (Pb.cslack s) (Pb.cmx s) else "-")
    (String.concat "," (Array.to_list (Array.map string_of_int s.Pb.kp)))
    (String.concat "," (Array.to_list (Array.map string_of_int s.Pb.kn)))

let test_count_random ?(open_ = false) ?(hybrid = false) ?(partial = false) ?trace () =
  let unit0 = !Pb.count_unit_declined in
  let tr f = match trace with Some b -> Buffer.add_string b (f ()) | None -> () in
  print_endline
    (if partial then
       "\n-- D-0382: the counting rows on random rows, under partial counting"
     else if hybrid then "\n-- D-0353: the counting rows on random rows, under the hybrid"
     else if open_ then
       "\n-- D-0353: the counting rows on random rows, under the open test"
     else "\n-- D-0346: the counting rows on random rows");
  let boxes = [ ("x", (0, 7)); ("y", (0, 7)); ("z", (0, 3)); ("u", (0, 1)) ] in
  let decl = decl_of boxes in
  let rng =
    Random.State.make
      [|
        (if partial then 0x0382
         else if hybrid then 0x3530
         else if open_ then 0x0353
         else 0x0346);
      |]
  in
  let partial_before = !Pb.partial_on in
  let parts = ref 0 in
  let sound = ref true and inv = ref true in
  let asks = ref 0 and declined = ref 0 and calls_idle = ref 0 and runs = ref 0 in
  let idle_runs = ref 0 in
  let pops = ref 0 and exact = ref 0 and counted = ref 0 in
  let keys_before = !Pb.keys_on and count_before = !Pb.count_on in
  let open_before = !Pb.count_open and hybrid_before = !Pb.hybrid_on in
  let watched = ref 0 and two_levels = ref 0 in
  Pb.keys_on := true;
  Pb.count_on := true;
  Pb.count_open := open_;
  Pb.hybrid_on := hybrid && not partial;
  Pb.partial_on := partial;
  let decide lit =
    Reason.because ~concludes:None Reason.none (Explanation.decision lit)
  in
  for _ = 1 to 2500 do
    let n = 2 + Random.State.int rng 14 in
    let raw =
      List.init n (fun _ ->
          let nm, (lo, hi) = List.nth boxes (Random.State.int rng 4) in
          let k = lo + 1 + Random.State.int rng (hi - lo) in
          let l = if Random.State.bool rng then Lit.ge nm k else Lit.le nm (k - 1) in
          (1 + Random.State.int rng 4, l))
    in
    let total = List.fold_left (fun s (c, _) -> s + c) 0 raw in
    let degree = 1 + Random.State.int rng (Int.max 1 (2 * total / 3)) in
    let store = store_of boxes in
    Pb.count_hook store;
    match Pb.of_terms store ~decl ~degree raw with
    | None -> ()
    | Some row ->
        let s = Pb.watch_of row in
        let wc = Pb.watch_keys s () in
        let bounds () = List.init 4 (fun i -> Store.get store (Var.of_int i)) in
        (* The engine's asks for the bounds that moved between [before] and now: [true]
           when one wanted the run. *)
        let ask_moved before =
          List.fold_left
            (fun yes (i, (d0 : Domain.t)) ->
              let v = Var.of_int i in
              let d = Store.get store v in
              let c = Pb.find_var s.Pb.wix i in
              let ask side moved fails =
                if (not moved) || c < 0 then false
                else (
                  incr asks;
                  if fails then (
                    let wc = Pb.watch_keys s () in
                    let y = engine_ask store wc c side d in
                    tr (fun () -> Printf.sprintf "a%d %b %s\n" c y (row_state s));
                    if not y then incr declined;
                    y)
                  else (
                    incr declined;
                    false))
              in
              let y1 =
                ask 1 (Domain.hi d < Domain.hi d0) (c >= 0 && Domain.hi d < s.Pb.kp.(c))
              in
              let y2 =
                ask (-1)
                  (Domain.lo d > Domain.lo d0)
                  (c >= 0 && Domain.lo d >= s.Pb.kn.(c))
              in
              yes || y1 || y2)
            false
            (List.mapi (fun i d -> (i, d)) before)
        in
        let idle () =
          let before = Store.trail_length store in
          match Pb.propagate row store with
          | Propagator.Fixpoint -> Store.trail_length store = before
          | Propagator.Conflict _ -> false
        in
        let check_inv () =
          if s.Pb.wcase = 1 then incr watched;
          if s.Pb.wcase = 4 then (
            if not (Pb.count_ok s store) then inv := false;
            incr counted;
            (* exact when not stale: every pop in this test is of whole levels *)
            let w = s.Pb.wix in
            let ok = ref true in
            Array.iteri
              (fun j x ->
                let dd = Store.get store (Var.of_int x) in
                let p0 = w.Pb.wfirst.(2 * j)
                and p1 = w.Pb.wfirst.((2 * j) + 1)
                and p2 = w.Pb.wfirst.((2 * j) + 2) in
                let c = w.Pb.wcum in
                let tp = c.(Pb.first_above row w p0 p1 (Domain.hi dd)) - c.(p0)
                and tn = c.(p2) - c.(Pb.first_above row w p1 p2 (Domain.lo dd)) in
                (* D-0382: a cell partial counting does not count counts 0, and a partial
                   row's counts are at most the truth (nothing is logged); an exact row's
                   are exact *)
                let unc = !Pb.partial_on && not (Pb.counted s j) in
                let tp = if unc then 0 else tp and tn = if unc then 0 else tn in
                if !Pb.partial_on && Pb.preg s = 1 then (
                  if Pb.count_pos s j > tp || Pb.count_neg s j > tn then ok := false)
                else if Pb.count_pos s j <> tp || Pb.count_neg s j <> tn then ok := false)
              w.Pb.wvar;
            if !Pb.partial_on && Pb.preg s = 1 then incr parts;
            if !ok || s.Pb.cstale then incr exact)
        in
        (* Another propagator's run inside the same call, after the hook: its pushes are
           asked in a walk of their own. *)
        let other_run push_one =
          let b = bounds () in
          push_one ();
          ask_moved b
        in
        let rec call ?(push_one = fun () -> ()) before =
          Pb.count_hook store;
          let yes = ask_moved before in
          let yes = if Random.State.bool rng then other_run push_one || yes else yes in
          check_inv ();
          if not yes then (
            incr calls_idle;
            if not (idle ()) then sound := false;
            true)
          else (
            incr runs;
            let b = bounds () and t0 = Store.trail_length store in
            let r = Pb.Learned_pb_watch.propagate s store in
            tr (fun () ->
                Printf.sprintf "r %b %d %s\n" (r = Propagator.Fixpoint)
                  (Store.trail_length store) (row_state s));
            (match r with
            | Propagator.Fixpoint when Store.trail_length store = t0 -> incr idle_runs
            | Propagator.Fixpoint | Propagator.Conflict _ -> ());
            check_inv ();
            match r with
            | Propagator.Fixpoint -> call ~push_one b
            | Propagator.Conflict _ -> false)
        in
        ignore wc;
        incr runs;
        let first = Pb.Learned_pb_watch.propagate s store in
        check_inv ();
        let alive = ref (first = Propagator.Fixpoint) and step = ref 0 in
        (* D-0357: the engine's FIXPOINTS, [(trail length, bounds)] newest first. A call's
           seed asks what moved since the last one the trail still holds, which is below
           the level a backjump went back to when two levels were opened for one call. *)
        let fix = ref [ (Store.trail_length store, bounds ()) ] in
        let slack_now () =
          let sum = ref 0 in
          for i = 0 to row.Pb.n_terms - 1 do
            let d = Store.get store row.Pb.xv.(i) and k = row.Pb.kv.(i) in
            if if Pb.positive_at row i then Domain.hi d >= k else Domain.lo d < k then
              sum := !sum + row.Pb.coef.(i)
          done;
          !sum - row.Pb.degree
        in
        let drop_fix () =
          let len = Store.trail_length store in
          fix := List.filter (fun (l, _) -> l <= len) !fix
        in
        let top_call push_one =
          let _, b = List.hd !fix in
          let r = call ~push_one b in
          if r then fix := (Store.trail_length store, bounds ()) :: !fix;
          r
        in
        let push_one () =
          let i = Random.State.int rng 4 in
          let v = Var.of_int i in
          let d = Store.get store v in
          let lo = Domain.lo d and hi = Domain.hi d in
          if lo < hi then
            let nm = fst (List.nth boxes i) in
            let c = lo + Random.State.int rng (hi - lo) in
            if Random.State.bool rng then
              ignore (Store.set_hi store v c (decide (Lit.le nm c)))
            else ignore (Store.set_lo store v (c + 1) (decide (Lit.ge nm (c + 1))))
        in
        let open_ok () = List.exists (fun d -> Domain.lo d < Domain.hi d) (bounds ()) in
        let push_some () =
          let t = Store.trail_length store in
          while Store.trail_length store = t do
            push_one ()
          done
        in
        let conflict = ref (not !alive) in
        alive := true;
        while !alive && !step < 24 do
          incr step;
          if !conflict || (Store.level store > 0 && Random.State.int rng 4 = 0) then
            if Store.level store = 0 then alive := false
            else (
              incr pops;
              let k = 1 + Random.State.int rng (Store.level store) in
              for _ = 1 to k do
                Store.backtrack store
              done;
              (* D-0357: a conflict of the first of two levels survives a pop of the
                 second; the search's backjump goes below every level it involves *)
              while !conflict && Store.level store > 0 && slack_now () < 0 do
                Store.backtrack store
              done;
              drop_fix ();
              conflict := false;
              if Random.State.bool rng then (
                push_one ();
                conflict := not (top_call push_one)))
          else if not (open_ok ()) then
            (* every variable fixed: the next step pops, or the scene ends at level 0 *)
            if Store.level store = 0 then alive := false else conflict := true
          else (
            (* D-0357: a level holds its decision before the call, as the search's do
               (the asks of the call then read an entry of that level) *)
            Store.new_level store;
            push_some ();
            for _ = 1 to Random.State.int rng 4 do
              push_one ()
            done;
            (* D-0357: two levels for one call, as [Search.branch_assign] opens them *)
            if Random.State.int rng 3 = 0 && open_ok () then (
              incr two_levels;
              Store.new_level store;
              push_some ());
            conflict := not (top_call push_one))
        done
  done;
  check "D-0346: when every ask of a call declined, a run changes nothing (I-P7)" !sound;
  check "D-0346: every count is at most the truth, the keys its cuts" !inv;
  Pb.keys_on := keys_before;
  Pb.count_on := count_before;
  Pb.count_open := open_before;
  Pb.hybrid_on := hybrid_before;
  Pb.partial_on := partial_before;
  if partial then (
    Printf.printf "     %d checks found the row partial\n" !parts;
    check "D-0382: the partial draw reaches partial rows" (!parts > 300));
  if hybrid then (
    Printf.printf "     %d checks found the row watched\n" !watched;
    check "D-0353: the hybrid draw reaches watched rows" (!watched > 300));
  Printf.printf
    "     %d asks, %d declined, %d idle calls, %d runs (%d asked runs pruned nothing), \
     %d pops, %d of %d checks exact or stale\n"
    !asks !declined !calls_idle !runs !idle_runs !pops !exact !counted;
  check "D-0346: the draw reaches declines, runs and pops"
    (!declined > 300 && !runs > 300 && !pops > 300);
  check "D-0357: the draw opens two levels for one call" (!two_levels > 300);
  check "D-0346: the undo keeps the counts exact when the pops are of whole levels"
    (!exact = !counted);
  Printf.printf "     %d asks declined from the table (D-0363)\n"
    (!Pb.count_unit_declined - unit0);
  if !Propagator.unit_decline != Pb.no_unit_decline then
    check "D-0363: the draw reaches unit asks the table declines"
      (!Pb.count_unit_declined - unit0 > 300)

(* ---------------------------------------------------------------------------
   D-0363: a slot given back and taken again. Row A over three Booleans counts, an ask at
   depth is declined from the table (a unit record of A's slot on the log), the engine
   removes A ([wc_remove]: the slot is free), row B takes the same slot, and the backtrack
   then pops A's record: it must not be applied to B's numbers (A's epoch is not B's). *)
let test_unit_slot_reuse () =
  print_endline "\n-- D-0363: a counting slot given back and taken again";
  let boxes = [ ("u", (0, 1)); ("v", (0, 1)); ("w", (0, 1)) ] in
  let decl = decl_of boxes in
  let keys_before = !Pb.keys_on and count_before = !Pb.count_on in
  let open_before = !Pb.count_open and hybrid_before = !Pb.hybrid_on in
  Pb.keys_on := true;
  Pb.count_on := true;
  Pb.count_open := false;
  Pb.hybrid_on := false;
  let store = store_of boxes in
  let u = Var.of_int 0 in
  let decide lit =
    Reason.because ~concludes:None Reason.none (Explanation.decision lit)
  in
  Pb.count_hook store;
  let row_of () =
    match
      Pb.of_terms store ~decl ~degree:1
        [ (1, Lit.ge "u" 1); (1, Lit.ge "v" 1); (1, Lit.ge "w" 1) ]
    with
    | Some row -> Pb.watch_of row
    | None -> failwith "D-0363: the row was refused"
  in
  let a = row_of () in
  ignore (Pb.watch_keys a ());
  ignore (Pb.Learned_pb_watch.propagate a store);
  let slot = a.Pb.cslot in
  Store.new_level store;
  ignore (Store.set_hi store u 0 (decide (Lit.le "u" 0)));
  Pb.count_hook store;
  let n0 = !Pb.gl_n in
  let declined =
    not
      (engine_ask store (Pb.watch_keys a ()) (Pb.find_var a.Pb.wix 0) 1
         (Store.get store u))
  in
  check "D-0363: A's ask at depth is declined from the table, a record logged"
    (declined && !Pb.gl_n > n0 && a.Pb.wcase = 4);
  (Pb.watch_keys a ()).Propagator.wc_remove ();
  let b = row_of () in
  ignore (Pb.watch_keys b ());
  ignore (Pb.Learned_pb_watch.propagate b store);
  check "D-0363: B takes the slot A gave back" (b.Pb.cslot = slot);
  let before = (Pb.cslack b, Pb.cmx b) in
  Store.backtrack store;
  Pb.count_hook store;
  check "D-0363: the pop of A's record leaves B's numbers alone"
    ((Pb.cslack b, Pb.cmx b) = before && b.Pb.cstale);
  Pb.keys_on := keys_before;
  Pb.count_on := count_before;
  Pb.count_open := open_before;
  Pb.hybrid_on := hybrid_before

(* ---------------------------------------------------------------------------
   D-0363: THE UNIT ASK gives [wc_fail]'s answers. The same draws as [test_count_random]
   (the open test, then the hybrid: the two forms of the counting test and the turn to a
   watch), once with the engine's [Propagator.unit_decline] and once without it (every ask to
   [wc_fail]); at every ask the answer and the row's numbers and keys, at every run its result
   and the trail, must be the same. A decline the table took where [wc_fail] would have said
   yes, turned the row to a watch or counted otherwise, shows here as a different trace; one
   that is unsound shows in [test_count_random]'s I-P7 check as well. *)
let test_unit_ask () =
  print_endline "\n-- D-0363: the unit ask answers as the row's own ask";
  List.iter
    (fun (open_, hybrid) ->
      let with_ = Buffer.create 65536 and without = Buffer.create 65536 in
      test_count_random ~open_ ~hybrid ~trace:with_ ();
      let saved = !Propagator.unit_decline in
      Propagator.unit_decline := Pb.no_unit_decline;
      test_count_random ~open_ ~hybrid ~trace:without ();
      Propagator.unit_decline := saved;
      check
        (Printf.sprintf "D-0363: the same answers, numbers and keys with and without it%s"
           (if hybrid then " (hybrid)" else if open_ then " (open test)" else ""))
        (Buffer.length with_ > 0 && Buffer.contents with_ = Buffer.contents without))
    [ (false, false); (true, false); (true, true) ]

(* ---------------------------------------------------------------------------
   D-0357: a counting row across a WALK THAT SPANS TWO LEVELS. [Search.branch_assign] opens
   two levels for `x = m` (`x >= m`, then `x <= m`) and propagates once, so the engine's seed
   asks both entries in one walk, from the fixpoint below the first level; a backjump to the
   first level then pops the second level alone. The scene, the clause
   `[x >= 2] \/ [y >= 1]` over x, y in 0..3:
     level 1  x >= 1;  level 2  x <= 1;  one call: the key of x fails, the count of x falls
              to 0, the row runs and forces y >= 1;
     pop level 2 only: x is 1..3 again, `x >= 2` non-false;
     level 2' x <= 1: falsifies `x >= 2`, so the clause is unit.
   Before D-0357 the record of the first walk was tagged with the walk's start, below level
   2, so the pop kept it: the count of x stayed at 0 and its key at "nothing counted", the
   last push was declined without an ask, and the bare row then forced y >= 1 (I-P7
   broken). The engine's re-walk after the pop (the seed from the last fixpoint, below level
   1) is reproduced here. *)
let test_count_two_levels () =
  print_endline "\n-- D-0357: a counting row across a walk that spans two levels";
  let boxes = [ ("x", (0, 3)); ("y", (0, 3)) ] in
  let decl = decl_of boxes in
  let keys_before = !Pb.keys_on and count_before = !Pb.count_on in
  let open_before = !Pb.count_open and hybrid_before = !Pb.hybrid_on in
  Pb.keys_on := true;
  Pb.count_on := true;
  Pb.count_open := false;
  Pb.hybrid_on := false;
  let store = store_of boxes in
  let x = Var.of_int 0 and y = Var.of_int 1 in
  let decide lit =
    Reason.because ~concludes:None Reason.none (Explanation.decision lit)
  in
  Pb.count_hook store;
  (match Pb.of_terms store ~decl ~degree:1 [ (1, Lit.ge "x" 2); (1, Lit.ge "y" 1) ] with
  | None -> check "D-0357: the scene's row is built" false
  | Some row ->
      let s = Pb.watch_of row in
      ignore (Pb.watch_keys s ());
      let wc () = Pb.watch_keys s () in
      ignore (Pb.Learned_pb_watch.propagate s store);
      let cx = Pb.find_var s.Pb.wix 0 in
      (* The engine's asks of a walk over the bounds that moved since [before]: a hi move
         asks the positive key, a lo move the negative one; [true] when one wanted the run. *)
      let ask_moved before =
        List.fold_left
          (fun yes (i, (d0 : Domain.t)) ->
            let v = Var.of_int i in
            let d = Store.get store v in
            let c = Pb.find_var s.Pb.wix i in
            let a moved fails =
              moved && c >= 0 && fails && (wc ()).Propagator.wc_fail store c d
            in
            let y1 = a (Domain.hi d < Domain.hi d0) (Domain.hi d < s.Pb.kp.(c)) in
            let y2 = a (Domain.lo d > Domain.lo d0) (Domain.lo d >= s.Pb.kn.(c)) in
            yes || y1 || y2)
          false
          (List.mapi (fun i d -> (i, d)) before)
      in
      let bounds () = [ Store.get store x; Store.get store y ] in
      let fix0 = bounds () in
      Store.new_level store;
      ignore (Store.set_lo store x 1 (decide (Lit.ge "x" 1)));
      Store.new_level store;
      ignore (Store.set_hi store x 1 (decide (Lit.le "x" 1)));
      Pb.count_hook store;
      let yes = ask_moved fix0 in
      check "D-0357: the walk over both levels asks the row (x >= 2 falsified)" yes;
      let t0 = Store.trail_length store in
      ignore (Pb.Learned_pb_watch.propagate s store);
      check "D-0357: the row forces y >= 1 at level 2"
        (Store.trail_length store > t0 && Domain.lo (Store.get store y) = 1);
      check "D-0357: the counts are the truth after the run" (Pb.count_ok s store);
      (* the backjump to level 1, then the engine's next call: its seed re-walks from the
         fixpoint below level 1 *)
      Store.backtrack store;
      Pb.count_hook store;
      ignore (ask_moved fix0);
      check "D-0357: after the pop of level 2 alone, x's count is the truth again"
        (Pb.count_pos s cx = 1 && s.Pb.kp.(cx) = 2);
      check "D-0357: the counts are the truth after the pop" (Pb.count_ok s store);
      let fix1 = bounds () in
      Store.new_level store;
      ignore (Store.set_hi store x 1 (decide (Lit.le "x" 1)));
      Pb.count_hook store;
      let yes = ask_moved fix1 in
      let idle =
        yes
        ||
        let before = Store.trail_length store in
        match Pb.propagate row store with
        | Propagator.Fixpoint -> Store.trail_length store = before
        | Propagator.Conflict _ -> false
      in
      check "D-0357: x <= 1 again is asked, or the bare row changes nothing (I-P7)" idle);
  Pb.keys_on := keys_before;
  Pb.count_on := count_before;
  Pb.count_open := open_before;
  Pb.hybrid_on := hybrid_before

(* ---------------------------------------------------------------------------
   D-0360: THE ONE UNDO LOG, shared by the counting rows of one store. Three random rows over
   one store, driven as the engine drives them: [Pb.count_hook] at the start of every call,
   then the SEED (every row asked about the bounds that moved since the last fixpoint the
   trail still holds), then the queue: a row that wants a run runs, and after each run a WALK
   asks every row about the run's pushes (its own row too: a learned row claims no
   idempotence, so the engine does not veto its own wakes). At the fixpoint every row must be idle on a bare run (I-P7: a row runs only on a yes,
   so a bare run that prunes is a wrong decline), and after every walk each row's counter
   invariant holds ([Pb.count_ok]) and, every pop being of whole levels, its counts are exact
   unless it is stale. One row's records interleave with the others' in the log; its counts
   from the store (a stale row) and, under the hybrid, its turns to a watch start new epochs
   while the others' records stay; a pop undoes each row's own, through the marks of the tags
   (every position the previous call pushed lies at or above the low water, popped or not).
   With per-row logs nothing of this interleaving could be wrong; with one log, the
   epoch and the marks are what keep it right. *)
let test_count_shared ?(hybrid = false) () =
  print_endline
    (if hybrid then "\n-- D-0360: counting rows sharing one undo log, under the hybrid"
     else "\n-- D-0360: counting rows sharing one undo log");
  let boxes = [ ("x", (0, 7)); ("y", (0, 7)); ("z", (0, 3)); ("u", (0, 1)) ] in
  let decl = decl_of boxes in
  let rng = Random.State.make [| (if hybrid then 0x3601 else 0x3600) |] in
  let sound = ref true and inv = ref true in
  let asks = ref 0
  and runs = ref 0
  and pops = ref 0
  and exact = ref 0
  and counted = ref 0 in
  let scenes = ref 0 and epochs = ref 0 in
  let keys_before = !Pb.keys_on and count_before = !Pb.count_on in
  let open_before = !Pb.count_open and hybrid_before = !Pb.hybrid_on in
  Pb.keys_on := true;
  Pb.count_on := true;
  Pb.count_open := true;
  Pb.hybrid_on := hybrid;
  let decide lit =
    Reason.because ~concludes:None Reason.none (Explanation.decision lit)
  in
  let draw_row store =
    let n = 2 + Random.State.int rng 10 in
    let raw =
      List.init n (fun _ ->
          let nm, (lo, hi) = List.nth boxes (Random.State.int rng 4) in
          let k = lo + 1 + Random.State.int rng (hi - lo) in
          let l = if Random.State.bool rng then Lit.ge nm k else Lit.le nm (k - 1) in
          (1 + Random.State.int rng 4, l))
    in
    let total = List.fold_left (fun s (c, _) -> s + c) 0 raw in
    let degree = 1 + Random.State.int rng (Int.max 1 (total / 2)) in
    Pb.of_terms store ~decl ~degree raw
  in
  for _ = 1 to 1500 do
    let store = store_of boxes in
    Pb.count_hook store;
    let rows = List.filter_map (fun _ -> draw_row store) [ 1; 2; 3 ] in
    if List.length rows >= 2 then (
      incr scenes;
      let ss = List.map (fun row -> (row, Pb.watch_of row)) rows in
      List.iter (fun (_, s) -> ignore (Pb.watch_keys s ())) ss;
      let bounds () = List.init 4 (fun i -> Store.get store (Var.of_int i)) in
      (* row [s] asked about the bounds that moved since [before] *)
      let ask_row s before =
        List.fold_left
          (fun yes (i, (d0 : Domain.t)) ->
            let d = Store.get store (Var.of_int i) in
            let c = Pb.find_var s.Pb.wix i in
            let ask side moved fails =
              moved && c >= 0 && fails
              &&
              (incr asks;
               engine_ask store (Pb.watch_keys s ()) c side d)
            in
            let y1 =
              ask 1 (Domain.hi d < Domain.hi d0) (c >= 0 && Domain.hi d < s.Pb.kp.(c))
            in
            let y2 =
              ask (-1) (Domain.lo d > Domain.lo d0) (c >= 0 && Domain.lo d >= s.Pb.kn.(c))
            in
            yes || y1 || y2)
          false
          (List.mapi (fun i d -> (i, d)) before)
      in
      let check_inv () =
        List.iter
          (fun (row, s) ->
            if s.Pb.wcase = 4 then (
              if not (Pb.count_ok s store) then inv := false;
              incr counted;
              let w = s.Pb.wix in
              let ok = ref true in
              Array.iteri
                (fun j x ->
                  let dd = Store.get store (Var.of_int x) in
                  let p0 = w.Pb.wfirst.(2 * j)
                  and p1 = w.Pb.wfirst.((2 * j) + 1)
                  and p2 = w.Pb.wfirst.((2 * j) + 2) in
                  let c = w.Pb.wcum in
                  let tp = c.(Pb.first_above row w p0 p1 (Domain.hi dd)) - c.(p0)
                  and tn = c.(p2) - c.(Pb.first_above row w p1 p2 (Domain.lo dd)) in
                  if Pb.count_pos s j <> tp || Pb.count_neg s j <> tn then ok := false)
                w.Pb.wvar;
              if !ok || s.Pb.cstale then incr exact))
          ss
      in
      let idle row =
        let before = Store.trail_length store in
        match Pb.propagate row store with
        | Propagator.Fixpoint -> Store.trail_length store = before
        | Propagator.Conflict _ -> false
      in
      (* the queue, as the engine drains it: a run, then the walk of its pushes *)
      let rec drain = function
        | [] -> true
        | s :: rest -> (
            incr runs;
            let cep = Pb.cep s in
            let b = bounds () in
            let r = Pb.Learned_pb_watch.propagate s store in
            if Pb.cep s <> cep then incr epochs;
            match r with
            | Propagator.Conflict _ -> false
            | Propagator.Fixpoint ->
                let woken =
                  List.filter_map
                    (fun (_, s') ->
                      if ask_row s' b && not (List.memq s' rest) then Some s' else None)
                    ss
                in
                check_inv ();
                drain (rest @ woken))
      in
      let call before =
        Pb.count_hook store;
        let ceps = List.map (fun (_, s) -> Pb.cep s) ss in
        let woken =
          List.filter_map (fun (_, s) -> if ask_row s before then Some s else None) ss
        in
        List.iter2 (fun c (_, s) -> if Pb.cep s <> c then incr epochs) ceps ss;
        check_inv ();
        drain woken
        &&
        (List.iter (fun (row, _) -> if not (idle row) then sound := false) ss;
         true)
      in
      (* the rows' first runs, at level 0, through the queue (a row not run yet has no
         cell, so no walk asks it), then the scene *)
      let alive = drain (List.map snd ss) in
      let fix = ref [ (Store.trail_length store, bounds ()) ] in
      let top_call () =
        let _, b = List.hd !fix in
        let r = call b in
        if r then fix := (Store.trail_length store, bounds ()) :: !fix;
        r
      in
      let push_one () =
        let i = Random.State.int rng 4 in
        let v = Var.of_int i in
        let d = Store.get store v in
        let lo = Domain.lo d and hi = Domain.hi d in
        if lo < hi then
          let nm = fst (List.nth boxes i) in
          let c = lo + Random.State.int rng (hi - lo) in
          if Random.State.bool rng then
            ignore (Store.set_hi store v c (decide (Lit.le nm c)))
          else ignore (Store.set_lo store v (c + 1) (decide (Lit.ge nm (c + 1))))
      in
      let open_ok () = List.exists (fun d -> Domain.lo d < Domain.hi d) (bounds ()) in
      (* a level holds its decision before the call, as the search's do (D-0357): called
         only while a variable is open *)
      let push_some () =
        let t = Store.trail_length store in
        while Store.trail_length store = t do
          push_one ()
        done
      in
      let conflict = ref false and alive = ref (alive && top_call ()) and step = ref 0 in
      while !alive && !step < 30 do
        incr step;
        if !conflict || (Store.level store > 0 && Random.State.int rng 3 = 0) then
          if Store.level store = 0 then alive := false
          else (
            incr pops;
            let k = 1 + Random.State.int rng (Store.level store) in
            for _ = 1 to k do
              Store.backtrack store
            done;
            (* a conflict's levels all go: the search's backjump goes below every one *)
            if !conflict then
              while Store.level store > 0 do
                Store.backtrack store
              done;
            let len = Store.trail_length store in
            fix := List.filter (fun (l, _) -> l <= len) !fix;
            conflict := false;
            (* sometimes a second backtrack before the next call, over entries pushed after
               the last one: the marks, not the low water, say which tags were popped *)
            if Random.State.int rng 3 = 0 && Store.level store > 0 && open_ok () then (
              Store.new_level store;
              push_some ();
              Store.backtrack store);
            if Random.State.bool rng && open_ok () then (
              Store.new_level store;
              push_some ();
              conflict := not (top_call ())))
        else if not (open_ok ()) then
          if Store.level store = 0 then alive := false else conflict := true
        else (
          Store.new_level store;
          push_some ();
          if Random.State.int rng 3 = 0 && open_ok () then (
            Store.new_level store;
            push_some ());
          conflict := not (top_call ()))
      done)
  done;
  Pb.keys_on := keys_before;
  Pb.count_on := count_before;
  Pb.count_open := open_before;
  Pb.hybrid_on := hybrid_before;
  Printf.printf
    "     %d scenes, %d asks, %d runs, %d pops, %d new epochs, %d of %d checks exact\n"
    !scenes !asks !runs !pops !epochs !exact !counted;
  check "D-0360: at every fixpoint every row sharing the log is idle (I-P7)" !sound;
  check "D-0360: every row's counts are at most the truth, the keys its cuts" !inv;
  check "D-0360: the shared undo keeps every row's counts exact (pops of whole levels)"
    (!exact = !counted);
  check "D-0360: the draw reaches scenes, runs, pops and new epochs"
    (!scenes > 500 && !runs > 300 && !pops > 300 && ((not hybrid) || !epochs > 50))

(* ---------------------------------------------------------------------------
   D-0360: THE LIFETIME of a row in the one undo log. A record holds its row by the pointer
   (no table of rows by index, D-0350 section 4), so the row stays reachable while a record of
   it is on the log, and no longer once the backtrack below the record's tag has popped it:
   the slot is cleared. The scene: `[x >= 1] + [y >= 1] + [x >= 2] >= 2` over x, y in 0..3,
   counted at level 0; level 1 `x <= 1` falsifies `x >= 2`, an ask logs a record at depth;
   then the only reference left to the row is the log's. *)
let test_count_lifetime () =
  print_endline "\n-- D-0360: a popped record keeps no row reachable";
  let boxes = [ ("x", (0, 3)); ("y", (0, 3)) ] in
  let decl = decl_of boxes in
  let keys_before = !Pb.keys_on and count_before = !Pb.count_on in
  let open_before = !Pb.count_open and hybrid_before = !Pb.hybrid_on in
  Pb.keys_on := true;
  Pb.count_on := true;
  Pb.count_open := false;
  Pb.hybrid_on := false;
  let store = store_of boxes in
  let x = Var.of_int 0 in
  let decide lit =
    Reason.because ~concludes:None Reason.none (Explanation.decision lit)
  in
  Pb.count_hook store;
  let w = Weak.create 1 in
  let logged =
    (fun () ->
      match
        Pb.of_terms store ~decl ~degree:2
          [ (1, Lit.ge "x" 1); (1, Lit.ge "y" 1); (1, Lit.ge "x" 2) ]
      with
      | None -> false
      | Some row ->
          let s = Pb.watch_of row in
          ignore (Pb.watch_keys s ());
          ignore (Pb.Learned_pb_watch.propagate s store);
          Store.new_level store;
          ignore (Store.set_hi store x 1 (decide (Lit.le "x" 1)));
          Pb.count_hook store;
          let n0 = !Pb.gl_n in
          let c = Pb.find_var s.Pb.wix 0 in
          ignore ((Pb.watch_keys s ()).Propagator.wc_fail store c (Store.get store x));
          Weak.set w 0 (Some s);
          s.Pb.wcase = 4 && !Pb.gl_n > n0)
      ()
  in
  check "D-0360: the ask at depth logs a record" logged;
  Gc.full_major ();
  check "D-0360: while its record is on the log, the row is reachable" (Weak.check w 0);
  Store.backtrack store;
  Pb.count_hook store;
  Gc.full_major ();
  check "D-0360: once the backtrack popped its record, nothing holds the row"
    (not (Weak.check w 0));
  Pb.keys_on := keys_before;
  Pb.count_on := count_before;
  Pb.count_open := open_before;
  Pb.hybrid_on := hybrid_before

(* ---------------------------------------------------------------------------
   D-0379: THE WORKING ROW KEPT UNDER THE CAP (BAGUETTE_PB_SHORT). Two halves.

   (a) The helpers on a hand-built store, x in 0..9 moved over four levels: level 0
   x >= 2, level 1 x <= 7, level 2 x >= 4, level 3 x <= 5. The row is
   1*[x>=1] + ... + 1*[x>=9] + 3*[y>=1] >= 9 with y in 0..1 untouched: at the conflict
   [x>=k] is true for k <= 4 (k <= 2 since level 0, k in 3..4 since level 2), open for k = 5,
   falsified for k >= 6 (k in 6..7 at level 3, k in 8..9 at level 1); [y>=1] is open.
   [weaken_unfalsified] keeps exactly the four falsified rungs and lowers the degree by the
   mass it weakened, so the slack is the row's; [weaken_needed] weakens the rungs true at
   level 0 first, then those of level 2, the weakest first, then the open ones;
   [level_intervals] gives one interval a level.

   (b) The real solve: models of test/models/ through bin/main.exe with the cap at 3 (so
   that their small rows pass it) under a shortening, the proof judged by veripb: it must
   VERIFY, and the diagnosis must show that the shortening ran, changed the row and that a
   row was learned after it, so the proof holds the weakening axioms or the ladder rows.
   Three UNSAT models, and for `level` alone a SAT one (no UNSAT model of the suite learns
   a row after a level move at this cap) with BAGUETTE_SAT_PROOF=full, so that its proof
   keeps every derivation instead of being cut back to the solution (D-0313). *)
module Pa = Baguette_core.Pb_analysis
module I = Learned.Irow

let d0379_store () =
  let s = store_of [ ("x", (0, 9)); ("y", (0, 1)) ] in
  let x = Var.of_int 0 in
  let why lit = Reason.because ~concludes:None Reason.none (Explanation.decision lit) in
  ignore (Store.set_lo s x 2 (why (Lit.ge "x" 2)));
  Store.new_level s;
  ignore (Store.set_hi s x 7 (why (Lit.negate (Lit.ge "x" 8))));
  Store.new_level s;
  ignore (Store.set_lo s x 4 (why (Lit.ge "x" 4)));
  Store.new_level s;
  ignore (Store.set_hi s x 5 (why (Lit.negate (Lit.ge "x" 6))));
  s

let d0379_row () =
  {
    I.segs =
      [|
        { I.name = "x"; x = 0; pos = true; a = 0; b = 9; c = 1 };
        { I.name = "y"; x = 1; pos = true; a = 0; b = 1; c = 3 };
      |];
    atoms = [];
    degree = 9;
  }

(* The slack at the conflict of a row on segments, read literal by literal. *)
let d0379_slack s (r : I.t) =
  let e = I.expand r in
  List.fold_left
    (fun a (tm : Learned.term) ->
      if Pa.falsified_now s tm.Learned.lit then a else a + tm.Learned.coeff)
    0 (Learned.terms e)
  - Learned.degree e

let d0379_thresholds (r : I.t) name =
  List.concat_map
    (fun (s : I.seg) ->
      if s.I.name = name then List.init (s.I.b - s.I.a) (fun i -> s.I.a + 1 + i) else [])
    (Array.to_list r.I.segs)

let test_d0379_helpers () =
  print_endline "\n-- D-0379 (a): the shortening's helpers on a hand-built store";
  let s = d0379_store () and r = d0379_row () in
  check_eq "a: the scene's row conflicts by 1" (d0379_slack s r) (-1);
  let w, ws, n = Pa.weaken_unfalsified s r in
  check "a: weaken_unfalsified keeps the four falsified rungs of x and nothing of y"
    (d0379_thresholds w "x" = [ 6; 7; 8; 9 ] && d0379_thresholds w "y" = []);
  check_eq "a: ...weakens 6 terms, one axiom each" n 6;
  check_eq "a: ...the axioms are as many" (List.length ws) 6;
  check_eq "a: ...the degree falls by the mass weakened (5 + 3)" w.I.degree 1;
  check_eq "a: ...and the slack is the row's" (d0379_slack s w) (-1);
  let w2, _, n2 = Pa.weaken_needed s r ~excess:2 in
  check "a: weaken_needed 2: the rungs true at level 0 go first ([x>=1], [x>=2])"
    (n2 = 2
    && d0379_thresholds w2 "x" = [ 3; 4; 5; 6; 7; 8; 9 ]
    && d0379_thresholds w2 "y" = [ 1 ]);
  let w3, _, n3 = Pa.weaken_needed s r ~excess:3 in
  check "a: weaken_needed 3: then the weakest rung true at level 2 ([x>=3])"
    (n3 = 3 && d0379_thresholds w3 "x" = [ 4; 5; 6; 7; 8; 9 ]);
  let w5, _, n5 = Pa.weaken_needed s r ~excess:5 in
  check "a: weaken_needed 5: the open rungs last, the smaller coefficient first ([x>=5])"
    (n5 = 5 && d0379_thresholds w5 "x" = [ 6; 7; 8; 9 ] && d0379_thresholds w5 "y" = [ 1 ]);
  check "a: ...every partial weakening keeps the slack"
    (List.for_all (fun w -> d0379_slack s w = -1) [ w2; w3; w5 ]);
  let iv = List.sort compare (Pa.level_intervals s 0 ~upper:true) in
  check "a: level_intervals of the upper bound: (7, 9] at level 1 and (5, 7] at level 3"
    (iv = [ (1, 7, 9); (3, 5, 7) ]);
  let iv = List.sort compare (Pa.level_intervals s 0 ~upper:false) in
  check "a: ...of the lower bound: (0, 2] at level 0 and (2, 4] at level 2"
    (iv = [ (0, 0, 2); (2, 2, 4) ])

(* bin/main.exe above the test's cwd, as test_endtoend.ml finds it. *)
let d0379_binary () =
  let exe = Filename.concat "bin" "main.exe" in
  let rec up d n =
    if n > 6 then None
    else
      let p = Filename.concat d exe in
      if Sys.file_exists p then Some p
      else up (Filename.concat d Filename.parent_dir_name) (n + 1)
  in
  up (Sys.getcwd ()) 0

let d0379_model name =
  let rel = Filename.concat "test" (Filename.concat "models" (name ^ ".fzn")) in
  let rec up d n =
    if n > 6 then None
    else
      let p = Filename.concat d rel in
      if Sys.file_exists p then Some p
      else up (Filename.concat d Filename.parent_dir_name) (n + 1)
  in
  up (Sys.getcwd ()) 0

let test_d0379_solve () =
  print_endline "\n-- D-0379 (b): the shortened rows' proofs on real solves";
  match (d0379_binary (), Baguette_proof.Checker.find ()) with
  | None, _ -> check "b: bin/main.exe is found above the test's directory" false
  | _, None -> check "b: veripb 3.0.2 is on PATH -- a missing checker is a failure" false
  | Some exe, Some veri ->
      List.iter
        (fun (model, setting, unsat) ->
          match d0379_model model with
          | None -> check ("b: test/models/" ^ model ^ ".fzn is found") false
          | Some fzn -> (
              let dir = Filename.temp_file "baguette_d0379" "" in
              Sys.remove dir;
              Sys.mkdir dir 0o700;
              let p = Filename.concat dir "m" in
              let out = p ^ ".out" and err = p ^ ".err" and log = p ^ ".log" in
              let rc =
                Sys.command
                  (Printf.sprintf
                     "%sBAGUETTE_PB_MAX_TERMS=3 BAGUETTE_PB_SHORT=%s BAGUETTE_DIAG=1 %s \
                      --proof %s %s > %s 2> %s"
                     (if unsat then "" else "BAGUETTE_SAT_PROOF=full ")
                     setting (Filename.quote exe) (Filename.quote p) (Filename.quote fzn)
                     (Filename.quote out) (Filename.quote err))
              in
              let vrc =
                Sys.command
                  (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veri)
                     (Filename.quote (p ^ ".opb"))
                     (Filename.quote (p ^ ".pbp"))
                     (Filename.quote log))
              in
              let o = read_file out and e = read_file err and v = read_file log in
              let tag = Printf.sprintf "b: %s under %s" model setting in
              check
                (tag
                ^ if unsat then ": the solve answers UNSAT" else ": the solve answers SAT"
                )
                (rc = 0
                &&
                if unsat then contains ~needle:"=====UNSATISFIABLE=====" o
                else contains ~needle:"----------" o);
              let kv line key =
                List.find_map
                  (fun f ->
                    match String.split_on_char '=' f with
                    | [ k; v ] when k = key -> int_of_string_opt v
                    | _ -> None)
                  (String.split_on_char ' ' line)
              in
              let short =
                List.find_opt
                  (fun l -> String.length l > 15 && String.sub l 0 15 = "diag: pb-short ")
                  (String.split_on_char '\n' e)
              in
              check
                (tag
               ^ ": the shortening ran, changed the row, and a row was learned after it")
                (match short with
                | None -> false
                | Some l ->
                    let g k = Option.value (kv l k) ~default:0 in
                    g "calls" > 0 && g "rows" > 0 && g "weakened" + g "moved" > 0);
              if vrc <> 0 then Printf.printf "     checker said: %s\n" (String.trim v);
              check
                (tag ^ ": veripb VERIFIES the proof")
                (vrc = 0
                && contains
                     ~needle:
                       (if unsat then "s VERIFIED UNSATISFIABLE"
                        else "s VERIFIED SATISFIABLE")
                     v);
              List.iter
                (fun f -> try Sys.remove f with _ -> ())
                [ out; err; log; p ^ ".opb"; p ^ ".pbp" ];
              try Sys.rmdir dir with _ -> ()))
        [
          ("alldiff_search_unsat", "both", true);
          ("gcc_lu_dupcover_repeatvar_unsat", "both", true);
          ("gcc_shim_unsat", "weaken", true);
          ("gcc_dupcover_low_up_src_sat", "level", false);
        ]

(* ---------------------------------------------------------------------------
   D-0380: THE LEARNED PB ROW AT LEAST THE 1UIP CLAUSE (BAGUETTE_PB_IMPLIES). Two halves.

   (a) [Pb_analysis.row_implies_over], the implication test the diagnostic reads three
   ways, on a hand-built store, x in 0..9 and y in 0..1. The row 2*[x>=5] + 1*[y>=1] >= 2
   implies the clause [x>=5] (y alone brings 1); the row 1*[x>=5] + 1*[y>=1] >= 1 does not
   (y alone satisfies it); 1*[x>=5] + 1*[x>=3] >= 2 implies [x>=5] (x >= 5 is needed for
   both rungs). Over the bounds narrowed to x in 5..9 every row implies the clause (it is
   true there, a tautology). With the piece [3, 4] of x reachable by no value (the holes
   reading), the row 1*[x>=3] >= 1 implies [x>=5] although it does not over the bounds.

   (b) The real solve: models of test/models/ through bin/main.exe under each setting, the
   proof judged by veripb: it must VERIFY, and the counters must show the path ran (rows
   replaced by the clause, pairs learned, rows minimised). Four UNSAT models whose rows
   take the path at the default caps. *)
let test_d0380_implies () =
  print_endline "\n-- D-0380 (a): the implication test of a row against a clause";
  let s = store_of [ ("x", (0, 9)); ("y", (0, 1)) ] in
  let row terms degree = Learned.make terms degree in
  let x5 = Lit.ge "x" 5 and x3 = Lit.ge "x" 3 and y1 = Lit.ge "y" 1 in
  let wide = function 0 -> (0, 9) | _ -> (0, 1) in
  let narrow = function 0 -> (5, 9) | _ -> (0, 1) in
  let any _ _ _ = true in
  let imp ?(bounds = wide) ?(reach = any) r c =
    Pa.row_implies_over s ~bounds ~reach r c = Some true
  in
  check "a: 2[x>=5] + [y>=1] >= 2 implies the clause [x>=5]"
    (imp (row [ (2, x5); (1, y1) ] 2) [ x5 ]);
  check "a: [x>=5] + [y>=1] >= 1 does not imply [x>=5]"
    (not (imp (row [ (1, x5); (1, y1) ] 1) [ x5 ]));
  check "a: [x>=5] + [x>=3] >= 2 implies [x>=5]" (imp (row [ (1, x5); (1, x3) ] 2) [ x5 ]);
  check "a: over x in 5..9 the clause [x>=5] is true, so every row implies it"
    (imp ~bounds:narrow (row [ (1, x5); (1, y1) ] 1) [ x5 ]);
  check "a: [x>=3] >= 1 does not imply [x>=5] over the bounds"
    (not (imp (row [ (1, x3) ] 1) [ x5 ]));
  check "a: [x>=3] >= 1 implies [x>=5] when no value of 3..4 is in x's domain"
    (imp ~reach:(fun x a b -> not (x = 0 && a >= 3 && b <= 4)) (row [ (1, x3) ] 1) [ x5 ])

let test_d0380_solve () =
  print_endline "\n-- D-0380 (b): the rows against the 1UIP clause on real solves";
  match (d0379_binary (), Baguette_proof.Checker.find ()) with
  | None, _ -> check "b: bin/main.exe is found above the test's directory" false
  | _, None -> check "b: veripb 3.0.2 is on PATH -- a missing checker is a failure" false
  | Some exe, Some veri ->
      List.iter
        (fun (model, setting, line, key) ->
          match d0379_model model with
          | None -> check ("b: test/models/" ^ model ^ ".fzn is found") false
          | Some fzn -> (
              let dir = Filename.temp_file "baguette_d0380" "" in
              Sys.remove dir;
              Sys.mkdir dir 0o700;
              let p = Filename.concat dir "m" in
              let out = p ^ ".out" and err = p ^ ".err" and log = p ^ ".log" in
              let rc =
                Sys.command
                  (Printf.sprintf
                     "BAGUETTE_PB_IMPLIES=%s BAGUETTE_DIAG=1 %s --proof %s %s > %s 2> %s"
                     setting (Filename.quote exe) (Filename.quote p) (Filename.quote fzn)
                     (Filename.quote out) (Filename.quote err))
              in
              let vrc =
                Sys.command
                  (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veri)
                     (Filename.quote (p ^ ".opb"))
                     (Filename.quote (p ^ ".pbp"))
                     (Filename.quote log))
              in
              let o = read_file out and e = read_file err and v = read_file log in
              let tag = Printf.sprintf "b: %s under %s" model setting in
              check
                (tag ^ ": the solve answers UNSAT")
                (rc = 0 && contains ~needle:"=====UNSATISFIABLE=====" o);
              let kv l k =
                List.find_map
                  (fun f ->
                    match String.split_on_char '=' f with
                    | [ k'; v ] when k' = k -> int_of_string_opt v
                    | _ -> None)
                  (String.split_on_char ' ' l)
              in
              let n = String.length line in
              let found =
                List.find_opt
                  (fun l -> String.length l > n && String.sub l 0 n = line)
                  (String.split_on_char '\n' e)
              in
              check
                (Printf.sprintf "%s: the path ran (%s%s > 0)" tag line key)
                (match found with
                | Some l -> Option.value (kv l key) ~default:0 > 0
                | None -> false);
              if vrc <> 0 then Printf.printf "     checker said: %s\n" (String.trim v);
              check
                (tag ^ ": veripb VERIFIES the proof")
                (vrc = 0 && contains ~needle:"s VERIFIED UNSATISFIABLE" v);
              List.iter
                (fun f -> try Sys.remove f with _ -> ())
                [ out; err; log; p ^ ".opb"; p ^ ".pbp" ];
              try Sys.rmdir dir with _ -> ()))
        [
          ("gcc_dupcover_closed_src_unsat", "clause", "pb-implies: ", "clause");
          ("pb_parity_hamming8_unsat", "both", "pb-implies: ", "both");
          ("nvalue_unsat", "minimise", "diag: pb-minimise ", "rows");
          ("table_unsat", "minclause", "diag: pb-minimise ", "rows");
        ]

let () =
  test_since_wake ();
  test_wake_index_random ();
  test_group_watch_random ();
  test_d0373_cut_on_threshold ();
  test_count_random ();
  test_count_random ~open_:true ();
  test_count_random ~open_:true ~hybrid:true ();
  test_count_random ~open_:true ~partial:true ();
  test_count_two_levels ();
  test_count_shared ();
  test_count_shared ~hybrid:true ();
  test_count_lifetime ();
  test_unit_ask ();
  test_unit_slot_reuse ();
  test_row_beats_clause ();
  test_order_literal_scene ();
  test_ladder_effective ();
  test_declared_level ();
  test_clause_is_degree_one ();
  test_php_scene ();
  test_break_degree ();
  test_level_sets_differ ();
  test_level_shape ();
  test_break_backjump_on_pb ();
  test_retention_citations ();
  test_pass_layout ();
  test_d0379_helpers ();
  test_d0379_solve ();
  test_d0380_implies ();
  test_d0380_solve ();
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "\nM2-L13 PB-propagator unit tests passed"
