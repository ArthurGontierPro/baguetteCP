(* Unit tests for lib/core/learn.ml and the search that uses it -- M2-L3: 1UIP clause
   learning over order literals, its semantic minimisation, its `rup` derivation and the
   backjump it licenses.

   The roadmap row names six tests and each is a section below. Two of them are BREAKS,
   and a break that reddens nothing is worth more to know about than a green run, so each
   break here is performed through a knob the solver exports ([Search.config]) rather than
   by editing the emitted text: a break lane that mutates bytes proves the checker reads
   bytes, not that the solver's ordering is load-bearing.

   Every scene is driven through the real front end ([Builder] -> [Compile] -> [Search]),
   so nothing here builds a store, an encoding or a [Reason.justified] by hand -- the
   objects under test are the ones the CLI produces.

   Domains are 0..1 and 0..3 throughout (D-0028: the order encoding is width-proportional
   and a wide domain is a proof that dwarfs the suite). *)

module F = Baguette_flatzinc
module M = F.Model
module Compile = F.Compile
module Store = Baguette_core.Store
module Search = Baguette_core.Search
module Justify = Baguette_core.Justify
module Learn = Baguette_core.Learn
module Encoding = Baguette_proof.Encoding
module Writer = Baguette_proof.Writer
module Lit = Baguette_proof.Lit
module Learned = Baguette_core.Learned
module Linear = Baguette_core.Linear
module Reduce = Baguette_core.Reduce
module Pb = Baguette_core.Pb_analysis
module Checked = Baguette_core.Checked
module Propagator = Baguette_core.Propagator
module Engine = Baguette_core.Engine
module Reason = Baguette_core.Reason
module Explanation = Baguette_core.Explanation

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

let check_eq name got want =
  if got = want then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s: got %d, want %d\n" name got want)

let contains ~needle haystack =
  let n = String.length needle and h = String.length haystack in
  if n = 0 then true
  else
    let found = ref false in
    for i = 0 to h - n do
      if (not !found) && String.equal (String.sub haystack i n) needle then found := true
    done;
    !found

let read_file path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

(* ------------------------------------------------------------------ the scenes *)

(* THE DESIGNATED BACKJUMP SCENE, and it is also test/models/backjump_unsat.fzn.

   p and q are unconstrained and have the smallest domains, so first-fail branches on
   them first and the refutation of x <> y /\ x = y happens two levels below decisions it
   does not depend on. That is the whole scene: the decision closure of every conflict
   names x's level alone, so the frames owning p's and q's levels find a nogood that does
   not mention them and skip their siblings. It is the smallest shape in which a backjump
   is observable at all, and without the two spectators it is [ne_eq_unsat] and skips
   nothing. *)
let backjump_src =
  "var 0..1: p;\n\
   var 0..1: q;\n\
   var 0..3: x;\n\
   var 0..3: y;\n\
   constraint int_ne(x, y);\n\
   constraint int_eq(x, y);\n\
   solve satisfy;\n"

(* test/models/trace_settle_sat.fzn, verbatim. Two things make it the scene for I-S4:
   its conflict's cut resolves entries whose trace lines are filed at the conflict's own
   level, so a `w` retiring that level really does take away what the learned clause's
   [rup] rests on; and its decision settles past a hole, so the derivation crosses a level
   (`i_s4_crossings`) as well. *)
let settle_src =
  "var 2..3: y;\n\
   var 0..4: x;\n\
   var 0..4: w;\n\
   var 0..1: z;\n\
   constraint int_ne(x, y);\n\
   constraint int_lin_le([-1,-1],[x,w],-4);\n\
   constraint int_lin_le([1,-1],[w,y],0);\n\
   constraint int_lin_le([1,-1],[x,z],2);\n\
   constraint int_lin_le([1,-1],[z,y],-2);\n\
   solve satisfy;\n"

(* test/models/trace_settle_holes_sat.fzn, verbatim: the same shape with two holes, so the
   cut folds one and the hole line I-S4 is literally about is among the supports. *)
let holes_src =
  "var 2..4: y;\n\
   var 0..5: x;\n\
   var 0..4: w;\n\
   var 0..2: z;\n\
   var 3..3: p;\n\
   constraint int_ne(x, y);\n\
   constraint int_ne(x, p);\n\
   constraint int_lin_le([-1,-1],[x,w],-4);\n\
   constraint int_lin_le([1,-1],[w,y],0);\n\
   constraint int_lin_le([1,-1],[x,z],2);\n\
   constraint int_lin_le([1,-1],[z,y],-2);\n\
   solve satisfy;\n"

(* M2-L10: three new instances, added because a single skipping instance
   (backjump_src / backjump_unsat.fzn, 2 skips) is not something M2-L4/L6/L8 can
   measure against. Each is verbatim its test/models/*.fzn twin, and each is picked to
   take a DIFFERENT path through the skip machinery -- see the .fzn header of each for
   the full argument and the measured node/decision/skip counts. *)

(* test/models/backjump_deep_unsat.fzn, verbatim: backjump_src with a THIRD spectator
   (r), so one refutation skips three siblings rather than two -- "the backjump crosses
   more than one level". Non-convertible, same as backjump_src: the learned clauses sit
   on a threshold strictly inside x's/y's ladder. *)
let deep_src =
  "var 0..1: p;\n\
   var 0..1: q;\n\
   var 0..1: r;\n\
   var 0..3: x;\n\
   var 0..3: y;\n\
   constraint int_ne(x, y);\n\
   constraint int_eq(x, y);\n\
   solve satisfy;\n"

(* test/models/backjump_bool_unsat.fzn, verbatim: bool_reif_unsat's Boolean refutation
   (array_bool_or/array_bool_and/bool_eq/bool_clause, D-0030) with two spectators in
   front of it. Every learned clause here is over Boolean order literals, D-0007's
   single-rung ladder, so [Learned.to_linear_row] accepts all of them -- the CONVERTIBLE
   path, which backjump_src and deep_src do not exercise. *)
let bool_src =
  "var 0..1: p;\n\
   var 0..1: q;\n\
   var bool: a;\n\
   var bool: b;\n\
   var bool: c;\n\
   var bool: d;\n\
   constraint array_bool_or([a, b], c);\n\
   constraint array_bool_and([a, b], d);\n\
   constraint bool_eq(c, d);\n\
   constraint bool_clause([a, b], []);\n\
   constraint bool_clause([], [a, b]);\n\
   solve satisfy;\n"

(* test/models/backjump_lineq_unsat.fzn, verbatim: near_limit_unsat's int_lin_eq
   refutation under checked arithmetic (coefficients near Checked.limit) with two
   spectators in front of it. A third, non-Boolean, non-int_ne shape: linear-equality
   reasoning rather than value-consistency disequality. Non-convertible, like deep_src:
   its learned clauses also sit on thresholds strictly inside an integer ladder. *)
let lineq_src =
  "var 0..1: p;\n\
   var 0..1: q;\n\
   array [1..3] of int: c = [18014398509481984, 18014398509481984, 18014398509481984];\n\
   var 0..3: x1;\n\
   var 0..3: x2;\n\
   var 0..3: x3;\n\
   constraint int_lin_eq(c, [x1, x2, x3], 45035996273704960);\n\
   solve satisfy;\n"

type run = {
  r_outcome : Search.outcome;
  r_stats : Search.stats;
  r_proof : string;
  r_entry_level : int;
  r_exit_level : int;
  r_audit_error : string option;
  r_compile : Compile.t;
      (* M2-L6: the store and the encoding, kept so that a test can build the RUNTIME
         instance of a learned row and actually run it. Test (a)'s claim is that the PB
         row propagates where the clause does not, and "propagates" is a statement about
         a propagator, not about a conversion function returning [Some]. *)
}

(* Solve one model into a scratch directory and hand back everything the sections below
   ask about. The audit is ON: I-X2's live set must be empty at [conclusion], and a
   learned clause is the first object in this solver whose lifetime is not a level's, so
   it is exactly the thing that leaks if [Search.solve] forgets to retire it. A raised
   [Writer.Audit_failed] is captured rather than allowed to abort the binary, so that the
   failure is reported as one check rather than as a crash. *)
(* [~annotated:true] (M7-T25) searches in the model's own [int_search] order, as the CLI
   does, when no [order] is given; the default keeps every older scene's order. *)
let run ?(config = Search.default_config) ?(annotated = false) ?order src =
  let m = F.Builder.of_string ~file:"test" src in
  let c = Compile.compile m in
  let order = match order with None when annotated -> c.Compile.order | o -> o in
  let dir = Filename.temp_file "baguette_learn" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "m.opb" and pbp = Filename.concat dir "m.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "M2-L3" ] c.Compile.encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof c.Compile.encoding writer;
  let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
  let stats = Search.stats_create () in
  let entry_level = Store.level c.Compile.store in
  let audit_error = ref None in
  let outcome =
    try
      Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
        ~check:(fun _ -> true)
        ~stats ~config ?order ()
    with Writer.Audit_failed r ->
      audit_error := Some r;
      Search.Unsat
  in
  let exit_level = Store.level c.Compile.store in
  close_out oc;
  let r =
    {
      r_outcome = outcome;
      r_stats = stats;
      r_proof = read_file pbp;
      r_entry_level = entry_level;
      r_exit_level = exit_level;
      r_audit_error = !audit_error;
      r_compile = c;
    }
  in
  (r, dir, opb, pbp)

let cleanup dir files =
  List.iter (fun f -> try Sys.remove f with _ -> ()) files;
  try Sys.rmdir dir with _ -> ()

(* Which checker to run: lib/proof/checker.ml, shared with scripts/checker.sh. [None] is
   a FAILURE at every call site below, never a skip. *)
let veripb_path () = Baguette_proof.Checker.find ()

(* Run the checker and hand back (accepted?, what it said). *)
let veripb ~dir ~opb ~pbp =
  match veripb_path () with
  | None -> None
  | Some exe ->
      let log = Filename.concat dir "log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote exe) (Filename.quote opb)
             (Filename.quote pbp) (Filename.quote log))
      in
      let out = read_file log in
      (try Sys.remove log with _ -> ());
      Some (rc = 0, out)

(* Both breaks in this file surface the same way -- a `rup` the checker cannot re-derive
   -- and the wording below was MEASURED on 2026-09-18 by running each break lane, not
   guessed:

     "The constraint is not implied by reverse unit propagation (RUP) from core and
      derived database."

   It is matched at FULL strength rather than on its "reverse unit propagation" fragment.
   The fragment is the least specific thing the checker says about this class, so a
   different RUP failure elsewhere in the proof would match it and the lane would report
   the wrong break. Asserting the wording at all is what separates "the checker said no"
   from "the checker judged this step": a file that failed to parse says neither. *)
(* M7-T5 raised this from "is not implied by reverse unit propagation" to the whole
   sentence: the comment above already said FULL strength, and the constant did not
   match the comment. Re-measured against both break lanes on 2026-09-23. *)
let rejection_wordings =
  [
    "The constraint is not implied by reverse unit propagation (RUP) from core and \
     derived database";
  ]

let rejection_recognised out =
  List.exists (fun w -> contains ~needle:w out) rejection_wordings

(* Assert that a run's proof is REJECTED, and that the rejection is one this project
   recognises, in the checker's own words. *)
let expect_rejected ~title ~dir ~opb ~pbp =
  match veripb ~dir ~opb ~pbp with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- the break was NOT checked. Do not treat this as a \
         pass.\n"
        title
  | Some (true, _) ->
      incr failures;
      Printf.printf
        "FAIL %s: the break was performed and veripb ACCEPTED the proof anyway. The \
         ordering this test exists to protect is not load-bearing; say so rather than \
         deleting the test.\n"
        title
  | Some (false, out) ->
      check (Printf.sprintf "%s: veripb rejects the proof" title) true;
      if rejection_recognised out then
        check
          (Printf.sprintf "%s: the rejection is one of the two known wordings" title)
          true
      else (
        incr failures;
        Printf.printf
          "FAIL %s: veripb rejected, but with a wording neither checker's known \
           rejection matches. It said:\n\
           %s\n"
          title out)

let expect_accepted ~title ~dir ~opb ~pbp =
  match veripb ~dir ~opb ~pbp with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- I-X1 was NOT checked. Do not treat this as a pass.\n"
        title
  | Some (true, _) ->
      check (Printf.sprintf "%s: veripb accepts the proof (I-X1)" title) true
  | Some (false, out) ->
      incr failures;
      Printf.printf "FAIL %s: veripb rejected the proof. It said:\n%s\n" title out

(* ================================================================ (a2) minimisation *)

(* A clause, evaluated. An order literal [x >= v] is a question about an integer, so a
   clause over order literals has a truth value at every point of the box -- which is what
   makes "the reduction preserves meaning" a decidable question over these widths rather
   than an argument. *)
let lit_holds assign (l : Lit.t) =
  let v = List.assoc (Lit.owner l.Lit.v) assign in
  let raw =
    match l.Lit.v with
    | Lit.Ge (_, k) -> v >= k
    | Lit.Eq (_, k) -> v = k
    | Lit.Bit (_, i) -> (v lsr i) land 1 = 1 (* unreached: no bits variable here *)
  in
  if l.Lit.positive then raw else not raw

let clause_holds assign lits = List.exists (lit_holds assign) lits

(* Do two clauses over one variable agree at every point of [lo..hi]? *)
let agree_on ~name ~lo ~hi a b =
  let ok = ref true in
  for v = lo to hi do
    if clause_holds [ (name, v) ] a <> clause_holds [ (name, v) ] b then ok := false
  done;
  !ok

let nx k = Lit.negate (Lit.ge "x" k) (* ~[x >= k], i.e. x <= k-1 *)
let px k = Lit.ge "x" k (* [x >= k] *)

let test_minimise_pure () =
  (* The two directions of the ladder, each stated as the header states it. *)
  check "a2: among negative literals the LARGEST threshold survives"
    (Learn.minimise [ nx 1; nx 3 ] = [ nx 3 ]);
  check "a2: among positive literals the SMALLEST threshold survives"
    (Learn.minimise [ px 3; px 1 ] = [ px 1 ]);
  check "a2: the two directions do not merge with each other"
    (List.length (Learn.minimise [ nx 3; px 1 ]) = 2);
  check "a2: literals about different variables do not merge"
    (List.length (Learn.minimise [ nx 3; Lit.negate (Lit.ge "y" 3) ]) = 2);
  check "a2: a direct-encoding literal is never merged, even with another on its variable"
    (List.length (Learn.minimise [ Lit.eq "x" 1; Lit.eq "x" 2 ]) = 2);
  (* Idempotence, on every input the sections below can produce. *)
  let inputs =
    [
      [ nx 1; nx 2; nx 3 ];
      [ px 1; px 2; px 3 ];
      [ nx 3; px 1; nx 1; px 3 ];
      [ nx 2 ];
      [];
      [ px 2; nx 2 ];
    ]
  in
  check "a2: minimisation is idempotent"
    (List.for_all (fun l -> Learn.minimise (Learn.minimise l) = Learn.minimise l) inputs);
  (* IT NEVER DROPS A LITERAL THE CUT NEEDS. Dropping one that is not implied by a
     survivor would change the clause's meaning, and over a ladder that is decidable: the
     reduced clause must hold at exactly the points the original holds at. Checked over a
     box one wider than the declared one at each end, so a threshold at the boundary is
     not accidentally agreed on. *)
  check "a2: the reduction preserves the clause's meaning at every point of the ladder"
    (List.for_all
       (fun l ->
         (* width-ok: no store, no encoding and no ladder is allocated here -- this is the
            range a clause is EVALUATED over by [agree_on], seven integers in a for-loop,
            and it is deliberately one wider than the thresholds at each end so that a
            boundary is not agreed on by accident. *)
         agree_on ~name:"x" ~lo:(-1) ~hi:5 l (Learn.minimise l)
         (* width-ok: see above *))
       inputs);
  (* The break, as a pure function first: keeping the WEAKEST threshold does not preserve
     meaning, and the point at which it stops is exhibited rather than asserted in the
     abstract. [~[x>=1]] holds only at x <= 0; [~[x>=1] \/ ~[x>=3]] holds at x <= 2. *)
  let weakest = Learn.minimise ~policy:Learn.Weakest [ nx 1; nx 3 ] in
  check "a2 BREAK: keeping the weakest threshold keeps the OTHER literal"
    (weakest = [ nx 1 ]);
  check "a2 BREAK: and it does NOT preserve the clause's meaning"
    (not (agree_on ~name:"x" ~lo:(-1) ~hi:5 [ nx 1; nx 3 ] weakest));
  check
    "a2 BREAK: the point it goes wrong at is x = 2 -- the original holds there, the \
     weakest-reduced clause does not"
    (clause_holds [ ("x", 2) ] [ nx 1; nx 3 ] && not (clause_holds [ ("x", 2) ] weakest))

(* M11-complexity-T4 (D-0144): [minimise_with] became one cell per slot behind a table;
   [minimise_with_reference] is the quadratic fold it replaced. The two must agree element
   for element, payloads included, under both policies -- on lists that repeat a slot many
   times, interleave slots, mix both directions of one variable and carry [Eq] literals,
   which are never merged. A fixed seed, so the inputs are the same on every run. *)
let test_minimise_matches_reference () =
  let rng = Random.State.make [| 20261118 |] in
  let lit () =
    let x = [| "x"; "y"; "z" |].(Random.State.int rng 3) in
    let k = Random.State.int rng 6 in
    match Random.State.int rng 5 with
    | 0 -> Lit.eq x k
    | 1 | 2 -> Lit.ge x k
    | _ -> Lit.negate (Lit.ge x k)
  in
  let bad = ref 0 in
  for _ = 1 to 2000 do
    let n = Random.State.int rng 12 in
    let xs = List.init n (fun i -> (lit (), i)) in
    List.iter
      (fun policy ->
        if Learn.minimise_with policy xs <> Learn.minimise_with_reference policy xs then
          incr bad)
      [ Learn.Strongest; Learn.Weakest ]
  done;
  check_eq "S5: minimise_with agrees with the reference fold on 2000 random clauses" !bad
    0;
  check "S5: an empty clause and a singleton are returned as they are"
    (Learn.minimise_with Learn.Strongest [] = []
    && Learn.minimise_with Learn.Strongest [ (nx 2, 7) ] = [ (nx 2, 7) ])

(* M11-complexity-T4 (D-0144): [Pb_analysis.asserting_level] became one pass over the
   terms with suffix sums; [asserting_level_reference] is the scan per level it replaced.
   They must agree on the level and, when a sum overflows, raise the same [Overflow] with
   the same message, because that message reaches [Fallback (Overflow m)]. Random rows,
   levels that include 0, negatives and levels at or past the conflict level, degrees of
   both signs, and now and then coefficients near 2^61 so that the overflow arm is hit. *)
let test_asserting_level_matches_reference () =
  let rng = Random.State.make [| 144 |] in
  let names = [| "a"; "b"; "c"; "d" |] in
  let bad = ref 0 and overflows = ref 0 and cases = ref 0 in
  for _ = 1 to 3000 do
    let big = Random.State.int rng 10 = 0 in
    let n = Random.State.int rng 7 in
    let raw =
      List.init n (fun _ ->
          let c =
            if big then (1 lsl 61) + Random.State.int rng 1000
            else 1 + Random.State.int rng 9
          in
          let l = Lit.ge names.(Random.State.int rng 4) (Random.State.int rng 4) in
          (c, if Random.State.bool rng then l else Lit.negate l))
    in
    let degree = Random.State.int rng 30 - 5 in
    match Learned.make raw degree with
    | exception Checked.Overflow _ -> ()
    | row
      when List.exists
             (fun (tm : Learned.term) -> tm.Learned.coeff < 1)
             (Learned.terms row) ->
        (* [make] sums a repeated literal unchecked, and two 2^61 wrap: not a row the
           analysis can hold (its coefficients are >= 1), so not a case. *)
        ()
    | row ->
        let cl = Random.State.int rng 6 in
        let levels = Hashtbl.create 8 in
        let level_of (l : Lit.t) =
          match Hashtbl.find_opt levels l with
          | Some x -> x
          | None ->
              let x = Random.State.int rng (cl + 3) - 1 in
              Hashtbl.add levels l x;
              x
        in
        List.iter
          (fun (tm : Learned.term) -> ignore (level_of tm.Learned.lit))
          (Learned.terms row);
        let v =
          { Pb.c_row = row; c_conflict_level = cl; c_steps = 1; c_level_of = level_of }
        in
        let run f = try Ok (f v) with Checked.Overflow m -> Error m in
        let a = run Pb.asserting_level and b = run Pb.asserting_level_reference in
        incr cases;
        (match b with Error _ -> incr overflows | Ok _ -> ());
        if a <> b then incr bad
  done;
  check_eq "P2: asserting_level agrees with the per-level scan, overflow included" !bad 0;
  check "P2: the random rows reach the overflow arm and the ordinary one"
    (!overflows > 0 && !overflows < !cases)

(* And the same break where it matters: through the solver, with the real checker over
   the proof. A break that only reddens a unit test of a pure function has not shown that
   the reduction is load-bearing in the PROOF.

   The branching order is [random_order] at a pinned seed, and that is a finding rather
   than a convenience. Under the normative order ([spec_order], first-fail /
   indomain_min) the reduction NEVER FIRES on any of the 34 shipped models -- measured,
   `stats.n_min_dropped` is 0 on every one of them -- because the decision closure has
   already reduced the nogood to one level per variable per direction before minimisation
   sees it, which is [Analysis.add_node]'s strongest-per-slot merge doing this row's work
   one layer up. Under other orders it does fire, and this is one of them: seed 75 on the
   holes scene drops a literal, the proof still verifies, and keeping the weakest
   threshold instead makes the checker reject it.

   Re-pinned by M18-coverage-ne (D-0238). Until then the scene was the settle scene at seed
   12. Once int_ne's conflicts carry their facts, the settle scene's int_ne conflicts
   learn, the search takes another path, and on NO seed of 0..300 does the reduction fire
   there any more (measured; before, 19 of those seeds fired, each with the break
   rejected). On the holes scene 6 seeds of 0..300 fire (75, 80, 144, 154, 204, 290) and
   every one of them has its weakest-threshold break rejected. The break and what it
   protects are unchanged; only the scene that reaches it moved.

   A fresh [Random.State] per decision, so the order is a deterministic function of the
   seed and of nothing else -- a break lane pinned to a seed has to be reproducible from
   the seed alone. *)
let seeded_order seed store cands =
  Search.random_order (Random.State.make [| seed |]) store cands

let test_minimise_break_in_a_proof () =
  let order = seeded_order 75 in
  let r, dir, opb, pbp = run ~order holes_src in
  check "a2: the scene the break needs really does minimise something"
    (r.r_stats.Search.n_min_dropped > 0);
  expect_accepted ~title:"a2: the minimised proof" ~dir ~opb ~pbp;
  cleanup dir [ opb; pbp ];
  let _, dir2, opb2, pbp2 =
    run ~order
      ~config:{ Search.default_config with Search.policy = Learn.Weakest }
      holes_src
  in
  expect_rejected ~title:"a2 BREAK: weakest-threshold minimisation" ~dir:dir2 ~opb:opb2
    ~pbp:pbp2;
  cleanup dir2 [ opb2; pbp2 ];
  (* And the finding itself, asserted so that it cannot rot quietly: under the NORMATIVE
     order the reduction is idle on this scene. If that ever stops being true, this check
     reddens and the sentence above has to be rewritten rather than believed. *)
  let n, dn, on_, pn = run settle_src in
  check
    "a2: under the normative order the reduction fires on NOTHING here -- the decision \
     closure got there first (measured, not argued)"
    (n.r_stats.Search.n_min_dropped = 0);
  cleanup dn [ on_; pn ]

(* ================================================ M19-config-T6: shorter clauses *)

(* D-0241. [Analysis.minimise_cut]'s two rules, each on the smallest shipped model where it
   fires, and the break that shows the learned line rests on what they keep.

   test/models/ne_conflict_sat.fzn, verbatim: x >= 2 is posted, so at the root
   int_lin_eq gives y <= 2 as well, and both facts sit in the conflict's cut. The ROOT rule
   drops both: the learned clause is `x_ge_3` alone where it was three literals.

   backjump_src (test/models/backjump_unsat.fzn): the cut carries a y fact that int_eq
   derived from an x fact the same cut holds, at a level below the conflict. The ROOT rule
   has nothing to drop and the RECURSIVE rule drops it. *)
let ne_conflict_src =
  "var 1..3: x;\n\
   var 1..3: y;\n\
   constraint int_lin_eq([1,1],[x,y],4);\n\
   constraint int_le(2, x);\n\
   constraint int_ne(x, y);\n\
   solve satisfy;\n"

(* Total learned literals, from the width histogram (its last bucket is ">=", far above
   anything these scenes learn). *)
let learned_lits (r : run) =
  List.fold_left (fun a (w, n) -> a + (w * n)) 0 (Search.stats_width r.r_stats)

let with_minimisation m f =
  let saved = !Learn.minimisation in
  Learn.minimisation := m;
  Fun.protect ~finally:(fun () -> Learn.minimisation := saved) f

let run_min m src = with_minimisation m (fun () -> run src)

let test_minimisation_rules () =
  let scene name src ~root_shrinks ~rec_shrinks =
    let off, d0, o0, p0 = run_min Learn.Min_off src in
    let root, d1, o1, p1 = run_min Learn.Min_root src in
    let rc, d2, o2, p2 = run_min Learn.Min_rec src in
    let lc, d3, o3, p3 = run_min Learn.Min_local src in
    let w0 = learned_lits off and w1 = learned_lits root and w2 = learned_lits rc in
    let w3 = learned_lits lc in
    check
      (Printf.sprintf "T6 %s: local sits between root and rec (%d <= %d <= %d)" name w2 w3
         w1)
      (w2 <= w3 && w3 <= w1);
    check (Printf.sprintf "T6 %s: the scene learns (off: %d literals)" name w0) (w0 > 0);
    check
      (Printf.sprintf "T6 %s: root %s the learned literals (%d -> %d)" name
         (if root_shrinks then "shrinks" else "leaves")
         w0 w1)
      (if root_shrinks then w1 < w0 else w1 = w0);
    check
      (Printf.sprintf "T6 %s: rec %s them beyond root (%d -> %d)" name
         (if rec_shrinks then "shrinks" else "leaves")
         w1 w2)
      (if rec_shrinks then w2 < w1 else w2 = w1);
    check
      (Printf.sprintf "T6 %s: the four settings give the same answer" name)
      (off.r_outcome = root.r_outcome
      && root.r_outcome = rc.r_outcome && rc.r_outcome = lc.r_outcome);
    List.iter
      (fun (tag, (r : run), dir, opb, pbp) ->
        check
          (Printf.sprintf "T6 %s %s: the writer's audit is clean" name tag)
          (r.r_audit_error = None);
        expect_accepted ~title:(Printf.sprintf "T6 %s %s" name tag) ~dir ~opb ~pbp;
        cleanup dir [ opb; pbp ])
      [
        ("off", off, d0, o0, p0);
        ("root", root, d1, o1, p1);
        ("rec", rc, d2, o2, p2);
        ("local", lc, d3, o3, p3);
      ]
  in
  scene "ne_conflict_sat" ne_conflict_src ~root_shrinks:true ~rec_shrinks:false;
  scene "backjump_unsat" backjump_src ~root_shrinks:false ~rec_shrinks:true

(* D-0354: which literals a learned clause credits to the activity heuristic. The
   ne_conflict_sat scene driven by hand: x >= 2 and y <= 2 hold at the root, x = 2 is
   decided at level 1, and int_ne fails. The ROOT rule drops the two root facts, so the
   clause as learned names x alone. Under BAGUETTE_BUMP=learned [Learn.bump_lits] is that
   clause; under [cut] it is the clause BAGUETTE_MINIMISE=off learns from the same conflict,
   y's literal included, while the clause itself does not change. *)
let test_d0354_bump_set () =
  let c = Compile.compile (F.Builder.of_string ~file:"test" ne_conflict_src) in
  let store = c.Compile.store and engine = c.Compile.engine in
  let path = Filename.temp_file "baguette_d0354" ".pbp" in
  let oc = open_out path in
  Encoding.start_proof c.Compile.encoding (Writer.create oc);
  check "D-0354: the root is a fixpoint" (Engine.propagate engine store = Engine.Fixpoint);
  let x = Option.get (Store.var_named store "x") in
  Store.new_level store;
  ignore
    (Store.set_hi store x 2
       (Reason.because ~concludes:None Reason.none
          (Explanation.decision (Lit.negate (Lit.ge "x" 3))))
      : Store.outcome);
  (match Engine.propagate engine store with
  | Engine.Fixpoint -> check "D-0354: deciding x = 2 reaches a conflict" false
  | Engine.Conflict cf ->
      let learn m b =
        let saved = !Learn.bump_set in
        Learn.bump_set := b;
        Fun.protect
          ~finally:(fun () -> Learn.bump_set := saved)
          (fun () ->
            Option.get
              (Learn.at_conflict ~minimisation:m store cf ~scope_of:(Engine.scope engine)
                 ~decl:(Learned.decl_of_encoding c.Compile.encoding)))
      in
      let off = learn Learn.Min_off Learn.Bump_learned in
      let lrn = learn Learn.Min_root Learn.Bump_learned in
      let cut = learn Learn.Min_root Learn.Bump_cut in
      check "D-0354: the root rule shortens this clause"
        (List.length (Learn.lits lrn) < List.length (Learn.lits off));
      check "D-0354: under learned, the bump is the clause as learned"
        (Learn.bump_lits lrn = Learn.lits lrn);
      check "D-0354: under cut, the clause learned does not change"
        (Learn.lits cut = Learn.lits lrn);
      check "D-0354: under cut, the bump is off's clause from the same conflict"
        (Learn.bump_lits cut = Learn.lits off);
      check "D-0354: and it credits y, which the root rule dropped"
        (List.exists
           (fun (l : Lit.t) -> match l.Lit.v with Lit.Ge (n, _) -> n = "y" | _ -> false)
           (Learn.bump_lits cut)
        && not
             (List.exists
                (fun (l : Lit.t) ->
                  match l.Lit.v with Lit.Ge (n, _) -> n = "y" | _ -> false)
                (Learn.lits cut))));
  close_out oc;
  try Sys.remove path with _ -> ()

(* ============================================================ (b) I-S4 ordering *)

(* The learned clause is a [rup], so what its derivation needs is that everything it rests
   on is LIVE AT THAT MOMENT -- which is what forces it to precede the `w` retiring its
   level (D-0018 point 4). [Search.config.break_i_s4] retires the level first. Two things
   must then happen, and both are asserted: the solver's own I-S4 check must report it
   (that is the check this row owed, and a check that only the checker can see is a check
   this project does not have), and the checker must reject the proof. *)
let test_i_s4_ordering () =
  let r, dir, opb, pbp = run settle_src in
  check "b: the settle scene is solved" (r.r_outcome <> Search.Unsat);
  check "b: it learns something" (r.r_stats.Search.n_learned > 0);
  check "b: the learned clauses' derivations really do rest on hole lines"
    (r.r_stats.Search.i_s4_supports > 0);
  check "b: and I-S4's liveness half holds on every one of them"
    (Search.stats_i_s4_broken r.r_stats = []);
  check
    "b: the audit is clean -- every level-0 learned id was retired exactly once (I-X2)"
    (r.r_audit_error = None);
  expect_accepted ~title:"b: the correctly-ordered proof" ~dir ~opb ~pbp;
  cleanup dir [ opb; pbp ];
  (* The break: the `w` first, the derivation second. Without the trace-line pool
     (BAGUETTE_TRACE_REUSE, D-0386, D-0387): under it the retired level's trace lines stay
     dormant in the checker's database, so the hole line is still there when the derivation
     rests on it and the break this lane stages does not happen. *)
  (* M6-T8 (D-0091): under BAGUETTE_DEBUG the I-S4 debug gate in Search stops the run on
     this deliberate violation before any proof is written, which is the gate doing its
     job; the lane asserts THAT instead of the checker's verdict it cannot reach. *)
  if Baguette_core.Debug.enabled then
    check "b BREAK (BAGUETTE_DEBUG): the debug gate stops the run on the I-S4 violation"
      (match
         Writer.For_tests.without_reuse (fun () ->
             run
               ~config:
                 {
                   Search.default_config with
                   test_hooks = { Search.no_test_hooks with break_i_s4 = true };
                 }
               settle_src)
       with
      | exception Failure m -> String.length m > 0
      | _ -> false)
  else
    let rb, dirb, opbb, pbpb =
      Writer.For_tests.without_reuse (fun () ->
          run
            ~config:
              {
                Search.default_config with
                test_hooks = { Search.no_test_hooks with break_i_s4 = true };
              }
            settle_src)
    in
    check "b BREAK: the solver's own I-S4 check reports the violation"
      (Search.stats_i_s4_broken rb.r_stats <> []);
    expect_rejected ~title:"b BREAK: derivation after the `w` retiring its level"
      ~dir:dirb ~opb:opbb ~pbp:pbpb;
    cleanup dirb [ opbb; pbpb ]

(* The other half of the I-S4 debt, and it is a finding rather than a check: the level-0
   learned clause DOES rest on hole lines filed above level 0, which is precisely the
   crossing I-S4's level argument does not cover. It is not a violation here because a
   [rup] names no id -- see learn.ml's header -- and the number is reported so that M2-L6,
   whose reduction steps would be a [pol], does not have to discover it. *)
let test_i_s4_crossings_are_real () =
  let r, dir, opb, pbp = run holes_src in
  check "b: the crossing this row was sent to look for is REAL, not hypothetical"
    (r.r_stats.Search.i_s4_crossings > 0);
  check
    "b: and it is not a violation -- the same run's liveness half is clean and the \
     checker accepts"
    (Search.stats_i_s4_broken r.r_stats = []);
  expect_accepted ~title:"b: a proof whose level-0 clause rests on lines above level 0"
    ~dir ~opb ~pbp;
  cleanup dir [ opb; pbp ]

(* ============================================================ (c) node counts *)

(* Strictly fewer nodes, asserted against [Search.stats.nodes] -- M1-T36's real counter,
   the one `--stats` prints -- and never against the `lvl` proxy, which moves with the
   proof's shape and has moved in this very row (test_engine.ml's [unsat_markers] went
   3 -> 7 on an unchanged tree).

   Both runs are of the SAME scene through the SAME binary; the only difference is
   [config.learn]. *)
let test_node_count_decreases () =
  let off, dir1, opb1, pbp1 = run ~config:Search.no_learning backjump_src in
  let on, dir2, opb2, pbp2 = run backjump_src in
  check "c: the designated scene is UNSAT with learning off" (off.r_outcome = Search.Unsat);
  check "c: and with learning on" (on.r_outcome = Search.Unsat);
  check "c: learning off skips nothing -- M1's search, unaltered"
    (off.r_stats.Search.skipped = 0 && off.r_stats.Search.n_learned = 0);
  check "c: learning on DOES back jump" (on.r_stats.Search.skipped > 0);
  check
    (Printf.sprintf
       "c: the node count strictly DECREASES: %d nodes with learning, %d without"
       on.r_stats.Search.nodes off.r_stats.Search.nodes)
    (on.r_stats.Search.nodes < off.r_stats.Search.nodes);
  check
    "c: the same tree is still exhausted, so the decrease is pruning and not a search \
     that stopped early"
    (Search.stats_consistent on.r_stats ~exhausted:true
    && Search.stats_consistent off.r_stats ~exhausted:true);
  check_eq "c: M1-T36's identity with learning off is unchanged" off.r_stats.Search.nodes
    ((2 * off.r_stats.Search.decisions) + 1);
  check_eq "c: and with learning on it is the identity minus the skips"
    on.r_stats.Search.nodes
    ((2 * on.r_stats.Search.decisions) + 1 - on.r_stats.Search.skipped);
  (* Both proofs verify. A node count that fell because the search stopped reasoning is
     not a saving, and the checker is what says so. *)
  expect_accepted ~title:"c: the proof with learning off" ~dir:dir1 ~opb:opb1 ~pbp:pbp1;
  expect_accepted ~title:"c: the proof with learning on" ~dir:dir2 ~opb:opb2 ~pbp:pbp2;
  cleanup dir1 [ opb1; pbp1 ];
  cleanup dir2 [ opb2; pbp2 ]

(* D-0044's fork, measured rather than asserted. This row took (ii) -- proof-only -- and
   the number that justifies it is how often the cut would have converted to a runtime
   row. If this ever stops being 0 on an integer scene, [Learned.to_linear_row] has grown
   a case and fork (i) is worth revisiting; until then, restricting the cut to the shapes
   that convert would have meant learning nothing at all here. *)
let test_conversion_rate () =
  let r, dir, opb, pbp = run backjump_src in
  check "c: the integer scene learns clauses" (r.r_stats.Search.n_learned > 0);
  check_eq "c: and NONE of them converts to a runtime linear row (D-0044's amendment)"
    r.r_stats.Search.n_converts 0;
  cleanup dir [ opb; pbp ]

(* ================================================ the backjump does not change answers

   The one thing a backjump can get wrong that nothing else in this file would catch: it
   skips branches, and a branch skipped that was not refuted is a solution missed. The
   proof would not say so -- a wrong UNSAT whose refutation the checker accepts is exactly
   the shape M1-T44 was, and it was found by a fuzzer and not by a proof.

   So: every scene here, under forty branching orders each, with learning ON and OFF,
   answering the same thing. Learning OFF is M1's search unaltered, and M1's search is the
   one `test_endtoend.ml` and `test_matrix.ml` check against brute force; this makes it the
   oracle for the backjump rather than re-implementing one. The orders are seeded
   [random_order]s, so the sweep covers trees `spec_order` never builds -- which is where
   the skip rule is actually stressed, since the normative order's conflicts almost always
   rest on the deepest decisions and skip nothing. *)
let test_backjump_answers_the_same () =
  let bad = ref 0 and skips = ref 0 and total = ref 0 in
  List.iter
    (fun src ->
      for seed = 0 to 39 do
        let order = seeded_order seed in
        let on, d1, o1, p1 = run ~order src in
        let off, d2, o2, p2 = run ~order ~config:Search.no_learning src in
        incr total;
        skips := !skips + on.r_stats.Search.skipped;
        let same =
          match (on.r_outcome, off.r_outcome) with
          | Search.Unsat, Search.Unsat -> true
          | Search.Sat a, Search.Sat b -> List.length a = List.length b
          | _ -> false
        in
        if not same then (
          incr bad;
          Printf.printf
            "  seed %d: learning says %s, M1's search says %s -- a skipped branch was \
             not refuted\n"
            seed
            (match on.r_outcome with Search.Sat _ -> "SAT" | _ -> "UNSAT")
            (match off.r_outcome with Search.Sat _ -> "SAT" | _ -> "UNSAT"));
        cleanup d1 [ o1; p1 ];
        cleanup d2 [ o2; p2 ]
      done)
    [ backjump_src; settle_src; holes_src ];
  check
    (Printf.sprintf
       "backjump: %d order/scene pairs agree with M1's search, over %d skipped siblings"
       !total !skips)
    (!bad = 0);
  (* And the sweep has to have exercised the thing it is about. A sweep in which nothing
     was ever skipped agrees with M1's search for the least interesting reason there is. *)
  check "backjump: the sweep really did skip branches" (!skips > 0)

(* ================================================== M2-L10: backjump instance coverage

   docs/ROADMAP.md M2-L10: one skipping instance in the whole suite (backjump_src, 2
   skips) is not something the retention (M2-L4), fallback-rate (M2-L6) or benchmark
   (M2-L8) rows can measure against. Three more instances, each asserting [skipped > 0]
   through [Search.stats] -- the same counter `--stats` prints, never by inspection --
   and each taking a DIFFERENT path: deep_src crosses more than one level in a single
   refutation, bool_src's learned clauses convert and deep_src's/lineq_src's do not,
   lineq_src is a wholly different propagator family (int_lin_eq, not int_ne/int_eq or
   Boolean clauses). Every proof here is also checked by
   test/models/backjump_deep_unsat.fzn, backjump_bool_unsat.fzn and
   backjump_lineq_unsat.fzn's own run through scripts/verify_proof.sh; this in-process
   run re-confirms the same path from inside the solver. *)
let test_m2l10_coverage () =
  (* [~skips] is M2-L13's doing and is stated per scene rather than assumed. Giving the
     learned PB row a runtime consumer (D-0054, lib/core/prop/pb.ml) means [lineq_src]'s
     first conflict derives the empty contradiction, that constraint refutes the model at
     the very next node, and there is nothing left to backjump OVER -- so [skipped] is 0
     there under the default build and the coverage claim moves to the control below.
     The other two scenes are unaffected and still skip. Re-measured, not assumed. *)
  let scene ~title ~convertible ?(skips = true) src =
    let r, dir, opb, pbp = run src in
    check (Printf.sprintf "%s: solved to UNSAT" title) (r.r_outcome = Search.Unsat);
    if skips then
      check
        (Printf.sprintf "%s: skipped > 0 (Search.stats, the real --stats counter)" title)
        (r.r_stats.Search.skipped > 0)
    else (
      check
        (Printf.sprintf "%s: M2-L13 refutes it outright, so there is nothing to skip over"
           title)
        (r.r_stats.Search.skipped = 0);
      (* ...and the coverage M2-L10 asked for is still there, one switch away. A lane
         that only recorded the 0 would have quietly lost the instance. *)
      let off, d, o, pp = run ~config:Search.no_propagate_learned src in
      check
        (Printf.sprintf "%s: CONTROL -- with the learned row inert it backjumps again"
           title)
        (off.r_stats.Search.skipped > 0);
      cleanup d [ o; pp ]);
    check
      (Printf.sprintf "%s: at least one clause learned" title)
      (r.r_stats.Search.n_learned > 0);
    if convertible then
      check_eq
        (Printf.sprintf "%s: every learned clause converts (Boolean order literals)" title)
        r.r_stats.Search.n_converts r.r_stats.Search.n_learned
    else
      check_eq
        (Printf.sprintf "%s: no learned clause converts (threshold inside a ladder)" title)
        r.r_stats.Search.n_converts 0;
    expect_accepted ~title:(title ^ ": the emitted proof") ~dir ~opb ~pbp;
    cleanup dir [ opb; pbp ]
  in
  scene ~title:"M2-L10 deep (3-level backjump)" ~convertible:false deep_src;
  scene ~title:"M2-L10 bool (convertible)" ~convertible:true bool_src;
  scene ~title:"M2-L10 lineq (non-convertible, int_lin_eq)" ~convertible:false
    ~skips:false lineq_src;
  (* And the multi-level claim itself: deep_src's single refutation skips at least
     three siblings, strictly more than backjump_src's two. *)
  let deep, dir, opb, pbp = run deep_src in
  check_eq "M2-L10 deep: skips exactly 3, one per spectator (p, q, r)"
    deep.r_stats.Search.skipped 3;
  cleanup dir [ opb; pbp ]

(* ============================================================ (d) I-S3 *)

let test_i_s3 () =
  List.iter
    (fun (title, src) ->
      let r, dir, opb, pbp = run src in
      check
        (Printf.sprintf
           "d: I-S3 -- level on return equals level on entry, learning on (%s)" title)
        (r.r_entry_level = r.r_exit_level);
      cleanup dir [ opb; pbp ])
    [
      ("backjump scene", backjump_src);
      ("settle scene", settle_src);
      ("holes scene", holes_src);
    ]

(* ============================================================ (f) determinism *)

(* The gate's own question, asked inside the binary: two runs of one solver over one
   model, byte for byte. A learned database iterated in hash order is the specific way
   learning breaks it, and this is the check that would see it. *)
let test_determinism () =
  List.iter
    (fun (title, src) ->
      let a, d1, o1, p1 = run src in
      let b, d2, o2, p2 = run src in
      check
        (Printf.sprintf "f: two runs emit a byte-identical proof (%s)" title)
        (String.equal a.r_proof b.r_proof);
      check
        (Printf.sprintf "f: and byte-identical counters (%s)" title)
        (a.r_stats.Search.nodes = b.r_stats.Search.nodes
        && a.r_stats.Search.skipped = b.r_stats.Search.skipped
        && a.r_stats.Search.n_learned = b.r_stats.Search.n_learned);
      cleanup d1 [ o1; p1 ];
      cleanup d2 [ o2; p2 ])
    [ ("backjump scene", backjump_src); ("holes scene", holes_src) ]

(* ================================================================ M2-L6

   The PB conflict-analysis lane. Six tests, one per lettered requirement of
   docs/ROADMAP.md M2-L6, and the two that matter most are (a) -- the learned inequality
   is strictly stronger than the clause -- and (b) -- the fallback rate is non-degenerate,
   so a build that silently always fell back could not pass. *)

(* A [Learned.t] evaluated at a 0-1 assignment of its literals. The assignment is a
   function because the oracle below enumerates it as a bitmask, not as a list. *)
let row_holds (assign : Lit.t -> bool) (row : Learned.t) =
  let lhs =
    List.fold_left
      (fun acc (tm : Learned.term) ->
        if assign tm.Learned.lit then acc + tm.Learned.coeff else acc)
      0 (Learned.terms row)
  in
  lhs >= Learned.degree row

(* Every literal any of these rows mentions, positive form, deduplicated and sorted so
   the enumeration below is a function of the SET and not of the order. *)
let literal_universe (rows : Learned.t list) =
  let pos (l : Lit.t) = { l with Lit.positive = true } in
  List.sort_uniq Lit.compare
    (List.concat_map (fun r -> List.map pos (Learned.lits r)) rows)

(* ------------------------------------------------------------------ (e) the oracle *)

(* THE ORACLE: the learned inequality is entailed by the rows it was derived from.

   Brute-forced over every 0-1 assignment to the literals involved -- NOT over the
   integer box, and the difference is the point. A cutting-planes derivation (positive
   linear combination, literal-axiom weakening, Chvatal-Gomory division) is sound at every
   0-1 point, whether or not that point respects the order encoding's ladder. So this
   oracle is the right statement about a [pol], and, unlike "every solution of the model
   satisfies the row", it is NEVER VACUOUS -- which matters here because the models that
   exercise this path are unsatisfiable, and a vacuous oracle is one that cannot fail.

   The counts are reported so that a run where the premises are satisfied by NO assignment
   is visible as such rather than passing silently. *)
let oracle_entails ~title (t : Pb.t) =
  let rows = t.Pb.antecedent_rows in
  let universe = literal_universe (t.Pb.row :: rows) in
  let n = List.length universe in
  if n > 16 then
    check
      (Printf.sprintf "%s: oracle SKIPPED, %d literals is too wide to enumerate" title n)
      false
  else
    let arr = Array.of_list universe in
    let premises_met = ref 0 and violations = ref 0 in
    for mask = 0 to (1 lsl n) - 1 do
      let assign (l : Lit.t) =
        let rec idx i =
          if i >= n then None
          else if Lit.equal arr.(i) { l with Lit.positive = true } then Some i
          else idx (i + 1)
        in
        match idx 0 with
        | None -> false
        | Some i ->
            let bit = mask land (1 lsl i) <> 0 in
            if l.Lit.positive then bit else not bit
      in
      if List.for_all (row_holds assign) rows then (
        incr premises_met;
        if not (row_holds assign t.Pb.row) then incr violations)
    done;
    (* The premise count is REPORTED, not asserted. For a conflict derived from rows that
       are jointly infeasible over 0-1 points -- which is what an [int_lin_eq] whose
       right-hand side is not a multiple of its coefficients gives, and it is precisely
       why the search conflicts there -- no point satisfies them and the entailment below
       is vacuously true. A vacuous check is not evidence, so it is labelled as such here
       and the non-vacuous oracle is [test_oracle_primitives]. *)
    Printf.printf "     (%s: %d of %d 0-1 points satisfy the antecedents%s)\n" title
      !premises_met (1 lsl n)
      (if !premises_met = 0 then " -- ENTAILMENT VACUOUS HERE, see test_oracle_primitives"
       else "");
    check
      (Printf.sprintf
         "%s: oracle -- the learned row holds at every point satisfying the antecedents"
         title)
      (!violations = 0)

let test_oracle () =
  print_endline
    "\n-- M2-L6 (e): the learned inequality is entailed by the rows it came from";
  let r, dir, opb, pbp = run lineq_src in
  let rows = Search.stats_pb_rows r.r_stats in
  check "e: the run learned at least one PB row to run the oracle on" (rows <> []);
  List.iteri (fun i t -> oracle_entails ~title:(Printf.sprintf "e: row %d" i) t) rows;
  cleanup dir [ opb; pbp ]

(* ------------------------------------------------------------------ (a) strength *)

(* Test (a), and it is the row's whole justification: the learned inequality is STRICTLY
   STRONGER than the clause the same conflict yields -- it propagates where the clause
   does not.

   "Propagates" is taken literally. [Learned.to_linear] is asked for the runtime instance
   of each object; the clause has none at all (D-0044's fork, measured by M2-L3: a 1UIP
   cut over integer variables puts thresholds strictly inside a ladder and
   [to_linear_row] refuses them), and the PB row does. The instance is then RUN, at the
   root, and asked to do something -- because an instance that exists but never prunes
   would not have justified the row either. *)
let test_strictly_stronger () =
  print_endline
    "\n-- M2-L6 (a): the learned inequality propagates where the clause does not";
  let r, dir, opb, pbp = run lineq_src in
  let st = r.r_stats in
  let c = r.r_compile in
  let decl = Learned.decl_of_encoding c.Compile.encoding in
  (* M2-L13 MOVED THESE FROM 3 TO 1 and the move is the row working. The learned row on
     this model is the empty contradiction; it now has a runtime consumer, so it refutes
     the model at the next node and the second and third conflicts never happen. The
     three-conflict figure is asserted below under [no_propagate_learned], which is what
     makes this a shrunken tree rather than a weakened assertion. *)
  check_eq "a: conflicts analysed" st.Search.n_pb_attempts 1;
  check_eq "a: PB rows learned, no fallback" st.Search.n_pb_learned 1;
  check_eq "a: ...and the fallback count is 0" st.Search.n_pb_fallback 0;
  (let off, d, o, pp = run ~config:Search.no_propagate_learned lineq_src in
   check_eq "a: CONTROL -- with the learned row inert the search takes all three"
     off.r_stats.Search.n_pb_attempts 3;
   check "a: ...so propagating it is what removed two thirds of the conflicts"
     (off.r_stats.Search.n_pb_attempts > st.Search.n_pb_attempts);
   cleanup d [ o; pp ]);
  (* The clause path, on the SAME conflicts, converts nothing. This is M2-L3's own
     measured result and it is restated here because it is the baseline (a) beats. *)
  check_eq "a: the 1UIP clauses of those conflicts convert: none" st.Search.n_converts 0;
  check "a: ...while the PB rows do convert" (st.Search.n_pb_converts > 0);
  check_eq "a: ...and every one of them is stronger than its clause"
    st.Search.n_pb_stronger st.Search.n_pb_learned;
  (* WHAT THE ROW ACTUALLY IS, measured, and it is stronger than the roadmap asked for
     and degenerate in a way the roadmap did not anticipate. Both halves are asserted
     here rather than summarised, because "strictly stronger" is worth nothing as a claim
     if the shape behind it is not on the record.

     Every learned row on this model is the EMPTY ROW WITH POSITIVE DEGREE -- that is,
     CONTRADICTION -- derived in one elimination from the two halves of the int_lin_eq.
     It is legitimate cutting planes and veripb checks it (test (c)): the `>=` half gives
     x1+x2+x3 >= 2.5 and a Chvatal-Gomory division rounds it to >= 3, the `<=` half
     rounds to <= 2, and the two add to 0 >= k/2. The clause path cannot do this at all:
     a clause is a disjunction of negated bounds and the empty clause is the only
     contradiction it has, which a 1UIP cut over a non-empty decision stack never is.

     So the row IS strictly stronger -- it entails the clause, being false everywhere --
     and it is ALSO degenerate as a propagation test, because a contradiction converts
     and prunes trivially. The honest statement is the one made here; a scene where the
     PB path learns a non-trivial INEQUALITY that outpropagates its clause was looked for
     and not found, and lib/core/pb_analysis.ml's "MEASURED" section says why: the ladder
     implications live in separate .opb rows, so the reason row usually does not
     PB-propagate its pivot and the analysis falls back before it gets that far. *)
  let rows = Search.stats_pb_rows st in
  (match rows with
  | [] -> check "a: a PB row to instantiate" false
  | t :: _ -> (
      check "a: the learned row is the empty contradiction -- no terms, positive degree"
        (Learned.terms t.Pb.row = [] && Learned.degree t.Pb.row > 0);
      check "a: it was reached in one elimination from two model rows"
        (t.Pb.steps = 1 && List.length t.Pb.antecedent_rows = 2);
      check "a: ...and it cites model rows only, which is the I-S4 discharge for a pol"
        (List.length (Pb.cited_ids t.Pb.derivation) = 2);
      (* Strictly stronger, checked rather than asserted: a contradiction is false at
         every 0-1 point, so it entails anything -- in particular the clause the same
         conflict yielded, which is NOT false everywhere. *)
      check "a: the contradiction is false at every 0-1 point (so it entails the clause)"
        ((not (row_holds (fun _ -> true) t.Pb.row))
        && not (row_holds (fun _ -> false) t.Pb.row));
      let store = c.Compile.store in
      (* M2-L13 / D-0054 rewrote the second half of this check, and the rewrite is the
         point of that row rather than a repair. It used to ask [Learned.to_linear] for
         the runtime instance, i.e. it decided whether the row may propagate by an
         ALGEBRAIC IDENTITY OVER THE DECLARED BOX -- a proof-side test doing a
         solving-side job (D-0050, D-0054). [to_linear] is gone; [to_linear_row] survives
         as MEASUREMENT only, which is what the first check now says it is, and the
         runtime object is a PB instance over the order literals the row already names. *)
      check "a: to_linear_row still accepts this row -- MEASURED ONLY since M2-L13"
        (Learned.to_linear_row t.Pb.row ~decl <> None);
      match Learned.pb_instance ~id:0 ~row_id:0 store ~decl t.Pb.row with
      | None -> check "a: the PB row builds a runtime PB instance" false
      | Some inst ->
          check "a: the PB row builds a runtime PB instance" true;
          check "a: ...and it is a learned_pb instance, not a Linear one"
            (inst.Propagator.inst_name = "learned_pb");
          let vars = inst.Propagator.inst_vars in
          let before = List.map (fun v -> (v, Store.get store v)) vars in
          let outcome = inst.Propagator.run store in
          let moved = List.exists (fun (v, d) -> Store.get store v <> d) before in
          check "a: running it at the root prunes, or conflicts -- it is not inert"
            (moved || match outcome with Propagator.Conflict _ -> true | _ -> false)));
  cleanup dir [ opb; pbp ]

(* ------------------------------------------------------------------ (a2) the criterion *)

(* Test (a2). Learning the first ASSERTIVE constraint gives the highest backjump in SAT;
   Le Berre et al. (arXiv 2107.13085) show there is no such guarantee for PB. So the
   criterion here must be slack-based, and a cut carrying SEVERAL conflict-level literals
   must be ACCEPTED rather than resolved away.

   Three things are asserted, and the third is the one that would catch a regression:

     1. the criterion in force is the slack one, by name;
     2. its postcondition HOLDS on what it stopped on;
     3. on at least one learned row, the row carries more than one literal falsified at
        the conflict level -- and [Analysis.one_uip]'s clausal rule would therefore NOT
        have been satisfied there. That is the M2-L2 assertion which must not fire here,
        and it is checked by counting rather than by trusting the header. *)
let test_slack_criterion () =
  print_endline "\n-- M2-L6 (a2): the stopping criterion is the slack one, not 1UIP";
  check_eq "a2: the default criterion is the slack-based one" 0
    (String.compare Search.default_config.Search.pb_criterion.Pb.crit_name
       "assertive-slack");
  check "a2: and it is not a literal count -- [first_resolution] is the other instance"
    (List.length Pb.criteria >= 2);
  let r, dir, opb, pbp = run lineq_src in
  let rows = Search.stats_pb_rows r.r_stats in
  check "a2: rows to inspect" (rows <> []);
  List.iteri
    (fun i (t : Pb.t) ->
      check
        (Printf.sprintf "a2: row %d was stopped by the slack criterion" i)
        (String.equal t.Pb.criterion_name "assertive-slack"))
    rows;
  (* MEASURED, and worth stating because it is not what a reader would guess: on this
     model every learned row comes out a UNIT -- one literal. That is the criterion
     working, not failing: a unit row asserts at the lower level immediately. It does mean
     this model cannot exercise the "several conflict-level literals" case, so that case
     is tested directly on the criterion below rather than hoped for from a fixture. *)
  Printf.printf "     (rows learned here have %s terms)\n"
    (String.concat ","
       (List.map
          (fun (t : Pb.t) -> string_of_int (List.length (Learned.terms t.Pb.row)))
          rows));
  cleanup dir [ opb; pbp ];
  (* THE ASSERTION THE ROADMAP ASKS FOR, stated on the criterion itself so that no fixture
     has to happen to produce the shape.

     A row with THREE literals all falsified at the conflict level, whose slack once the
     conflict level is undone is small enough to propagate. The clausal 1UIP rule counts
     three conflict-level literals and says "keep resolving"; the slack rule looks at the
     arithmetic and says "stop, this is good". Le Berre et al. (arXiv 2107.13085) is the
     statement that the second is right and the first has no guarantee behind it for PB.

     [3a + 3b + 3c >= 3], with a, b and c all falsified at level 5 and nothing falsified
     below it. At level 4 nothing is falsified, so the slack is 9 - 3 = 6... which does
     NOT propagate. Tighten it: degree 8, so slack at level 4 is 9 - 8 = 1 and every
     coefficient 3 exceeds it. The row therefore propagates at level 4 and is accepted,
     while carrying three conflict-level literals. *)
  let la = Lit.ge "a" 1 and lb = Lit.ge "b" 1 and lc = Lit.ge "c" 1 in
  let row = Learned.make [ (3, la); (3, lb); (3, lc) ] 8 in
  let level_of (l : Lit.t) = if List.exists (Lit.equal l) [ la; lb; lc ] then 5 else 0 in
  let v = { Pb.c_row = row; c_conflict_level = 5; c_steps = 1; c_level_of = level_of } in
  check_eq "a2: the scene really does carry three conflict-level literals"
    (List.length
       (List.filter
          (fun (tm : Learned.term) -> level_of tm.Learned.lit = 5)
          (Learned.terms row)))
    3;
  check "a2: the slack criterion ACCEPTS it -- several conflict-level literals is fine"
    (Pb.assertive_slack.Pb.stop v);
  check "a2: ...and its postcondition holds on it"
    (Pb.postcondition_holds Pb.assertive_slack v);
  check
    "a2: ...whereas the clausal 1UIP rule would NOT have stopped here (3 > 1), which is \
     the M2-L2 assertion that must not fire in this lane"
    (List.length
       (List.filter
          (fun (tm : Learned.term) -> level_of tm.Learned.lit = 5)
          (Learned.terms row))
    > 1);
  (* And the criterion is not vacuously true: a row that says nothing at the lower level
     is REJECTED, so [stop] is a real test and not a constant. *)
  let loose = Learned.make [ (3, la); (3, lb); (3, lc) ] 3 in
  check "a2: ...and a row that asserts nothing below the conflict level is REJECTED"
    (not (Pb.assertive_slack.Pb.stop { v with Pb.c_row = loose }))

(* ------------------------------------------------------------------ (b) the rate *)

(* Test (b). The clause path is PERMANENT (D-0044), so a build in which PB analysis never
   succeeded would be green in every other measure this suite has. The rate is therefore
   instrumented, reported by --stats, and asserted NON-DEGENERATE on a fixture: at least
   one model where it is 0, and at least one where it is 1, so that neither "always
   falls back" nor "the counter is never incremented" can pass.

   [bool_src] falls back because [array_bool_or] exposes no PB row; [lineq_src] does not
   fall back at all. Both facts are about lib/core/propagator.ml's [pb_row] being [None]
   for a clause propagator, which is deliberate and documented there. *)
let test_fallback_rate () =
  print_endline "\n-- M2-L6 (b): the fallback rate is instrumented and non-degenerate";
  let a, d1, o1, p1 = run lineq_src in
  let b, d2, o2, p2 = run bool_src in
  check_eq "b: lineq -- conflicts analysed" a.r_stats.Search.n_pb_attempts 1;
  check "b: lineq -- the rate is 0.00, i.e. the PB path really ran"
    (Search.stats_pb_fallback_rate a.r_stats = 0.);
  check "b: lineq -- and rows were learned" (a.r_stats.Search.n_pb_learned > 0);
  check "b: bool -- the rate is 1.00, i.e. the fallback really is taken"
    (Search.stats_pb_fallback_rate b.r_stats = 1.);
  check "b: bool -- and the reason is recorded, not just counted"
    (Search.stats_pb_fallbacks b.r_stats <> []);
  check "b: bool -- the reason names the propagator that has no PB row"
    (match Search.stats_pb_fallbacks b.r_stats with
    | m :: _ -> contains ~needle:"no PB row" m
    | [] -> false);
  (* The denominator is real: attempts = learned + fallbacks, on both runs. A counter
     that did not satisfy this would be one the rate could not be computed from. *)
  check_eq "b: lineq -- attempts = learned + fallbacks" a.r_stats.Search.n_pb_attempts
    (a.r_stats.Search.n_pb_learned + a.r_stats.Search.n_pb_fallback);
  check_eq "b: bool -- attempts = learned + fallbacks" b.r_stats.Search.n_pb_attempts
    (b.r_stats.Search.n_pb_learned + b.r_stats.Search.n_pb_fallback);
  (* And with the PB path switched off, nothing is attempted at all -- so the counters
     measure this row's code and not something that was happening anyway. *)
  let c, d3, o3, p3 = run ~config:Search.no_pb lineq_src in
  check_eq "b: with cfg.pb off, nothing is attempted" c.r_stats.Search.n_pb_attempts 0;
  check_eq "b: ...and nothing is learned by this path" c.r_stats.Search.n_pb_learned 0;
  (* M2-L13 CHANGED WHAT THIS LAST CHECK CAN CLAIM, and the change is a finding rather
     than a repair. Until M2-L13 the PB path had no runtime effect, so switching it off
     left the SEARCH identical and the clause counts with it. It has one now: with
     [cfg.pb] off there is no learned PB row, so no [Pb.Learned_pb] instance, so this
     model takes three conflicts instead of one and learns three clauses instead of one.
     Turning the PB path off is no longer a proof-side-only switch.

     What survives, and is what the check was for, is that the clause path does not
     depend on the PB path's PRESENCE: compare against a run with [cfg.pb] ON and only
     the registration off, and the clause counts agree exactly. *)
  let e, d4, o4, p4 = run ~config:Search.no_propagate_learned lineq_src in
  check "b: ...and with the PB path on but inert, the clause path matches cfg.pb=off"
    (c.r_stats.Search.n_learned = e.r_stats.Search.n_learned);
  check "b: ...while switching cfg.pb off now changes the search, which it did not before"
    (c.r_stats.Search.n_learned <> a.r_stats.Search.n_learned);
  cleanup d4 [ o4; p4 ];
  cleanup d1 [ o1; p1 ];
  cleanup d2 [ o2; p2 ];
  cleanup d3 [ o3; p3 ]

(* ------------------------------------------------------------------ (c) the proof *)

(* Test (c). The PB row reaches the page as a [pol] that STATES what it derives, so the
   checker compares our [Learned.combine] arithmetic against its own and rejects the line
   where they differ. That makes this test much sharper than "the proof is accepted": it
   is the arithmetic of this row being checked by veripb rather than by an assertion.

   Both the model that learns PB rows and the model that falls back are checked, so the
   two paths are covered and not just the one. *)
let test_proof_accepted () =
  print_endline "\n-- M2-L6 (c): the proof is accepted, with the stated pol on the page";
  List.iter
    (fun (title, src) ->
      let r, dir, opb, pbp = run src in
      check
        (Printf.sprintf "c: %s: the audit is clean (I-X2: every learned id retired)" title)
        (r.r_audit_error = None);
      expect_accepted ~title:(Printf.sprintf "c: %s" title) ~dir ~opb ~pbp;
      cleanup dir [ opb; pbp ])
    [
      ("lineq (PB path)", lineq_src);
      ("bool (fallback path)", bool_src);
      ("backjump (fallback path)", backjump_src);
    ]

(* ------------------------------------------------------------------ (d) I-X8 *)

(* Test (d). I-X8 / D-0029: coefficient growth must RAISE, not wrap. [Learned.combine] is
   the one place in this solver where coefficients multiply without bound, so it is where
   the cap is met.

   Two halves, and the second is what makes the first worth having:

     1. the arithmetic raises. A scene built to force growth past [Checked]'s cap asserts
        [Checked.Overflow], not a wrapped negative coefficient.
     2. the LOOP turns that raise into a fallback rather than into a crash. An overflow
        during conflict analysis is a reason to learn a clause instead; it is never a
        reason to abandon a solve, and it is never a reason to wrap. *)
let test_overflow_raises () =
  print_endline "\n-- M2-L6 (d): coefficient growth raises (I-X8 / D-0029)";
  let l1 = Lit.ge "x" 1 and l2 = Lit.ge "y" 1 in
  let big = max_int / 4 in
  let a = Learned.make [ (big, l1) ] 1 in
  let b = Learned.make [ (big, l2) ] 1 in
  (* A modest combination is fine and does not raise: the break has to be the cap, not
     any multiplication at all. *)
  check "d: a combination inside the cap does not raise"
    (try
       let _ = Learned.combine a 1 b 1 in
       true
     with Checked.Overflow _ -> false);
  check "d: growth past the cap RAISES Checked.Overflow, it does not wrap"
    (try
       let r = Learned.combine a big b big in
       (* If we get here the cap did not fire. Report the coefficient we got, because a
          wrapped NEGATIVE coefficient is the specific failure I-X8 exists to prevent and
          it would otherwise look like an ordinary row. *)
       Printf.printf
         "     (no raise; first coefficient came out as %d -- a negative here is the \
          wrap I-X8 forbids)\n"
         (match Learned.terms r with tm :: _ -> tm.Learned.coeff | [] -> 0);
       false
     with Checked.Overflow _ -> true);
  (* And the scaled degree overflows too, which is the other operand of the same rule. *)
  check "d: the degree is checked as well as the coefficients"
    (try
       let _ =
         Learned.combine
           (Learned.make [ (1, l1) ] big)
           big
           (Learned.make [ (1, l2) ] big)
           big
       in
       false
     with Checked.Overflow _ -> true)

(* ------------------------------------------------- determinism of the PB path *)

(* The gate requires two runs to emit a byte-identical proof, and a learned row whose
   terms came out of a hash table is the way that breaks. M2-L3 checks this for the clause
   path; the PB path adds rows to the same proof, so it is checked here too. *)
let test_pb_determinism () =
  print_endline "\n-- M2-L6: two runs emit a byte-identical proof with the PB path on";
  let a, d1, o1, p1 = run lineq_src in
  let b, d2, o2, p2 = run lineq_src in
  check "pb: two runs emit a byte-identical proof" (String.equal a.r_proof b.r_proof);
  check_eq "pb: and identical PB counters" a.r_stats.Search.n_pb_learned
    b.r_stats.Search.n_pb_learned;
  check "pb: and identical learned rows"
    (List.length (Search.stats_pb_rows a.r_stats)
     = List.length (Search.stats_pb_rows b.r_stats)
    && List.for_all2
         (fun (x : Pb.t) (y : Pb.t) ->
           String.equal (Learned.to_string x.Pb.row) (Learned.to_string y.Pb.row))
         (Search.stats_pb_rows a.r_stats)
         (Search.stats_pb_rows b.r_stats));
  cleanup d1 [ o1; p1 ];
  cleanup d2 [ o2; p2 ]

(* THE NON-VACUOUS ORACLE (docs/ROADMAP.md M2-L6 test (e)).

   [test_oracle] above runs the entailment on rows a real solve derived, which is the
   right thing to check but is vacuous on the models that exercise this path: their
   antecedents have no 0-1 model at all, which is exactly why the search conflicts on
   them. So the entailment is also checked here, exhaustively, on rows chosen so that the
   premises ARE satisfiable -- and the number of points at which they hold is asserted to
   be positive, so this oracle cannot go vacuous without failing.

   What is checked is the soundness of the two primitives the derivation is built from,
   at every 0-1 point:

     1. [Learned.combine a ca b cb] -- a positive linear combination, including the
        complementary-literal cancellation that [Learned.make] deliberately does not do.
        The cancellation is the step most likely to be wrong and the one the checkers
        would catch only indirectly.
     2. [Reduce]'s output -- literal-axiom weakening followed by Chvatal-Gomory division.
        Division is sound at 0-1 points (if [sum a_i l_i >= b] holds then
        [sum ceil(a_i/d) l_i >= ceil(b/d)] holds), which is what makes the whole
        derivation sound at points that do not respect the order encoding's ladder.

   Together with test (c) -- where the [pol] STATES the row and veripb compares our
   arithmetic with its own -- this is the derivation checked from both ends. *)
let entails ~title ~(premises : Learned.t list) ~(conclusion : Learned.t) =
  let universe = literal_universe (conclusion :: premises) in
  let n = List.length universe in
  let arr = Array.of_list universe in
  let premises_met = ref 0 and violations = ref 0 in
  for mask = 0 to (1 lsl n) - 1 do
    let assign (l : Lit.t) =
      let rec idx i =
        if i >= n then None
        else if Lit.equal arr.(i) { l with Lit.positive = true } then Some i
        else idx (i + 1)
      in
      match idx 0 with
      | None -> false
      | Some i ->
          let bit = mask land (1 lsl i) <> 0 in
          if l.Lit.positive then bit else not bit
    in
    if List.for_all (row_holds assign) premises then (
      incr premises_met;
      if not (row_holds assign conclusion) then incr violations)
  done;
  check
    (Printf.sprintf "%s: the premises are satisfiable (%d of %d points) -- not vacuous"
       title !premises_met (1 lsl n))
    (!premises_met > 0);
  check
    (Printf.sprintf "%s: and the conclusion holds at every one of them" title)
    (!violations = 0)

let test_oracle_primitives () =
  print_endline "\n-- M2-L6 (e): the derivation's primitives are sound at every 0-1 point";
  let a = Lit.ge "a" 1 and b = Lit.ge "b" 1 and c = Lit.ge "c" 1 and d = Lit.ge "d" 1 in
  (* 1. plain addition. *)
  let r1 = Learned.make [ (3, a); (2, b) ] 4 in
  let r2 = Learned.make [ (1, b); (4, c) ] 3 in
  entails ~title:"e: combine 1*r1 + 1*r2" ~premises:[ r1; r2 ]
    ~conclusion:(Learned.combine r1 1 r2 1);
  entails ~title:"e: combine 2*r1 + 3*r2" ~premises:[ r1; r2 ]
    ~conclusion:(Learned.combine r1 2 r2 3);
  (* 2. the CANCELLATION, which is the step [Learned.make] does not do and the one this
     row added. [a] on one side and [~a] on the other must cancel and lower the degree,
     and the result must still be entailed. *)
  let p = Learned.make [ (3, a); (2, b) ] 3 in
  let q = Learned.make [ (3, Lit.negate a); (2, c) ] 2 in
  let cancelled = Learned.combine p 1 q 1 in
  check "e: the complementary pair really did cancel -- no [a] term survives"
    (not
       (List.exists
          (fun (tm : Learned.term) -> Lit.var_equal tm.Learned.lit.Lit.v a.Lit.v)
          (Learned.terms cancelled)));
  entails ~title:"e: combine with cancellation" ~premises:[ p; q ] ~conclusion:cancelled;
  (* 3. REDUCTION: weaken, then divide. Both rules, on a row where they differ -- this is
     lib/core/reduce.ml's own worked case, [3v + 3u + 1w >= 5] with pivot [v]. *)
  let v = Lit.ge "v" 1 and u = Lit.ge "u" 1 and w = Lit.ge "w" 1 in
  let row = Learned.make [ (3, v); (3, u); (1, w) ] 5 in
  let falsified _ = false in
  let view = { Reduce.row; pivot = v; falsified } in
  List.iter
    (fun (rule : Reduce.t) ->
      match rule.Reduce.reduce view with
      | None ->
          check (Printf.sprintf "e: %s reduces the worked case" rule.Reduce.name) false
      | Some o ->
          check (Printf.sprintf "e: %s reduces the worked case" rule.Reduce.name) true;
          entails
            ~title:(Printf.sprintf "e: %s's reduced row" rule.Reduce.name)
            ~premises:[ row ] ~conclusion:o.Reduce.reduced)
    [ Reduce.division; Reduce.round_to_one ];
  (* And the difference between the two rules is real, which is what makes checking both
     worth doing: [round_to_one] keeps [u], [division] throws it away. *)
  (match (Reduce.division.Reduce.reduce view, Reduce.round_to_one.Reduce.reduce view) with
  | Some dv, Some rt ->
      check "e: round_to_one keeps strictly more than division does"
        (List.length (Learned.terms rt.Reduce.reduced)
        > List.length (Learned.terms dv.Reduce.reduced))
  | _ -> check "e: both rules applied" false);
  (* 4. The whole step, end to end: reduce a reason and add it to a conflicting row, the
     way [Pb_analysis.step] does, and check the result is entailed by both originals. *)
  let conflict = Learned.make [ (2, Lit.negate v); (2, d) ] 2 in
  match Reduce.round_to_one.Reduce.reduce view with
  | None -> check "e: the end-to-end step reduced" false
  | Some o ->
      let combined = Learned.combine conflict 1 o.Reduce.reduced 2 in
      check "e: the end-to-end step reduced" true;
      entails ~title:"e: conflict + 2 * reduce(reason)" ~premises:[ conflict; row ]
        ~conclusion:combined

(* ============================================================== (M7-T6) the settle gap

   D-0070. A decision push that SETTLES past a hole lands on a bound strictly stronger
   than the literal the branch assumed. [Search.bridges] writes that step down as a line

       rup <the settled bound> \/ ~<the assumed literal> \/ ~<each ancestor decision>

   and its own [rup] reaches the settled bound only once the ancestors are asserted --
   by the hole's own trace line, or by the disequality's .opb rows, both of which need
   them. The implication graph has no edge for the settle, so [Learn.levels] never names
   the levels those ancestors sit at, and filtering the nogood by [Learn.levels] alone
   drops exactly the literals the bridge rests on. The nogood then no longer entails its
   own bridge and 3.0.2 refuses it -- at the nogood, several inferences away from the
   settle that caused it.

   THE MODEL IS SATISFIABLE ON PURPOSE. D-0066: `rup` is vacuous over a contradictory
   database, so the same break on an UNSAT model is ACCEPTED and this lane would be
   testing nothing. It is test/models/rup_level0_nogood_sat.fzn, which is the shape
   M7-T3 reduced out of the MiniZinc corpus. *)
let settle_src =
  "var 1..11: x0;\n\
   var 1..11: x1;\n\
   var 1..11: x2;\n\
   var 1..11: x3;\n\
   var 1..11: x4;\n\
   var 1..11: x5;\n\
   var 1..11: x6;\n\
   var 1..11: x7;\n\
   var 1..11: x8;\n\
   var bool: b0;\n\
   var bool: b1;\n\
   constraint int_ne(x3,x6);\n\
   constraint int_ne(x6,x7);\n\
   constraint int_lin_eq([-2,1,-1,1],[x7,x2,x8,x0],7);\n\
   constraint int_lin_le_reif([-2,-2],[x3,x6],-9,b0);\n\
   constraint int_lin_le_reif([2,1,-1,-1],[x7,x1,x0,x2],6,b1);\n\
   solve satisfy;\n"

(* The line the checker stopped at, as it names it: "Checking error at <path>:<n>"
   (from VeriPB source d5644ca4 on; "Verification error at" in the June 2026 build --
   D-0100, both recognised).
   Pinning it is what separates "some `rup` in this proof failed" from "THIS one did",
   and CLAUDE.md is explicit that "reverse unit propagation" on its own is too weak a
   match -- every other RUP failure in the same proof would satisfy it. *)
let failing_line out proof =
  (* Hand-rolled rather than [Str], because test/unit/dune is a contention hotspot
     (CLAUDE.md) and adding a library to it for one line is not worth the conflict. *)
  let find_marker marker =
    let n = String.length out and m = String.length marker in
    let rec go i =
      if i + m > n then None
      else if String.sub out i m = marker then Some (i + m)
      else go (i + 1)
    in
    go 0
  in
  let found =
    match find_marker "Checking error at " with
    | Some _ as r -> r
    | None -> find_marker "Verification error at "
  in
  match found with
  | None -> None
  | Some start -> (
      (* ...<path>:<line>, and the line number is the trailing run of digits on it. *)
      let stop = ref start in
      let n = String.length out in
      while !stop < n && out.[!stop] <> '\n' do
        incr stop
      done;
      let tail = String.sub out start (!stop - start) in
      match String.rindex_opt tail ':' with
      | None -> None
      | Some c -> (
          let digits = String.sub tail (c + 1) (String.length tail - c - 1) in
          match int_of_string_opt (String.trim digits) with
          | None -> None
          | Some k -> (
              let lines = String.split_on_char '\n' proof in
              match List.nth_opt lines (k - 1) with None -> None | Some l -> Some (k, l)))
      )

let test_settle_bridge_survives_the_filter () =
  print_endline "\n-- M7-T6/D-0070: the nogood keeps what its bridge rests on --";
  (* The honest side: the default build, over a SAT model, accepted. *)
  let r, dir, opb, pbp = run settle_src in
  check "M7-T6: the model is satisfiable (the answer was never in doubt)"
    (match r.r_outcome with Search.Sat _ -> true | _ -> false);
  check
    "M7-T6: the search took a decision that settled past a hole, so the lane is \
     exercising the settle path and not something incidental"
    (r.r_stats.Search.n_bridges > 0);
  check
    "M7-T6: the solution is logged with a non-empty `sol` line (the control for the \
     empty-model lane below)"
    (contains ~needle:"\nsol x" r.r_proof || contains ~needle:"\nsol ~x" r.r_proof);
  expect_accepted ~title:"M7-T6: the default build's proof" ~dir ~opb ~pbp;
  cleanup dir [ opb; pbp ];
  (* The break: filter the nogood by [Learn.levels] alone, as this module did before. *)
  let b, bdir, bopb, bpbp =
    run
      ~config:
        {
          Search.default_config with
          test_hooks = { Search.no_test_hooks with break_bridge_levels = true };
        }
      settle_src
  in
  check
    "M7-T6 break: the ANSWER is unchanged -- this defect is in the artefact, not in the \
     search"
    (match (b.r_outcome, r.r_outcome) with
    | Search.Sat x, Search.Sat y -> x = y
    | _ -> false);
  (match veripb ~dir:bdir ~opb:bopb ~pbp:bpbp with
  | None ->
      incr failures;
      Printf.printf
        "FAIL M7-T6 break: veripb not found -- the break was NOT checked. Do not treat \
         this as a pass.\n"
  | Some (true, _) ->
      incr failures;
      Printf.printf
        "FAIL M7-T6 break: the break was performed and veripb ACCEPTED the proof anyway. \
         The protection this test exists for is not load-bearing; say so rather than \
         deleting the test.\n"
  | Some (false, out) -> (
      check "M7-T6 break: veripb rejects the proof" true;
      check
        "M7-T6 break: the rejection is the RUP judgement, at full wording -- not a parse \
         error and not an exit status"
        (rejection_recognised out);
      (* And it is the NOGOOD that failed, not some other `rup` in the same proof. A
         nogood is a clause over negated DECISION literals plus what the branch
         established; a bridge line, the other thing on this page that could fail this
         way, is the one that carries the settled bound POSITIVE and its own assumed
         literal negated. So the line is pinned by being a `rup` that the honest proof
         does NOT contain -- the two proofs differ in exactly the nogoods. *)
      match failing_line out b.r_proof with
      | None ->
          incr failures;
          Printf.printf
            "FAIL M7-T6 break: veripb rejected but named no line, so the lane cannot say \
             WHICH step it judged. It said:\n\
             %s\n"
            out
      | Some (n, l) ->
          check
            (Printf.sprintf
               "M7-T6 break: the rejected line %d is a `rup`, which is what a nogood is \
                emitted as"
               n)
            (contains ~needle:" rup " l);
          check
            "M7-T6 break: the rejected line is one the DEFAULT build does not emit, so \
             the break is what put it there"
            (not (contains ~needle:(String.trim l) r.r_proof))));
  cleanup bdir [ bopb; bpbp ]

(* ======================================================== (M7-T6) the empty model

   D-0070, second half, and a DIFFERENT bug from the one above: a model that declares no
   variables produced `conclusion SAT` with no `sol` line before it, because
   [Writer.conclusion] guarded the `sol` on the literal list being non-empty. 3.0.2
   refuses the whole proof. Two of the three corpus rejections D-0068 measured are this,
   not the settle gap. *)
let empty_src = "solve satisfy;\n"

let test_empty_model_logs_its_solution () =
  print_endline "\n-- M7-T6/D-0070: a model with no variables still logs its solution --";
  let r, dir, opb, pbp = run empty_src in
  check "M7-T6 empty: the model is satisfiable"
    (match r.r_outcome with Search.Sat _ -> true | _ -> false);
  (* The writer renders it as `sol  ;` -- [Printf.sprintf "sol %s"] over an empty
     literal string, then [rule]'s own " ;". 3.0.2 accepts that; the check is that the
     line is THERE and carries no literals, not what its whitespace looks like. *)
  let sol_lines =
    List.filter
      (fun l -> String.length l >= 3 && String.sub l 0 3 = "sol")
      (String.split_on_char '\n' r.r_proof)
  in
  check "M7-T6 empty: the proof carries exactly one `sol` line" (List.length sol_lines = 1);
  check
    "M7-T6 empty: and it carries no literals, which is the honest line for a model whose \
     encoding has no variables"
    (match sol_lines with
    | [ l ] ->
        String.for_all
          (fun c -> not ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '~'))
          (String.sub l 3 (String.length l - 3))
    | _ -> false);
  expect_accepted ~title:"M7-T6 empty: the empty model's proof" ~dir ~opb ~pbp;
  (* The break, by mutating bytes: take the `sol ;` line back out and watch the checker
     say the thing this bug said. The wording is pinned at full strength; an exit status
     would not tell this judgement from a parse error. *)
  let bpbp = Filename.concat dir "broken.pbp" in
  let oc = open_out bpbp in
  List.iter
    (fun l ->
      if not (String.length l >= 3 && String.sub l 0 3 = "sol") then
        output_string oc (l ^ "\n"))
    (List.filter (fun l -> l <> "") (String.split_on_char '\n' r.r_proof));
  close_out oc;
  (match veripb ~dir ~opb ~pbp:bpbp with
  | None ->
      incr failures;
      Printf.printf
        "FAIL M7-T6 empty break: veripb not found -- the break was NOT checked. Do not \
         treat this as a pass.\n"
  | Some (true, _) ->
      incr failures;
      Printf.printf
        "FAIL M7-T6 empty break: the `sol` line was removed and veripb ACCEPTED the \
         proof anyway.\n"
  | Some (false, out) ->
      check "M7-T6 empty break: veripb rejects a `conclusion SAT` with nothing logged"
        true;
      check "M7-T6 empty break: at the checker's own full wording, not on an exit status"
        (contains ~needle:"No solution has been logged in the proof" out));
  cleanup dir [ opb; pbp; bpbp ]

(* ============================== M7-T12 / D-0077: the ASSIGNMENT decision

   The second decision shape and its proof obligations. Read D-0077 and
   [Search.branch_assign]'s header before changing anything here; the three things these
   lanes assert are the three the record argues, and each has a break beside it.

   EVERY ASSERTION IS ON THE DECISION SEQUENCE, never on the answer. A value choice
   cannot change the answer at all -- the search is complete either way -- so a test that
   checked the solution could not tell `indomain_median` from `indomain_min`, from the
   two-nested-splits substitution M7-T9 refused, or from the annotation being dropped on
   the floor. That is the failure docs/SPEC.md 3.4 exists to forbid.

   TWO OF THE THREE SCENES ARE SATISFIABLE, and that is D-0053 and D-0066-as-amended
   rather than a preference: over a contradictory database both `red` and `rup` can be
   accepted vacuously, so a break lane on an UNSAT scene can redden for the wrong reason
   or not at all. The UNSAT scene here is the backjump one, whose assertion is about
   which siblings were NOT explored -- a fact about the search, which the checker is not
   the oracle for. *)

(* x + y = 5 over 0..4, with y <> 3. Root propagation leaves both in 1..4 and nothing
   fixed. x's lower median is 2, strictly interior, so the first decision is an ASSIGN;
   x = 2 forces y = 3 and fails; the node is re-entered with 2 removed and x's lower
   median is then 3, interior again, which is the answer. test/models/median_assign_sat.fzn
   is this scene end to end through the CLI. *)
let median_sat_src =
  "var 0..4: x;\n\
   var 0..4: y;\n\
   constraint int_lin_eq([1,1],[x,y],5);\n\
   constraint int_ne(y,3);\n\
   solve satisfy;\n"

(* An assignment INSIDE an assignment, so the inner one's clause has a real tail and the
   hole it punches is not globally valid. Every exclusion is an `int_lin_ne`, which is
   VALUE consistent and so invisible to root propagation; the contradictions have to be
   found by branching. test/models/median_assign_under_decision_sat.fzn is the twin. *)
let median_nested_src =
  "var 0..4: x;\n\
   var 0..2: u;\n\
   var 0..2: v;\n\
   constraint int_lin_le([1,1,1],[x,u,v],3);\n\
   constraint int_lin_ne([1,1,1],[x,u,v],1);\n\
   constraint int_lin_ne([1,1,1],[x,u,v],2);\n\
   constraint int_lin_ne([1,1,1],[x,u,v],3);\n\
   solve satisfy;\n"

(* [backjump_src] with its two Boolean spectators replaced by ONE five-wide spectator, so
   that the spectator's decision is an assignment rather than a split. Nothing below
   depends on s, so the refutation of x <> y /\ x = y names neither of the assignment's
   levels -- which is the backjump arm. *)
let median_backjump_src =
  "var 0..4: s;\n\
   var 0..3: x;\n\
   var 0..3: y;\n\
   constraint int_ne(x, y);\n\
   constraint int_eq(x, y);\n\
   solve satisfy;\n"

(* input_order + indomain_median, which is what
   `int_search(..., input_order, indomain_median, complete)` compiles to -- built here
   rather than read off the annotation so the scenes above stay ordinary `solve satisfy`
   models and the decision sequence is recorded at the one place it is produced. *)
let median_order log store cands =
  let v = Search.input_order store cands in
  let c = Search.indomain_median store v in
  log := c :: !log;
  c

(* The same, but median ONLY on the first-declared variable and indomain_min elsewhere.
   [median_backjump_src]'s point is a spectator assignment over a subtree branched the
   ordinary way, so the two value choices must be told apart by variable. *)
let spectator_median_order log store cands =
  let v = Search.input_order store cands in
  let c =
    if String.equal (Store.name store v) "s" then Search.indomain_median store v
    else Search.indomain_min store v
  in
  log := c :: !log;
  c

let choices_of log = List.rev !log

let describe (c : Search.choice) =
  match c with
  | Search.Assign a -> Printf.sprintf "assign(%d)" a.Search.a_value
  | Search.Split d ->
      Printf.sprintf "split(%d,%s)" d.Search.d_split
        (if d.Search.d_high_first then "hi" else "lo")

let describe_all cs = String.concat " " (List.map describe cs)

(* (a) THE DECISION SEQUENCE. Two assignments, at the two medians the re-entry produces,
   and the second median is the one the two-nested-splits construction cannot reach: after
   x = 2 fails, the remaining values are {1,3,4} and their lower median is 3. A nested
   split would have recursed into {1} first (M7-T9's drift), so this sequence is exactly
   what distinguishes the shape this row built from the substitution it refused. *)
let test_m7t12_decision_sequence () =
  let log = ref [] in
  let r, dir, opb, pbp = run ~order:(median_order log) median_sat_src in
  let cs = choices_of log in
  (match r.r_outcome with
  | Search.Sat _ ->
      check "M7-T12 (a): the scene is satisfiable, as the break lanes need" true
  | Search.Unsat ->
      incr failures;
      print_endline "FAIL M7-T12 (a): median_sat_src must be SAT");
  let want = "assign(2) assign(3)" in
  let got = describe_all cs in
  if String.equal got want then
    check "M7-T12 (a): the decision sequence is assign(2) then assign(3)" true
  else (
    incr failures;
    Printf.printf
      "FAIL M7-T12 (a): the decision sequence is %s, want %s. A sequence of splits is \
       the two-nested-splits substitution M7-T9 refused, not this shape.\n"
      got want);
  check "M7-T12 (a): both are interior assignments, neither is a split"
    (List.for_all (function Search.Assign _ -> true | _ -> false) cs);
  (* M1-T36's identity, with M7-T12's term. An assignment takes two decisions and
     dispatches one child, so a shape that quietly explored a sibling would break this
     before it broke anything in the proof. *)
  check "M7-T12 (a): the node/decision identity holds with the assignment term"
    (r.r_stats.Search.nodes
    = (2 * r.r_stats.Search.decisions)
      + 1 - r.r_stats.Search.skipped
      - (3 * r.r_stats.Search.assigns));
  check_eq "M7-T12 (a): ... and it counted two assignments" r.r_stats.Search.assigns 2;
  expect_accepted ~title:"M7-T12 (a)" ~dir ~opb ~pbp;
  cleanup dir [ opb; pbp ]

(* (b) THE ASSIGNMENT CLAUSE, AND THE BREAK THAT STRENGTHENS IT.

   The clause a failed assignment branch is weakened into is sound because it is a
   SUPERSET of the child's nogood. [break_assign_clause] drops its upper half, which
   makes it a strengthening instead, and the checker must refuse it. Over a SATISFIABLE
   scene, per D-0053/D-0066: on an UNSAT one the database is contradictory and the `rup`
   would be accepted vacuously. *)
let test_m7t12_clause_break () =
  let log = ref [] in
  let r, dir, opb, pbp =
    run
      ~config:
        {
          Search.default_config with
          test_hooks = { Search.no_test_hooks with break_assign_clause = true };
        }
      ~order:(median_order log) median_sat_src
  in
  check "M7-T12 (b): the break does not change the ANSWER -- only the proof is wrong"
    (match r.r_outcome with Search.Sat _ -> true | Search.Unsat -> false);
  expect_rejected ~title:"M7-T12 (b) BREAK: the assignment clause loses its upper half"
    ~dir ~opb ~pbp;
  cleanup dir [ opb; pbp ];
  (* The control: the same scene, the same order, the break off. Without this the lane
     above would pass just as well if the scene's proof never verified at all. *)
  let log = ref [] in
  let _, dir, opb, pbp = run ~order:(median_order log) median_sat_src in
  expect_accepted ~title:"M7-T12 (b) CONTROL: unbroken, the same scene verifies" ~dir ~opb
    ~pbp;
  cleanup dir [ opb; pbp ]

(* (c) THE HOLE'S TAIL, AND THE D-0075 BREAK.

   The hole an assignment punches is an ordinary logged pruning, and its trace line must
   carry the decisions in force -- otherwise it states `x <> m` unconditionally, which is
   false at every other node. [break_assign_facts] empties that tail.

   THE SCENE HAS TO NEST. At the root the tail is empty honestly, so the break is
   invisible there; [median_nested_src] takes its second assignment inside the first, and
   that is the one whose line the checker can refuse. The control below is what says the
   scene reaches the nested case at all. *)
let test_m7t12_hole_tail_break () =
  let log = ref [] in
  let r, dir, opb, pbp = run ~order:(median_order log) median_nested_src in
  let cs = choices_of log in
  check "M7-T12 (c): the nested scene really does take an assignment under an assignment"
    (match cs with Search.Assign _ :: Search.Assign _ :: _ -> true | _ -> false);
  check "M7-T12 (c): ... and it is satisfiable, which is what makes the break checkable"
    (match r.r_outcome with Search.Sat _ -> true | Search.Unsat -> false);
  expect_accepted ~title:"M7-T12 (c) CONTROL: the nested scene verifies unbroken" ~dir
    ~opb ~pbp;
  cleanup dir [ opb; pbp ];
  let log = ref [] in
  let _, dir, opb, pbp =
    run
      ~config:
        {
          Search.default_config with
          test_hooks = { Search.no_test_hooks with break_assign_facts = true };
        }
      ~order:(median_order log) median_nested_src
  in
  expect_rejected
    ~title:"M7-T12 (c) BREAK: the hole's trace line states no facts (D-0075)" ~dir ~opb
    ~pbp;
  cleanup dir [ opb; pbp ]

(* (d) THE BACKJUMP THROUGH AN ASSIGNMENT.

   An assignment opens two levels and dispatches one child. When that child's nogood
   names NEITHER of them it refutes the node whatever the assigned variable is, and the
   re-entry must not happen: the value is not removed, no assignment clause is written,
   and both levels are skipped. This is the arm where an unsound resolvent would live if
   this shape had one -- it is the only place the assignment's own levels are discharged
   without a clause being emitted about them.

   [median_backjump_src]'s s is a spectator: nothing below it depends on it, so the
   refutation of `x <> y /\ x = y` names only x's and y's levels. The assertions are that
   the spectator was decided exactly ONCE (a re-entry would decide it again, on a domain
   with 2 removed) and that the skip count went up by the assignment's two levels. *)
let test_m7t12_backjump_through_assignment () =
  let log = ref [] in
  let r, dir, opb, pbp = run ~order:(spectator_median_order log) median_backjump_src in
  let cs = choices_of log in
  check "M7-T12 (d): the spectator is assigned its interior median 2"
    (match cs with Search.Assign a :: _ -> a.Search.a_value = 2 | _ -> false);
  check "M7-T12 (d): the search is UNSAT, so the whole tree was closed"
    (r.r_outcome = Search.Unsat);
  check_eq
    "M7-T12 (d): the spectator was decided exactly ONCE -- the re-entry with 2 removed \
     never happened, which is what a backjump through the assignment means"
    (List.length (List.filter (function Search.Assign _ -> true | _ -> false) cs))
    1;
  check "M7-T12 (d): the assignment was discharged by the BACKJUMP arm, not by a clause"
    (r.r_stats.Search.assign_backjumps >= 1);
  check "M7-T12 (d): the node/decision identity still holds across the backjump"
    (r.r_stats.Search.nodes
    = (2 * r.r_stats.Search.decisions)
      + 1 - r.r_stats.Search.skipped
      - (3 * r.r_stats.Search.assigns));
  expect_accepted ~title:"M7-T12 (d): the refutation verifies" ~dir ~opb ~pbp;
  cleanup dir [ opb; pbp ]

(* ===================================================== M7-T25: element conflicts learn *)

(* D-0101. test/models/element_learn_hole_sat.fzn and element_learn_prunes_sat.fzn, inline.
   Until M7-T25 an element conflict carried [Reason.none] at every depth (D-0091), so
   [Learn.at_conflict] saw an empty cut and returned [None]. Domains are 1..4 (D-0028). *)
let el_hole_src =
  "var 1..4: i;\n\
   var 1..3: c;\n\
   var 1..4: y;\n\
   var 1..3: z;\n\
   constraint int_ne(c, y);\n\
   constraint int_eq(i, y);\n\
   constraint array_int_element(i, [1,2,3,1], c);\n\
   constraint int_lin_le([1,-1],[z,y],0);\n\
   solve :: int_search([y,z], input_order, indomain_median, complete) satisfy;\n"

let el_prunes_src =
  "var 1..4: x0;\n\
   var 1..4: x1;\n\
   var 1..4: x2;\n\
   var 1..4: x3;\n\
   constraint array_int_element(x3,[1,1,2,1],x0);\n\
   constraint array_int_element(x3,[1,3,2,4],x0);\n\
   constraint array_int_element(x1,[3,4,3,4],x2);\n\
   constraint int_ne(x2,x3);\n\
   constraint int_ne(x0,x1);\n\
   constraint int_ne(x0,x3);\n\
   constraint int_ne(x2,x3);\n\
   solve :: int_search([x2,x0,x3,x1], largest, indomain_min, complete) satisfy;\n"

(* (a) The conflict itself, driven by hand: decide y = 2 at level 1. int_ne punches c <> 2
   (tail y = 2), int_eq fixes i = 2, and element finds no position. The conflict must be
   element's -- the only [deriving_ahead] conflict in this model -- carry facts, and
   [Learn.at_conflict] must return [Some]. *)
let test_m7t25_element_conflict_learns () =
  let c = Compile.compile (F.Builder.of_string ~file:"test" el_hole_src) in
  let store = c.Compile.store and engine = c.Compile.engine in
  let path = Filename.temp_file "baguette_m7t25" ".pbp" in
  let oc = open_out path in
  Encoding.start_proof c.Compile.encoding (Writer.create oc);
  let root = Engine.propagate engine store in
  check "M7-T25 a: the root is a fixpoint" (root = Engine.Fixpoint);
  let y = Option.get (Store.var_named store "y") in
  (* One decision per level, as [Search.branch] makes them: a 1UIP cut needs a single
     decision at the conflict level to stop at. *)
  let decide f lit =
    Store.new_level store;
    ignore
      (f (Reason.because ~concludes:None Reason.none (Explanation.decision lit))
        : Store.outcome)
  in
  decide (Store.set_lo store y 2) (Lit.ge "y" 2);
  check "M7-T25 a: y >= 2 at level 1 is a fixpoint"
    (Engine.propagate engine store = Engine.Fixpoint);
  decide (Store.set_hi store y 2) (Lit.negate (Lit.ge "y" 3));
  (match Engine.propagate engine store with
  | Engine.Fixpoint -> check "M7-T25 a: deciding y = 2 reaches a conflict" false
  | Engine.Conflict cf ->
      check "M7-T25 a: the conflict is made under deriving_ahead (element's)"
        cf.Store.c_ahead;
      check "M7-T25 a: and it carries facts (D-0091: it used to be Reason.none)"
        (Reason.lits cf.Store.c_reason <> []);
      check "M7-T25 a: the facts include the hole's REMOVER's, y >= 2 (D-0075)"
        (List.mem (Lit.ge "y" 2) (Reason.lits cf.Store.c_reason));
      check "M7-T25 a: the reason and the justification agree (D-0026)"
        (Store.For_tests.agreement_holds store
           (Reason.because ~concludes:None
              (Reason.facts cf.Store.c_reason)
              cf.Store.c_why));
      let l =
        Learn.at_conflict store cf ~scope_of:(Engine.scope engine)
          ~decl:(Learned.decl_of_encoding c.Compile.encoding)
      in
      check "M7-T25 a: Learn.at_conflict returns Some on an element conflict"
        (Option.is_some l));
  close_out oc;
  try Sys.remove path with _ -> ()

(* D-0305 (M11-complexity-T20): the stop is asked in two places D-0299 measured and
   left. The same conflict as (a), with [Deadline.poll] armed to ask at every unit and to
   record WHO asked (the call stack of each ask, read by function name; the suites are
   built with debug information). An ask must come from [Engine.row_of] once a row is
   built and from the closure's walk through the [scope_of] [Learn.at_conflict] hands
   it; and when the stop says yes at the first ask of [Engine.row_of], [Deadline.Stop]
   leaves it, the poll disarmed (D-0299's one-shot). That a run stopped there ends with an accepted proof is test_endtoend.ml's
   sweep of every ask (D-0299), which meets these asks too. *)
let test_d0305_stop_asked () =
  let module Deadline = Baguette_proof.Deadline in
  let c = Compile.compile (F.Builder.of_string ~file:"test" el_hole_src) in
  let store = c.Compile.store and engine = c.Compile.engine in
  let path = Filename.temp_file "baguette_d0305" ".pbp" in
  let oc = open_out path in
  Encoding.start_proof c.Compile.encoding (Writer.create oc);
  let stacks = ref [] in
  let saved_every = !Deadline.poll_every in
  let arm answer =
    Deadline.poll_every := 0;
    Deadline.poll_left := 0;
    Deadline.poll_armed :=
      Some
        (fun () ->
          stacks := Printexc.raw_backtrace_to_string (Printexc.get_callstack 8) :: !stacks;
          answer)
  in
  let disarm () =
    Deadline.poll_armed := None;
    Deadline.poll_every := saved_every;
    Deadline.poll_left := saved_every
  in
  let contains s sub =
    let n = String.length s and m = String.length sub in
    let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
    go 0
  in
  let asked_from name = List.exists (fun s -> contains s name) !stacks in
  Fun.protect ~finally:disarm (fun () ->
      arm false;
      ignore (Engine.propagate engine store);
      let y = Option.get (Store.var_named store "y") in
      let decide f lit =
        Store.new_level store;
        ignore
          (f (Reason.because ~concludes:None Reason.none (Explanation.decision lit))
            : Store.outcome)
      in
      decide (Store.set_lo store y 2) (Lit.ge "y" 2);
      ignore (Engine.propagate engine store);
      decide (Store.set_hi store y 2) (Lit.negate (Lit.ge "y" 3));
      (match Engine.propagate engine store with
      | Engine.Fixpoint -> check "D-0305: deciding y = 2 reaches a conflict" false
      | Engine.Conflict cf ->
          stacks := [];
          let l =
            Learn.at_conflict store cf ~scope_of:(Engine.scope engine)
              ~decl:(Learned.decl_of_encoding c.Compile.encoding)
          in
          check "D-0305: the conflict is learned from with the poll armed"
            (Option.is_some l);
          check
            "D-0305: the stop is asked inside the closure's walk (Learn.at_conflict's \
             scope_of)"
            (asked_from "polled_scope_of"));
      stacks := [];
      let ids = List.init (Engine.n_instances engine) Fun.id in
      let with_row =
        List.filter (fun i -> Option.is_some (Engine.row_of engine store i)) ids
      in
      check "D-0305: an instance of the model exposes a row" (with_row <> []);
      check "D-0305: the stop is asked once a row is built (Engine.row_of)"
        (asked_from "Engine.row_of");
      arm true;
      let stopped =
        match Engine.row_of engine store (List.hd with_row) with
        | _ -> false
        | exception Deadline.Stop -> true
      in
      check "D-0305: a stop that says yes there leaves Engine.row_of as Deadline.Stop"
        stopped;
      check "D-0305: and the poll that raised is disarmed (one-shot, D-0299)"
        (Option.is_none !Deadline.poll_armed));
  close_out oc;
  try Sys.remove path with _ -> ()

(* (b) The learned clauses are on the page as `rup` lines and the proof VERIFIES, on SAT
   models (D-0053: over a contradictory database a rup proves nothing). *)
let test_m7t25_learned_verifies () =
  List.iter
    (fun (title, src, min_learned) ->
      let r, dir, opb, pbp = run ~annotated:true src in
      check (title ^ ": SAT") (r.r_outcome <> Search.Unsat);
      check
        (Printf.sprintf "%s: learned %d >= %d" title r.r_stats.Search.n_learned
           min_learned)
        (r.r_stats.Search.n_learned >= min_learned);
      expect_accepted ~title ~dir ~opb ~pbp;
      cleanup dir [ opb; pbp ])
    [ ("M7-T25 b hole", el_hole_src, 1); ("M7-T25 b prunes", el_prunes_src, 1) ];
  let r, dir, opb, pbp = run ~annotated:true el_prunes_src in
  check "M7-T25 b prunes: the learned constraint moves a bound later"
    (r.r_stats.Search.n_global_prunes + r.r_stats.Search.n_clause_prunes > 0);
  cleanup dir [ opb; pbp ]

(* (c) THE BREAK: drop the result hole's remover's facts from the conflict's reason. The
   conflict line then claims "i = 2 is impossible" outright, which the derivation ahead of
   it does not support, and 3.0.2 refuses it in its own words. *)
let test_m7t25_break_hole_facts () =
  Baguette_core.Element.For_tests.break_hole_facts := true;
  let r, dir, opb, pbp =
    Fun.protect
      ~finally:(fun () -> Baguette_core.Element.For_tests.break_hole_facts := false)
      (fun () -> run ~annotated:true el_hole_src)
  in
  ignore r;
  (match veripb ~dir ~opb ~pbp with
  | Some (false, out) ->
      check "M7-T25 c BREAK: the rejection is a judgement (\"Checking error at\")"
        (contains ~needle:"Checking error at" out)
  | _ -> ());
  expect_rejected ~title:"M7-T25 c BREAK (no remover facts)" ~dir ~opb ~pbp;
  cleanup dir [ opb; pbp ]

(* M19-config-T6 (D-0241), the break: every node between the root and the conflict level
   dropped without asking whether the kept literals re-derive it. The clause then claims
   more than the trail supports, and the checker must refuse the line, in its RUP wording.
   On median_sat_src under its median order, a SATISFIABLE scene (D-0066: on an UNSAT one,
   backjump_src, the checker accepted this break, so that scene could not carry it). *)
let test_minimisation_break () =
  let log = ref [] in
  let ok, d0, o0, p0 =
    with_minimisation Learn.Min_rec (fun () ->
        run ~order:(median_order log) median_sat_src)
  in
  expect_accepted ~title:"T6 median_sat rec" ~dir:d0 ~opb:o0 ~pbp:p0;
  cleanup d0 [ o0; p0 ];
  let log = ref [] in
  let r, dir, opb, pbp =
    with_minimisation Learn.Min_break_unchecked (fun () ->
        run ~order:(median_order log) median_sat_src)
  in
  check "T6 BREAK: the scene still learns under the break" (learned_lits r > 0);
  check "T6 BREAK: and the answer is the same, so the defect is in the artefact"
    (r.r_outcome = ok.r_outcome);
  expect_rejected ~title:"T6 BREAK: unchecked removal of lower-level literals" ~dir ~opb
    ~pbp;
  cleanup dir [ opb; pbp ]

(* D-0315: [Reduce]'s postcondition in fewer reads. The two halves are compared with the
   references they replace ([conflicting_invariant_reference], seven reads of the reduced
   row, and [keeps_multiples_reference], a table of it) on random rows, pivots and
   falsified sets, on the outcome [round_to_one] gives and on that outcome DAMAGED (a
   coefficient moved, a term dropped, the divisor changed, the reduced row put out of
   order, the unreduced row in its place), so that both answers are reached and the walk's refusal of an unsorted row is
   exercised. Overflow included: the references raise where their sums pass the cap, and
   the new forms must raise in the same cases. *)
let test_d0315_reduce_postcondition () =
  print_endline "\n-- D-0315: Reduce's postcondition equals its references";
  let rng = Random.State.make [| 315 |] in
  let names = [| "a"; "b"; "c"; "d"; "e" |] in
  let bad_inv = ref 0 and bad_keep = ref 0 in
  let inv_true = ref 0
  and inv_false = ref 0
  and keep_true = ref 0
  and keep_false = ref 0 in
  let raised = ref 0 and unsorted = ref 0 in
  let run f = try Ok (f ()) with Checked.Overflow m -> Error m in
  for _ = 1 to 6000 do
    let big = Random.State.int rng 25 = 0 in
    let n = 1 + Random.State.int rng 8 in
    let raw =
      List.init n (fun _ ->
          let c =
            if big then (1 lsl 61) + Random.State.int rng 1000
            else 1 + Random.State.int rng 6
          in
          let l = Lit.ge names.(Random.State.int rng 5) (Random.State.int rng 3) in
          (c, if Random.State.bool rng then l else Lit.negate l))
    in
    match Learned.make raw (Random.State.int rng 12) with
    | exception Checked.Overflow _ -> ()
    | row
      when Learned.terms row = []
           || List.exists
                (fun (tm : Learned.term) -> tm.Learned.coeff < 1)
                (Learned.terms row) ->
        ()
    | row -> (
        let terms = Learned.terms row in
        let pivot =
          (List.nth terms (Random.State.int rng (List.length terms))).Learned.lit
        in
        let fals = Hashtbl.create 8 in
        let falsified (l : Lit.t) =
          match Hashtbl.find_opt fals l with
          | Some x -> x
          | None ->
              let x = Random.State.int rng 3 = 0 && not (Lit.equal l pivot) in
              Hashtbl.add fals l x;
              x
        in
        List.iter (fun (tm : Learned.term) -> ignore (falsified tm.Learned.lit)) terms;
        let v = { Reduce.row; pivot; falsified } in
        match run (fun () -> Reduce.round_to_one.Reduce.reduce v) with
        | Error _ | Ok None -> ()
        | Ok (Some o) ->
            let damaged =
              let rt = Learned.terms o.Reduce.reduced
              and d = Learned.degree o.Reduce.reduced in
              let with_terms ts =
                { o with Reduce.reduced = { Learned.terms = ts; degree = d } }
              in
              [
                o;
                { o with Reduce.divisor = o.Reduce.divisor + 1 };
                { o with Reduce.reduced = { Learned.terms = rt; degree = d + 1 } };
                with_terms (match rt with [] -> [] | _ :: rest -> rest);
                with_terms
                  (List.mapi
                     (fun i (tm : Learned.term) ->
                       if i = 0 then { tm with Learned.coeff = tm.Learned.coeff + 1 }
                       else tm)
                     rt);
                with_terms (List.rev rt);
                (* the row itself in the reduced row's place: with large coefficients its
                   slack passes the cap, which is the raising case *)
                { o with Reduce.reduced = row };
              ]
            in
            List.iteri
              (fun i o ->
                if i = 5 && List.length (Learned.terms o.Reduce.reduced) > 1 then
                  incr unsorted;
                let a = run (fun () -> Reduce.conflicting_invariant v o)
                and b = run (fun () -> Reduce.conflicting_invariant_reference v o) in
                if a <> b then incr bad_inv;
                (match b with
                | Ok true -> incr inv_true
                | Ok false -> incr inv_false
                | Error _ -> incr raised);
                let a = Reduce.keeps_multiples v o
                and b = Reduce.keeps_multiples_reference v o in
                if a <> b then incr bad_keep;
                if b then incr keep_true else incr keep_false)
              damaged)
  done;
  check_eq "D-0315: conflicting_invariant agrees with its reference, overflow included"
    !bad_inv 0;
  check_eq "D-0315: keeps_multiples agrees with its reference, unsorted rows included"
    !bad_keep 0;
  check
    (Printf.sprintf
       "D-0315: the invariant is reached true (%d), false (%d) and raising (%d)" !inv_true
       !inv_false !raised)
    (!inv_true > 0 && !inv_false > 0 && !raised > 0);
  check "D-0315: keeps_multiples is reached true and false, and on rows out of order"
    (!keep_true > 0 && !keep_false > 0 && !unsorted > 0)

(* D-0315: the gate, the budget and the slack of PB conflict analysis.

   Two scenes. [hamming_src] is test/models/pb_parity_hamming8_unsat.fzn, the codes-cp
   question at its smallest: parity checks written as sums, which PB analysis adds and
   divides, 19 nodes with it and 29 without. [pigeon_src] is five pigeons in four holes by
   [int_ne], a propagator with no PB row: every analysis falls back.

   The settings are refs read at each call ([Pb.gate_setting] and the two others), set
   here around a run and put back. *)
let hamming_src =
  "var 0..1: x1;\n\
   var 0..1: x2;\n\
   var 0..1: x3;\n\
   var 0..1: x4;\n\
   var 0..1: x5;\n\
   var 0..1: x6;\n\
   var 0..1: x7;\n\
   var 0..1: x8;\n\
   var 0..2: y1;\n\
   var 0..2: y2;\n\
   var 0..2: y3;\n\
   var 0..2: y4;\n\
   constraint int_lin_eq([1,1,1,1,-2],[x1,x2,x3,x4,y1],0);\n\
   constraint int_lin_eq([1,1,1,1,-2],[x3,x4,x5,x6,y2],0);\n\
   constraint int_lin_eq([1,1,1,1,-2],[x5,x6,x7,x8,y3],0);\n\
   constraint int_lin_eq([1,1,1,1,-2],[x1,x3,x5,x7,y4],0);\n\
   constraint int_lin_le([-1,-1,-1,-1,-1,-1,-1,-1],[x1,x2,x3,x4,x5,x6,x7,x8],-1);\n\
   constraint int_lin_le([1,1,1,1,1,1,1,1],[x1,x2,x3,x4,x5,x6,x7,x8],3);\n\
   solve satisfy;\n"

let pigeon_src =
  let v = [ "a"; "b"; "c"; "d"; "e" ] in
  String.concat ""
    (List.map (fun x -> Printf.sprintf "var 1..4: %s;\n" x) v
    @ List.concat
        (List.mapi
           (fun i x ->
             List.filteri (fun j _ -> j > i) v
             |> List.map (fun y -> Printf.sprintf "constraint int_ne(%s, %s);\n" x y))
           v)
    @ [ "solve satisfy;\n" ])

let with_pb ?(gate = Pb.Always) ?(budget = 0) ?(slack = false) f =
  let g = !Pb.gate_setting and b = !Pb.budget_setting and s = !Pb.true_slack_setting in
  Pb.gate_setting := gate;
  Pb.budget_setting := budget;
  Pb.true_slack_setting := slack;
  Fun.protect
    ~finally:(fun () ->
      Pb.gate_setting := g;
      Pb.budget_setting := b;
      Pb.true_slack_setting := s)
    f

let pb_fallbacks_of_kind f =
  Baguette_core.Counters.c.Baguette_core.Counters.pb_diag.Baguette_core.Counters.pd_fb.(Pb
                                                                                        .fallback_index
                                                                                          f)

let test_d0315_gate_budget_slack () =
  print_endline "\n-- D-0315: the gate, the budget and the slack of PB conflict analysis";
  let global ~after ~cap ~down =
    Pb.Backoff
      { per_instance = false; after; cap; down; any_row = false; all_conflicts = true }
  in
  (* 1. Where the analysis learns a row at every conflict, the gate changes nothing: the
     same proof, byte for byte. And the analysis is what makes the scene short. *)
  let a, d1, o1, p1 = with_pb (fun () -> run hamming_src) in
  let g, d2, o2, p2 =
    with_pb ~gate:(global ~after:4 ~cap:64 ~down:1) (fun () -> run hamming_src)
  in
  let off, d3, o3, p3 = with_pb (fun () -> run ~config:Search.no_pb hamming_src) in
  check "gate: every conflict of the parity scene learns a PB row"
    (a.r_stats.Search.n_pb_learned > 0 && a.r_stats.Search.n_pb_fallback = 0);
  check "gate: on the parity scene the gated run writes the same proof"
    (String.equal a.r_proof g.r_proof);
  check "gate: ...and PB analysis is what the scene needs (fewer nodes than without it)"
    (a.r_stats.Search.nodes < off.r_stats.Search.nodes);
  expect_accepted ~title:"gate: the parity scene, gated" ~dir:d2 ~opb:o2 ~pbp:p2;
  (* 2. Where every analysis falls back, the gate skips most conflicts and never all of
     them, and since a skipped analysis and one that fell back leave the same search, the
     proof is the same. *)
  let n, d4, o4, p4 = with_pb (fun () -> run pigeon_src) in
  Baguette_core.Counters.reset ();
  let s, d5, o5, p5 =
    with_pb ~gate:(global ~after:2 ~cap:4 ~down:1) (fun () -> run pigeon_src)
  in
  let gated = pb_fallbacks_of_kind Pb.Gated in
  let tried = s.r_stats.Search.n_pb_attempts in
  check "gate: the pigeon scene has conflicts enough, and none learns a row"
    (tried >= 10 && s.r_stats.Search.n_pb_learned = 0);
  check
    (Printf.sprintf "gate: most conflicts are skipped (%d of %d)" gated tried)
    (2 * gated > tried);
  check "gate: ...and never all: at least one in five is analysed (the floor, cap = 4)"
    (5 * (tried - gated) >= tried);
  check "gate: a skipped analysis leaves the proof a fallback leaves"
    (String.equal n.r_proof s.r_proof);
  check "gate: the skip is recorded as a fallback with its reason"
    (List.exists
       (contains ~needle:"the gate skipped")
       (Search.stats_pb_fallbacks s.r_stats));
  expect_accepted ~title:"gate: the pigeon scene, gated" ~dir:d5 ~opb:o5 ~pbp:p5;
  (* 2b. That was the count over ALL conflicts. By default a conflict whose constraint has
     no row is left out: it falls back at once and for nothing, so there is nothing to
     save by skipping it, and it says nothing about the analyses that do read a row. On
     the pigeon scene no conflict reads one, and nothing is skipped. *)
  Baguette_core.Counters.reset ();
  let u, d10, o10, p10 =
    with_pb
      ~gate:
        (Pb.Backoff
           {
             per_instance = false;
             after = 2;
             cap = 4;
             down = 1;
             any_row = false;
             all_conflicts = false;
           })
      (fun () -> run pigeon_src)
  in
  check_eq "gate: by default a conflict on a constraint without a row is not skipped"
    (pb_fallbacks_of_kind Pb.Gated)
    0;
  check "gate: ...and the proof is the same" (String.equal n.r_proof u.r_proof);
  cleanup d10 [ o10; p10 ];
  (* 3. The leak: [down] decides the share of rows learned below which the gate closes.
     On the parity scene a count that is never taken down ([after] = 0 would skip from the
     first conflict) still analyses, because rows are learned. *)
  let z, d6, o6, p6 =
    with_pb ~gate:(global ~after:1 ~cap:64 ~down:3) (fun () -> run hamming_src)
  in
  check "gate: a threshold of one row in four keeps every analysis of the parity scene"
    (String.equal a.r_proof z.r_proof);
  (* 4. The budget. A row of the parity scene has 5 to 12 terms: under a budget of 3 no
     analysis is done and the search is the clause path's, under a wide one nothing
     changes. *)
  Baguette_core.Counters.reset ();
  let b, d7, o7, p7 = with_pb ~budget:3 (fun () -> run hamming_src) in
  check "budget: under 3 terms no row is learned"
    (b.r_stats.Search.n_pb_learned = 0 && b.r_stats.Search.n_pb_attempts > 0);
  check "budget: ...every analysis says so"
    (pb_fallbacks_of_kind (Pb.Over_budget 0) = b.r_stats.Search.n_pb_attempts);
  check_eq "budget: ...and the search is the one without PB analysis"
    b.r_stats.Search.nodes off.r_stats.Search.nodes;
  expect_accepted ~title:"budget: the parity scene under 3 terms" ~dir:d7 ~opb:o7 ~pbp:p7;
  let w, d8, o8, p8 = with_pb ~budget:100000 (fun () -> run hamming_src) in
  check "budget: a wide budget changes nothing" (String.equal a.r_proof w.r_proof);
  (* 5. The slack that counts the literals that are not falsified. Rows are still learned
     and the checker accepts every one. *)
  let t, d9, o9, p9 = with_pb ~slack:true (fun () -> run hamming_src) in
  check "slack: rows are learned under BAGUETTE_PB_SLACK=true"
    (t.r_stats.Search.n_pb_learned > 0);
  check "slack: the answer is the same" (t.r_outcome = a.r_outcome);
  expect_accepted ~title:"slack: the parity scene, true slack" ~dir:d9 ~opb:o9 ~pbp:p9;
  (* 5b. The setting `auto` (the gate at three in four with its budget of 2 000 terms). On
     the parity scene it is `always`, byte for byte: every analysis gives a row saying more
     than a clause and reads a few dozen terms. *)
  let au, d11, o11, p11 =
    with_pb ~gate:Pb.auto_gate ~budget:Pb.auto_budget (fun () -> run hamming_src)
  in
  check "auto: the parity scene's proof is the one written with every conflict analysed"
    (String.equal a.r_proof au.r_proof);
  check "auto: `auto` is the text of that gate, and its budget is 2 000 terms"
    (Pb.gate_of_string "auto" = Some Pb.auto_gate && Pb.auto_budget = 2000);
  cleanup d11 [ o11; p11 ];
  (* 6. The settings' text. *)
  check "gate: the setting's text is read"
    (Pb.gate_of_string "global:3:16:2:all" = Some (global ~after:3 ~cap:16 ~down:2)
    && Pb.gate_of_string "always" = Some Pb.Always
    && Pb.gate_of_string "inst"
       = Some
           (Pb.Backoff
              {
                per_instance = true;
                after = 4;
                cap = 64;
                down = 0;
                any_row = false;
                all_conflicts = false;
              })
    && Pb.gate_of_string "global:4:64:3:all:any"
       = Some
           (Pb.Backoff
              {
                per_instance = false;
                after = 4;
                cap = 64;
                down = 3;
                any_row = true;
                all_conflicts = true;
              })
    && Pb.gate_of_string "global:any:any" = None
    && Pb.gate_of_string "sometimes" = None
    && Pb.gate_of_string "global:x" = None
    && Pb.gate_of_string "global:1:0" = None);
  List.iter
    (fun (d, o, p) -> cleanup d [ o; p ])
    [
      (d1, o1, p1);
      (d2, o2, p2);
      (d3, o3, p3);
      (d4, o4, p4);
      (d5, o5, p5);
      (d6, o6, p6);
      (d7, o7, p7);
      (d8, o8, p8);
      (d9, o9, p9);
    ]

(* D-0315: the ladder lift's multipliers by prefix sums ([Ladder.lift_multipliers]) against
   the per-rung table they replace ([Ladder.lift_multipliers_reference]), on random rows
   over one wide variable and two others: both pivot polarities, falsified terms, terms on
   the wrong side of the pivot, and ladders with rungs MISSING (the declared ends, and
   holes in the middle, where a term whose chain crosses the gap is not lifted). *)
let test_d0315_lift_multipliers () =
  print_endline "\n-- D-0315: Ladder.lift's multipliers equal the per-rung table's";
  let module Ladder = Baguette_core.Ladder in
  let rng = Random.State.make [| 3150 |] in
  let bad = ref 0 and empty = ref 0 and full = ref 0 and gapped = ref 0 in
  for _ = 1 to 4000 do
    let width = 2 + Random.State.int rng 14 in
    let k = 1 + Random.State.int rng width in
    let positive = Random.State.bool rng in
    let pivot = if positive then Lit.ge "x" k else Lit.negate (Lit.ge "x" k) in
    let raw =
      List.concat
        (List.init width (fun i ->
             let v = i + 1 in
             List.filter_map
               (fun pos ->
                 if Random.State.int rng 3 = 0 then None
                 else
                   let l = Lit.ge "x" v in
                   Some (1 + Random.State.int rng 5, if pos then l else Lit.negate l))
               [ true; false ]))
      @ [ (2, Lit.ge "y" 1); (3, Lit.negate (Lit.ge "z" 2)) ]
    in
    let row = Learned.make raw 1 in
    let fals = Hashtbl.create 8 in
    let falsified (l : Lit.t) =
      match Hashtbl.find_opt fals l with
      | Some b -> b
      | None ->
          let b = Random.State.int rng 4 = 0 in
          Hashtbl.add fals l b;
          b
    in
    (* The ladder row at [w] links rung [w] to rung [w + 1]: none at the last rung, and
       sometimes none somewhere inside. *)
    let gap = if Random.State.int rng 3 = 0 then 1 + Random.State.int rng width else 0 in
    let ladder_id name w =
      if String.equal name "x" && w >= 1 && w < width && w <> gap then Some (1000 + w)
      else None
    in
    let a =
      Ladder.lift_multipliers ~row ~pivot ~falsified ~ladder_id ~name:"x" ~k ~positive
    and b =
      Ladder.lift_multipliers_reference ~row ~pivot ~falsified ~ladder_id ~name:"x" ~k
        ~positive
    in
    if a <> b then incr bad;
    if b = [] then incr empty else incr full;
    if gap <> 0 && b <> [] then incr gapped
  done;
  check_eq "D-0315: the prefix sums give the table's list" !bad 0;
  check
    (Printf.sprintf
       "D-0315: lifts that apply (%d), that do not (%d), and over a ladder with a gap \
        (%d)"
       !full !empty !gapped)
    (!full > 0 && !empty > 0 && !gapped > 0)

(* ------------------------------------------- D-0321: cumulative's row, end to end

   [Cumulative.pb_row] hands PB conflict analysis the capacity row of a push or of an
   overload, cleared of the tasks it does not lean on (lib/core/prop/cumulative.ml, "the
   row of a push"). Two models, both refuted under search with the model's own order.

   [cumul_src] is five unit tasks of duration 2 over four time points at capacity 2: ten
   units of work for eight units of room, and nothing but the cumulative. Every conflict
   is the cumulative's. The entailment oracle runs on every learned row against the
   antecedents the analysis reports, which for a cleared row are the capacity row and the
   ladder rungs of the clearing, so a wrong premise list or a wrong clearing shows here.

   [cumul_two_src] is test/models/cumulative_pb_row_unsat.fzn: a point overloaded by two
   units at once, whose learned rows have a degree above 1 and coefficients below it. *)
let cumul_src =
  "predicate baguette_cumulative(array [int] of var int: s,array [int] of int: d,array \
   [int] of int: r,int: b);\n\
   var 0..2: sa;\n\
   var 0..2: sb;\n\
   var 0..2: sc;\n\
   var 0..2: sd;\n\
   var 0..2: se;\n\
   constraint baguette_cumulative([sa,sb,sc,sd,se],[2,2,2,2,2],[1,1,1,1,1],2);\n\
   solve :: int_search([sa,sb,sc,sd,se], input_order, indomain_min, complete) satisfy;\n"

let cumul_two_src =
  "predicate baguette_cumulative(array [int] of var int: s,array [int] of int: d,array \
   [int] of int: r,int: b);\n\
   var 0..2: u1;\n\
   var 0..2: u2;\n\
   var 0..2: u3;\n\
   var 0..2: u4;\n\
   var 0..2: u5;\n\
   var 0..2: w;\n\
   var 0..2: z;\n\
   constraint baguette_cumulative([u1,u2,u3,u4,u5],[2,2,2,2,2],[1,1,1,1,1],3);\n\
   constraint int_lin_eq([1,-1],[u1,w],0);\n\
   constraint int_lin_eq([1,-1],[u2,w],0);\n\
   constraint int_lin_eq([1,-1],[u3,z],0);\n\
   constraint int_lin_eq([1,-1],[u4,z],0);\n\
   constraint int_lin_eq([1,-1],[u5,z],0);\n\
   constraint int_lin_le([1,-1],[z,w],0);\n\
   constraint int_lin_ne([1,1],[w,z],2);\n\
   solve :: int_search([w,z], input_order, indomain_min, complete) satisfy;\n"

let test_d0321_cumulative_rows () =
  print_endline "\n-- D-0321: cumulative hands its capacity row to PB conflict analysis";
  let module Cumulative = Baguette_core.Cumulative in
  let no_cumulative_fallback r =
    not
      (List.exists
         (fun f -> contains ~needle:"cumulative" f)
         (Search.stats_pb_fallbacks r.r_stats))
  in
  (* The settings are made here, so the test says the same whatever the defaults are: the
     row, and the time-table alone (the energy rules of D-0322, the default since its
     section 6, refute these models with other conflicts). *)
  let default = !Cumulative.row_setting in
  let default_level = !Baguette_core.Cumulative_energy.level in
  Baguette_core.Cumulative_energy.level := Baguette_core.Cumulative_energy.Timetable;
  Cumulative.row_setting := Cumulative.Cleared;
  (* The oracle below reads the premises of the cleared rows. *)
  Pb.report_derived_premises := true;
  let r, dir, opb, pbp = run ~annotated:true cumul_src in
  let rows = Search.stats_pb_rows r.r_stats in
  check "D-0321: the five-task model is refuted" (r.r_outcome = Search.Unsat);
  check
    (Printf.sprintf "D-0321: its conflicts are learned as rows (%d rows)"
       (List.length rows))
    (List.length rows >= 3);
  check "D-0321: no fallback names the cumulative as a family without a row"
    (no_cumulative_fallback r);
  List.iteri (fun i t -> oracle_entails ~title:(Printf.sprintf "D-0321: row %d" i) t) rows;
  expect_accepted ~title:"D-0321: the five-task model" ~dir ~opb ~pbp;
  cleanup dir [ opb; pbp ];
  (* The two measurement arms, on the same model: the bare capacity row counts every
     task the conflict does not lean on twice in its slack and is not conflicting, and
     with no row every analysis stops at the cumulative. *)
  let learned_under setting =
    Cumulative.row_setting := setting;
    let r, dir, opb, pbp = run ~annotated:true cumul_src in
    Cumulative.row_setting := Cumulative.Cleared;
    expect_accepted ~title:"D-0321: the same model under a measurement arm" ~dir ~opb ~pbp;
    cleanup dir [ opb; pbp ];
    (List.length (Search.stats_pb_rows r.r_stats), r)
  in
  let raw, _ = learned_under Cumulative.Raw in
  let off, r_off = learned_under Cumulative.No_row in
  check
    (Printf.sprintf
       "D-0321: the bare capacity row learns fewer rows than the cleared one (%d < %d)"
       raw (List.length rows))
    (raw < List.length rows);
  check "D-0321: with no row, nothing is learned as a row and the fallback says why"
    (off = 0 && not (no_cumulative_fallback r_off));
  (* The overload by two units. *)
  let r, dir, opb, pbp = run ~annotated:true cumul_two_src in
  let rows = Search.stats_pb_rows r.r_stats in
  let above_clause =
    List.filter
      (fun t ->
        let d = Learned.degree t.Pb.row in
        d > 1
        && List.exists
             (fun (tm : Learned.term) -> tm.Learned.coeff < d)
             (Learned.terms t.Pb.row))
      rows
  in
  check "D-0321: the two-unit overload is refuted" (r.r_outcome = Search.Unsat);
  check
    (Printf.sprintf
       "D-0321: it learns rows of degree above 1 with a coefficient below the degree (%d \
        of %d)"
       (List.length above_clause) (List.length rows))
    (above_clause <> []);
  expect_accepted ~title:"D-0321: the two-unit overload" ~dir ~opb ~pbp;
  cleanup dir [ opb; pbp ];
  Pb.report_derived_premises := false;
  Baguette_core.Cumulative_energy.level := default_level;
  Cumulative.row_setting := default

(* D-0325: [Learn.to_intervals] restates a learned clause over interval literals under
   BAGUETTE_HOLE_FACTS=intervals, and is the identity under every other setting. A run of
   value literals of one variable becomes [x_in_a_b] at its members' highest level; the two
   opposite order literals of one variable become the window [~x_in_a_b]; a lone value
   literal and a variable with one bound stay as they are. *)
let test_d0325_to_intervals () =
  let saved = !Reason.hole_mode in
  (* every variable citable, as a store built without an encoding has it (an earlier
     test's [Justify.create] left its own encoding's test in place) *)
  Reason.set_hole_citable (fun _ -> true);
  let clause =
    [
      (Lit.eq "x" 3, 2);
      (Lit.negate (Lit.ge "y" 4), 5);
      (Lit.eq "x" 4, 3);
      (Lit.ge "y" 8, 1);
      (Lit.eq "x" 5, 1);
      (Lit.eq "x" 9, 4);
      (Lit.ge "z" 2, 6);
    ]
  in
  Reason.hole_mode := Reason.Hole_values;
  check "D-0325: to_intervals is the identity under values"
    (Learn.to_intervals clause = clause);
  Reason.hole_mode := Reason.Hole_intervals;
  let got = Learn.to_intervals clause in
  Reason.hole_mode := saved;
  let want =
    [
      (Lit.within "x" 3 5, 3);
      (Lit.negate (Lit.within "y" 4 7), 5);
      (Lit.eq "x" 9, 4);
      (Lit.ge "z" 2, 6);
    ]
  in
  check "D-0325: a run, a window, a lone value and a lone bound, in first-member order"
    (List.length got = List.length want
    && List.for_all2 (fun (a, la) (b, lb) -> Lit.equal a b && la = lb) got want);
  check "D-0325: the run literal renders as x_in_3_5"
    (Lit.to_string (Lit.within "x" 3 5) = "x_in_3_5")

let () =
  test_minimise_pure ();
  test_minimise_matches_reference ();
  test_asserting_level_matches_reference ();
  test_minimise_break_in_a_proof ();
  test_minimisation_rules ();
  test_minimisation_break ();
  test_d0354_bump_set ();
  test_i_s4_ordering ();
  test_i_s4_crossings_are_real ();
  test_node_count_decreases ();
  test_conversion_rate ();
  test_m2l10_coverage ();
  test_backjump_answers_the_same ();
  test_i_s3 ();
  test_determinism ();
  test_strictly_stronger ();
  test_slack_criterion ();
  test_fallback_rate ();
  test_proof_accepted ();
  test_overflow_raises ();
  test_oracle ();
  test_oracle_primitives ();
  test_pb_determinism ();
  test_settle_bridge_survives_the_filter ();
  test_empty_model_logs_its_solution ();
  test_m7t12_decision_sequence ();
  test_m7t12_clause_break ();
  test_m7t12_hole_tail_break ();
  test_m7t12_backjump_through_assignment ();
  test_m7t25_element_conflict_learns ();
  test_d0305_stop_asked ();
  test_m7t25_learned_verifies ();
  test_m7t25_break_hole_facts ();
  test_d0315_reduce_postcondition ();
  test_d0315_gate_budget_slack ();
  test_d0315_lift_multipliers ();
  test_d0321_cumulative_rows ();
  test_d0325_to_intervals ();
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "learning unit tests passed"
