(* Unit tests for lib/flatzinc/compile.ml: Model.t -> store / encoding / propagators.

   Four things are checked here, in rising order of how much they would cost if they
   were wrong:

   1. **Variable identity.** [Var.of_int i] must denote [Model.var m i]. Nothing
      downstream can detect a permutation -- the CLI re-checks the solution against the
      model using the *same* wrong indices, so a permuted answer passes its own
      independent check and is printed with a proof veripb accepts. It is therefore
      asserted directly, on a model whose variables have distinguishable names and
      distinguishable domains, so a permutation cannot hide behind symmetry.

   2. **Shape.** One propagator instance per model row (D-0011): a `<=` is one
      instance and one .opb row, an equality is two of each, and a disequality is one
      instance and *two* rows. That last one is the asymmetric case, and so the one a
      later reader is most likely to "correct" -- compile.ml's header says why the
      single instance cites neither of its rows. Counted through [Engine.n_instances]
      and [Encoding.For_tests.n_constraints].

   3. **Normalisation.** Constants folded into the right-hand side, repeated variables
      merged by summing coefficients, zero coefficients dropped -- checked both on
      [Compile.normalise_terms] directly and through what the resulting propagator
      actually prunes, since the second is what a wrong normalisation would corrupt.

   4. **Rejection.** SPEC 2.1 is normative: an unimplemented builtin must be named in
      an error, never silently ignored. Each rejection asserts on the *content* of the
      message, not merely that something was raised -- an error that does not name the
      builtin is not the error the spec asks for.

   And, because this project's rule is that a test which does not check the proof is
   half a test (CLAUDE.md), three models are run all the way: compiled here, solved by
   [Search.solve] writing a real .opb and .pbp, and handed to veripb. If veripb is
   missing the suite FAILS rather than skipping -- an unchecked proof is not a passing
   proof. The end-to-end models here are deliberately either SAT or root-refutable
   (refuted by bounds propagation with no decision active). That was originally because
   the branching UNSAT case did not verify at all -- D-0012/D-0014, both since
   overturned by D-0018/D-0021 -- and it stays that way now for a different reason: a
   model that needs a decision exercises the trace machinery rather than this file's
   translation, and test/models/ now holds five disequality models that do exercise it
   end to end. *)

module F = Baguette_flatzinc
module M = F.Model
module Compile = F.Compile
module Var = Baguette_core.Var
module Domain = Baguette_core.Domain
module Store = Baguette_core.Store
module Engine = Baguette_core.Engine
module Search = Baguette_core.Search
module Justify = Baguette_core.Justify
module Encoding = Baguette_proof.Encoding
module Writer = Baguette_proof.Writer
module Learned = Baguette_core.Learned
module Propagator = Baguette_core.Propagator
module Opb = Baguette_proof.Opb
module Lit = Baguette_proof.Lit

(* M1-T53: bound this binary's OCaml heap so a runaway test aborts itself,
   naming the cap, rather than relying on an outer `ulimit -v` a bare
   `dune runtest --root .` does not apply. See mem_guard.ml. *)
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

let fail name detail =
  incr failures;
  Printf.printf "FAIL %s\n       %s\n" name detail

let contains ~needle haystack =
  let n = String.length needle and h = String.length haystack in
  if n = 0 then true
  else
    let found = ref false in
    for i = 0 to h - n do
      if (not !found) && String.equal (String.sub haystack i n) needle then found := true
    done;
    !found

let build src = F.Builder.of_string ~file:"test" src

(* --------------------------------------------------------------- 1. identity *)

let identity_model =
  {|
var 1..3: alpha;
var bool: flag;
array[1..2] of var -4..7: row;
var 0..0: fixed;
constraint int_le(alpha, 3);
solve satisfy;
|}

let test_variable_identity () =
  let m = build identity_model in
  let c = Compile.compile m in
  check "identity: store has exactly the model's variables"
    (Store.n_vars c.Compile.store = M.nvars m);
  let names_agree = ref true and domains_agree = ref true in
  for i = 0 to M.nvars m - 1 do
    let v = M.var m i in
    let sv = Var.of_int i in
    if not (String.equal (Store.name c.Compile.store sv) v.M.v_name) then
      names_agree := false;
    let d = Store.get c.Compile.store sv in
    let lo, hi =
      match v.M.v_dom with
      | M.Dbool -> (0, 1)
      | M.Drange (l, u) -> (l, u)
      (* M7-T11: a set domain reaches the store as its HULL. The holes are taken out
         by the [Ne] instances D-0072 posts, not by the declared domain -- see
         lib/flatzinc/compile.ml's [Store.create] for why putting them in the domain
         directly produces a refutation veripb rejects. *)
      | M.Dset (n :: ns) -> (List.fold_left min n ns, List.fold_left max n ns)
      | M.Dset [] -> (min_int, max_int)
    in
    if Domain.lo d <> lo || Domain.hi d <> hi then domains_agree := false
  done;
  check "identity: Store.name (Var.of_int i) = (Model.var m i).v_name, for every i"
    !names_agree;
  check "identity: every store domain is the model's declared domain" !domains_agree;
  (* The names are also what the .opb declares, and in the same order (D-0010: the
     store's initial domains and the encoding's declared domains must agree). *)
  let encoded = Encoding.For_tests.vars c.Compile.encoding in
  let expected = List.init (M.nvars m) (fun i -> (M.var m i).M.v_name) in
  check "identity: the encoding declares the same names, in the same order"
    (List.equal String.equal encoded expected);
  List.iteri
    (fun i n ->
      let lo, hi = Encoding.domain c.Compile.encoding n in
      let d = Store.get c.Compile.store (Var.of_int i) in
      if Domain.lo d <> lo || Domain.hi d <> hi then
        fail "identity: encoding and store declared bounds agree (D-0010)"
          (Printf.sprintf "%s: store %d..%d, encoding %d..%d" n (Domain.lo d)
             (Domain.hi d) lo hi))
    encoded;
  check "identity: array elements keep their FlatZinc element names"
    (String.equal (Store.name c.Compile.store (Var.of_int 2)) "row[1]"
    && String.equal (Store.name c.Compile.store (Var.of_int 3)) "row[2]")

(* ------------------------------------------------------- 2. one instance per row *)

(* Two `var bool`s so that [declare_bool] contributes no order-consistency clauses of
   its own (there are none for a [0,1] domain), leaving [Encoding.For_tests.n_constraints] equal
   to the number of model rows posted. *)
let two_bools body =
  Printf.sprintf "var bool: b;\nvar bool: c;\n%s\nsolve satisfy;\n" body

let instances_and_rows src =
  let c = Compile.compile (build src) in
  ( Engine.n_instances c.Compile.engine,
    Encoding.For_tests.n_constraints c.Compile.encoding )

let test_instance_counts () =
  let n, rows = instances_and_rows (two_bools "constraint int_lin_le([1,1],[b,c],1);") in
  check "shape: int_lin_le is one instance" (n = 1);
  check "shape: int_lin_le is one .opb row" (rows = 1);
  let n, rows = instances_and_rows (two_bools "constraint int_lin_eq([1,1],[b,c],1);") in
  check "shape: int_lin_eq is two instances, one per row (D-0011)" (n = 2);
  check "shape: int_lin_eq is two .opb rows (<= and >=)" (rows = 2);
  let n, rows = instances_and_rows (two_bools "constraint int_le(b,c);") in
  check "shape: int_le is one instance" (n = 1);
  check "shape: int_le is one .opb row" (rows = 1);
  let n, _ = instances_and_rows (two_bools "constraint int_lt(b,c);") in
  check "shape: int_lt is one instance" (n = 1);
  let n, rows = instances_and_rows (two_bools "constraint int_eq(b,c);") in
  check "shape: int_eq is two instances (it is the int_lin_eq shape)" (n = 2);
  check "shape: int_eq is two .opb rows" (rows = 2);
  let n, rows = instances_and_rows (two_bools "constraint int_ne(b,c);") in
  check "shape: int_ne is one instance" (n = 1);
  check "shape: int_ne is two .opb rows, and the instance cites neither (M1-T11)"
    (rows = 2);
  let n, rows = instances_and_rows (two_bools "constraint int_lin_ne([1,1],[b,c],1);") in
  check "shape: int_lin_ne is one instance" (n = 1);
  check "shape: int_lin_ne is two .opb rows (add_int_lin_ne's A/B pair)" (rows = 2);
  let n, rows =
    instances_and_rows
      (two_bools
         "constraint int_le(b,c);\n\
          constraint int_eq(b,c);\n\
          constraint int_lin_le([1,1],[b,c],2);")
  in
  check "shape: several constraints accumulate (1 + 2 + 1 instances)" (n = 4);
  check "shape: several constraints accumulate (1 + 2 + 1 rows)" (rows = 4)

(* --------------------------------------------------------------- 3. normalisation *)

(* [normalise_terms] is exposed (compile.ml has no .mli) precisely so the rule can be
   checked as a rule, not only through its downstream effects. *)
let test_normalise_terms () =
  let eq a b = List.equal (fun (c1, i1) (c2, i2) -> c1 = c2 && i1 = i2) a b in
  check "normalise: repeated indices are merged by summing coefficients"
    (eq (Compile.normalise_terms [ (1, 0); (2, 0); (3, 1) ]) [ (3, 0); (3, 1) ]);
  check "normalise: a coefficient that sums to zero is dropped"
    (eq (Compile.normalise_terms [ (1, 0); (-1, 0); (5, 1) ]) [ (5, 1) ]);
  check "normalise: an explicit zero coefficient is dropped"
    (eq (Compile.normalise_terms [ (0, 0); (4, 1) ]) [ (4, 1) ]);
  check "normalise: first-occurrence order is preserved"
    (eq (Compile.normalise_terms [ (1, 2); (1, 0); (1, 2) ]) [ (2, 2); (1, 0) ]);
  check "normalise: everything cancelling leaves an empty list"
    (eq (Compile.normalise_terms [ (2, 0); (-2, 0) ]) []);
  (* M16-file-review-T5 (D-0193): a short row over distinct variables skips the table.
     Both paths, against the table as the reference, on rows of 0 to 12 terms over 6
     indices, so that repeats, zero coefficients and the 8-term cut are all common. *)
  let rng = Random.State.make [| 193 |] in
  let bad = ref 0 in
  for _ = 1 to 5000 do
    let k = Random.State.int rng 13 in
    let row =
      List.init k (fun _ -> (Random.State.int rng 7 - 3, Random.State.int rng 6))
    in
    if not (eq (Compile.normalise_terms row) (Compile.normalise_terms_by_table row)) then
      incr bad
  done;
  check "normalise: the distinct-row path equals the table on 5000 random rows" (!bad = 0)

(* Propagate once and report the resulting domain of variable [i]. The engine is the
   only thing that can show that the *propagator* got the same normalised terms the
   row did: a duplicate left unmerged makes bounds propagation strictly weaker. *)
let propagated src i =
  let c = Compile.compile (build src) in
  match Engine.propagate c.Compile.engine c.Compile.store with
  | Engine.Conflict _ -> None
  | Engine.Fixpoint ->
      let d = Store.get c.Compile.store (Var.of_int i) in
      Some (Domain.lo d, Domain.hi d)

let test_constant_folding () =
  (* int_le(x, 2) must become terms [(1, x)], rhs 2 -- so x's upper bound goes to 2. *)
  check "folding: int_le(x, 2) pushes x's upper bound to 2"
    (propagated "var 1..3: x;\nconstraint int_le(x,2);\nsolve satisfy;\n" 0 = Some (1, 2));
  check "folding: int_le(2, x) pushes x's lower bound to 2"
    (propagated "var 1..3: x;\nconstraint int_le(2,x);\nsolve satisfy;\n" 0 = Some (2, 3));
  check "folding: int_lt(x, 3) is x - 0 <= -1 + 3, so x <= 2"
    (propagated "var 1..5: x;\nconstraint int_lt(x,3);\nsolve satisfy;\n" 0 = Some (1, 2));
  check "folding: int_eq(x, 2) fixes x"
    (propagated "var 1..5: x;\nconstraint int_eq(x,2);\nsolve satisfy;\n" 0 = Some (2, 2));
  (* A constant inside the int_lin_le variable array is folded by the builder; the
     point here is that compile does not then lose it. 2*x + 3*1 <= 9 => x <= 3. *)
  check "folding: a constant in the int_lin_le array lands on the right-hand side"
    (propagated "var 0..9: x;\nconstraint int_lin_le([2,3],[x,1],9);\nsolve satisfy;\n" 0
    = Some (0, 3))

let test_duplicate_coefficients () =
  (* 1*x + 1*x <= 5 with x in 0..10. Merged, the propagator sees 2x <= 5 and pushes
     x <= 2. Left unmerged it sees two independent terms, each with slack 5, and can
     only reach x <= 5 -- so this distinguishes the two directly. *)
  check "normalise: the propagator sees the merged row (x + x <= 5 gives x <= 2)"
    (propagated "var 0..10: x;\nconstraint int_lin_le([1,1],[x,x],5);\nsolve satisfy;\n" 0
    = Some (0, 2));
  (* 3*x - 1*x <= 5 with x in 0..10: merged, 2x <= 5, so x <= 2. *)
  check "normalise: mixed-sign duplicates merge before propagation"
    (propagated "var 0..10: x;\nconstraint int_lin_le([3,-1],[x,x],5);\nsolve satisfy;\n"
       0
    = Some (0, 2));
  (* A zero coefficient must not make its variable part of the row: 0*y + 1*x <= 2
     leaves y alone entirely. *)
  check "normalise: a zero coefficient leaves its variable untouched"
    (propagated
       "var 0..10: x;\n\
        var 0..10: y;\n\
        constraint int_lin_le([1,0],[x,y],2);\n\
        solve satisfy;\n"
       1
    = Some (0, 10));
  check "normalise: the surviving term still propagates"
    (propagated
       "var 0..10: x;\n\
        var 0..10: y;\n\
        constraint int_lin_le([1,0],[x,y],2);\n\
        solve satisfy;\n"
       0
    = Some (0, 2))

(* ------------------------------------------------ 3b. the ground-constraint case *)

(* After folding, a term list can be empty. See compile.ml's comment on [post_le] for
   what was checked against veripb and why the constraint is posted rather than
   dropped; [test_end_to_end] below runs the failing case through the checker. *)
let test_ground_constraints () =
  let sat =
    Compile.compile
      (build
         "var 1..3: x;\n\
          constraint int_le(1,2);\n\
          constraint int_le(x,3);\n\
          solve satisfy;\n")
  in
  check "ground: a true ground constraint is still posted as an instance"
    (Engine.n_instances sat.Compile.engine = 2);
  check "ground: a true ground constraint is still posted as an .opb row"
    (* x in 1..3 contributes one order-consistency clause, plus two rows. *)
    (Encoding.For_tests.n_constraints sat.Compile.encoding = 3);
  check "ground: a true ground constraint does not fail the model"
    (match Engine.propagate sat.Compile.engine sat.Compile.store with
    | Engine.Fixpoint -> true
    | Engine.Conflict _ -> false);
  let unsat =
    Compile.compile (build "var 1..3: x;\nconstraint int_le(2,1);\nsolve satisfy;\n")
  in
  check "ground: a false ground constraint conflicts at the root, it is not dropped"
    (match Engine.propagate unsat.Compile.engine unsat.Compile.store with
    | Engine.Conflict _ -> true
    | Engine.Fixpoint -> false)

(* ---------------------------------------------- 3c. the disequality path (M1-T11) *)

(* A disequality that compiles but propagates nothing would satisfy [expect_accepted]
   and still ignore the model, which is the one outcome SPEC 2.1 forbids outright. So
   the wiring is checked by what it prunes, not by what it accepts. Each case fixes one
   side with an equality first, because a disequality with two unfixed terms is entitled
   to infer nothing at all (lib/core/prop/ne.ml). *)
let test_disequalities () =
  check "ne: int_ne prunes the other side once one side is fixed"
    (propagated
       "var 1..2: x;\n\
        var 1..2: y;\n\
        constraint int_eq(x,1);\n\
        constraint int_ne(x,y);\n\
        solve satisfy;\n"
       1
    = Some (2, 2));
  (* 2x - y <> 0 with x fixed at 1 forbids y = 2, which is y's upper bound here, so a
     bound actually moves. The non-unit coefficient also exercises the division in
     [Ne.propagate] that no int_ne can reach, and would be lost by a normalisation that
     dropped or merged the wrong term. *)
  check "ne: int_lin_ne prunes through a non-unit coefficient"
    (propagated
       "var 0..2: x;\n\
        var 0..2: y;\n\
        constraint int_eq(x,1);\n\
        constraint int_lin_ne([2,-1],[x,y],0);\n\
        solve satisfy;\n"
       1
    = Some (0, 1));
  (* int_ne(x, x) normalises to the empty sum <> 0, which is false. It is posted rather
     than dropped, for the reason compile.ml's ground-constraint comment gives; and
     test/models/ne_self_unsat.fzn runs this same model past veripb, where the .opb's
     A/B pair degenerates to two contradictory units on its auxiliary Boolean. *)
  let self =
    Compile.compile (build "var 1..3: x;\nconstraint int_ne(x,x);\nsolve satisfy;\n")
  in
  check "ne: int_ne(x, x) is still one instance, not a dropped constraint"
    (Engine.n_instances self.Compile.engine = 1);
  check "ne: int_ne(x, x) conflicts at the root"
    (match Engine.propagate self.Compile.engine self.Compile.store with
    | Engine.Conflict _ -> true
    | Engine.Fixpoint -> false)

(* -------------------------------------------------------------- 4. rejections *)

(* Assert on the message, not merely that something raised: SPEC 2.1 requires the
   error to *name* what is not supported, and a test that only counts exceptions
   cannot tell a good diagnostic from "Failure". *)
let expect_rejected name ~needles src =
  match Compile.compile (build src) with
  | exception F.Error.Error e ->
      let msg = F.Error.to_string e in
      let missing = List.filter (fun n -> not (contains ~needle:n msg)) needles in
      if missing = [] then Printf.printf "ok   %s\n" name
      else
        fail name
          (Printf.sprintf "message does not mention %s\n       message: %s"
             (String.concat ", " (List.map (Printf.sprintf "`%s`") missing))
             msg)
  | exception exn -> fail name ("raised the wrong exception: " ^ Printexc.to_string exn)
  | _ -> fail name "compiled successfully; the constraint was silently accepted"

let expect_accepted name src =
  match Compile.compile (build src) with
  | exception F.Error.Error e ->
      fail name ("unexpectedly rejected: " ^ F.Error.to_string e)
  | exception exn -> fail name ("raised: " ^ Printexc.to_string exn)
  | _ -> Printf.printf "ok   %s\n" name

let test_rejections () =
  (* Both disequalities were rejections here until M1-T11, with a message naming M1-T9
     and claiming they needed the direct encoding. D-0019 overturned the reason and
     M1-T11 the rejection, so what used to assert that wording now asserts that the
     constraint compiles; [test_disequalities] is what checks it does something. *)
  expect_accepted "accept: int_lin_ne is compiled rather than rejected (M1-T11)"
    "var 0..3: x;\nvar 0..3: y;\nconstraint int_lin_ne([1,1],[x,y],2);\nsolve satisfy;\n";
  expect_accepted "accept: int_ne is compiled rather than rejected (M1-T11)"
    "var 0..3: x;\nvar 0..3: y;\nconstraint int_ne(x,y);\nsolve satisfy;\n";
  (* These two asserted `reject_set_domain`'s wording until M7-T11. THE REFUSAL WAS NOT
     WEAKENED TO MAKE THEM PASS -- it was removed because what it protected against was
     fixed. Its message named the gap exactly ("the holes in a set domain have no
     representation in the .opb", so the hull would be a RELAXATION); D-0072 gives the
     holes a representation, one order-ladder row each, and posts a [Ne] instance per
     hole so every hole pruning is logged. With the .opb no longer a relaxation the
     refusal has nothing left to protect, so what asserted it now asserts acceptance,
     and [test_set_domain_holes] below asserts the artefact that replaced it. *)
  expect_accepted "accept: a set domain compiles rather than being refused (M7-T11)"
    "var {1,3,5}: pick;\nconstraint int_le(pick,5);\nsolve satisfy;\n";
  expect_accepted
    "accept: a set domain whose holes outnumber its values compiles (M7-T11 case (d): \
     budgeted, not refused)"
    "var {0,20}: pick;\nconstraint int_le(pick,20);\nsolve satisfy;\n";
  (* M5-T1 landed the milestone these two used to name, so what asserted the rejection
     now asserts that an objective over a VARIABLE compiles. The rejection did not
     disappear, it narrowed: a CONSTANT objective is still refused, because `conclusion
     BOUNDS` needs a `min:` line in the .opb and a constant has no order literals to
     write one out of. The four together are what stop the narrowing from becoming a
     silent widening -- I-M1's "a failing test is information" cuts both ways, and an
     expectation deleted rather than replaced is the information being thrown away. *)
  expect_accepted "accept: minimize over a variable compiles (M5-T1)"
    "var 0..3: x;\nconstraint int_le(x,3);\nsolve minimize x;\n";
  expect_accepted "accept: maximize over a variable compiles (M5-T1)"
    "var 0..3: x;\nconstraint int_le(x,3);\nsolve maximize x;\n";
  expect_rejected "reject: a CONSTANT objective says why it cannot be proved optimal"
    ~needles:[ "minimize"; "VARIABLE"; "min:"; "4.3" ]
    "var 0..3: x;\nconstraint int_le(x,3);\nsolve minimize 2;\n";
  expect_rejected "reject: ... and the same for maximize" ~needles:[ "maximize"; "var " ]
    "var 0..3: x;\nconstraint int_le(x,3);\nsolve maximize 2;\n";
  (* M7-T2 IMPLEMENTED these three, so the expectation moved from "rejected" to
     "accepted AND honoured". The rejection did not disappear -- it narrowed onto the
     tail that is still not implemented, which the four [expect_rejected]s below hold,
     and what the annotation actually DOES is asserted on the decision itself in
     [test_search_annotations]. An expectation deleted rather than replaced is the
     information thrown away (I-M1), so all three now sit here as acceptances. *)
  expect_accepted "accept: input_order is implemented (M7-T2)"
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],input_order,indomain_min,complete) satisfy;\n";
  expect_accepted "accept: indomain_max is implemented (M7-T2)"
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],first_fail,indomain_max,complete) satisfy;\n";
  expect_accepted "accept: seq_search mixing the two variable choices (M7-T2)"
    "var 0..3: x;\n\
     var 0..3: y;\n\
     constraint int_le(x,y);\n\
     solve :: \
     seq_search([int_search([x],first_fail,indomain_min,complete),int_search([y],input_order,indomain_min,complete)]) \
     satisfy;\n";
  (* M7-T2 obligation (d) used to sit here as three REFUSAL lanes -- `smallest`,
     `largest` and `indomain_split` named and refused. M7-T9 IMPLEMENTED all three, so
     the refusal became a false claim about the solver and the lanes had to move rather
     than stand.

     THIS IS NOT A TEST WEAKENED TO MAKE IT PASS, and the diff is exactly what one looks
     like, so the distinction is written down. The property did not evaporate, it moved
     and got STRONGER. `expect_accepted` on its own would be the weaker check: a
     strategy that is accepted and then silently IGNORED passes it, which is the one
     outcome docs/SPEC.md 3.4 forbids. The real assertions are in
     test/unit/test_flatzinc.ml's [test_search_strategies], which pins each of the three
     on the DECISION it produces --

       `smallest`       decides the variable with the smallest domain MINIMUM
       `largest`        decides the variable with the largest domain MAXIMUM, on a model
                        where the rejected reading ("largest minimum") names another one
       `indomain_split` splits at the RANGE midpoint, low side first, including across an
                        interior hole where the value median would differ

     -- and in test/models/search_smallest_sat.fzn, search_largest_sat.fzn and
     search_split_hole_unsat.fzn, whose proofs are checked. What remains here is the
     compile-side half: they reach a phase at all.

     The refusal lanes BELOW are untouched and still carry obligation (d), which matters
     more now than it did: with three more arms on the match, a strategy that fell
     THROUGH to acceptance would look identical to one that is implemented. *)
  expect_accepted "accept: `smallest` is implemented (M7-T9)"
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],smallest,indomain_min,complete) satisfy;\n";
  expect_accepted "accept: `largest` is implemented (M7-T9)"
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],largest,indomain_min,complete) satisfy;\n";
  expect_accepted "accept: `indomain_split` is implemented (M7-T9)"
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],first_fail,indomain_split,complete) satisfy;\n";
  (* M7-T12: `indomain_median` is no longer refused. It WAS refused here, and the
     refusal was correct until the decision shape could express an interior assignment;
     M7-T12 built that shape (D-0077) rather than substituting a bisection, so the
     refusal genuinely went away instead of being weakened into an acceptance. What the
     compile layer owes is only that the annotation reaches a value choice at all --
     what that value choice DECIDES is asserted in test_flatzinc.ml. *)
  expect_accepted "accept: `indomain_median` is implemented (M7-T12)"
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],first_fail,indomain_median,complete) satisfy;\n";
  (* And the value choice nobody has implemented is still refused BY NAME, and so is the
     unimplemented variable choice: neither may have been swept into a catch-all while
     `indomain_median` was added. See lib/flatzinc/builder.ml. *)
  (* M7-T19 (D-0083): `anti_first_fail` and bare `indomain` are implemented. The
     refusal below moved to `dom_w_deg`, at the same strength. *)
  expect_accepted "accept: `anti_first_fail` is implemented (M7-T19)"
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],anti_first_fail,indomain_min,complete) satisfy;\n";
  expect_accepted "accept: bare `indomain` is implemented, as indomain_min (M7-T19)"
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],first_fail,indomain,complete) satisfy;\n";
  expect_rejected "reject (d): `dom_w_deg` is named, not silently replaced"
    ~needles:[ "dom_w_deg"; "first_fail"; "anti_first_fail"; "input_order" ]
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],dom_w_deg,indomain_min,complete) satisfy;\n";
  expect_rejected "reject (d): `indomain_random` is named"
    ~needles:[ "indomain_random"; "indomain_min"; "indomain_max" ]
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],first_fail,indomain_random,complete) satisfy;\n";
  (* And a whole annotation FORM that is not implemented. Before M7-T2 this one fell
     into [search_of_annot]'s catch-all and was SILENTLY DROPPED -- the model was
     accepted and searched by the default, which is the one outcome docs/SPEC.md 3.4
     forbids. It is named and refused now. *)
  expect_rejected "reject (d): an unimplemented *_search FORM is named, not dropped"
    ~needles:[ "float_search"; "int_search"; "3.4" ]
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: float_search([x],first_fail,indomain_min,complete) satisfy;\n";
  expect_rejected "reject (d): ... and so is priority_search"
    ~needles:[ "priority_search" ]
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: \
     priority_search([x],[int_search([x],first_fail,indomain_min,complete)],smallest,complete) \
     satisfy;\n";
  expect_accepted "accept: first_fail + indomain_min matches what is implemented"
    "var 0..3: x;\n\
     constraint int_le(x,3);\n\
     solve :: int_search([x],first_fail,indomain_min,complete) satisfy;\n";
  expect_accepted "accept: a seq_search of implemented strategies"
    "var 0..3: x;\n\
     var 0..3: y;\n\
     constraint int_le(x,y);\n\
     solve :: \
     seq_search([int_search([x],first_fail,indomain_min,complete),int_search([y],first_fail,indomain_min,complete)]) \
     satisfy;\n";
  expect_accepted "accept: no annotation at all (SPEC 3.4's default)"
    "var 0..3: x;\nconstraint int_le(x,3);\nsolve satisfy;\n"

(* ------------------------------------------------------ 5. end to end, with veripb *)

(* I-S1: re-check the solution against the model itself rather than trusting the
   propagators. This is also the only place the *meaning* of a compiled constraint is
   re-derived independently of compile.ml -- it reads Model.t, not the store. *)
let evaluate (m : M.t) (assign : int array) =
  let value terms = List.fold_left (fun acc (a, i) -> acc + (a * assign.(i))) 0 terms in
  let operand = function M.Const n -> n | M.Var i -> assign.(i) in
  (* A Boolean operand read as a Boolean. A value that is neither 0 nor 1 is a bug in
     the store or a propagator, not a falsehood, so it is loud -- the same discipline
     [Output.bool_string] applies for the same reason (I-S1). *)
  let truth op =
    match operand op with
    | 0 -> false
    | 1 -> true
    | n -> failwith (Printf.sprintf "test_compile: non-Boolean value %d for a bool" n)
  in
  let arith_aux x y (aux : M.aux) =
    (match aux.M.x_sign with
    | None -> true
    | Some b -> truth (M.Var b) = (operand x >= 0))
    && List.for_all (fun (v, b) -> truth (M.Var b) = (operand y >= v)) aux.M.y_ge
  in
  List.for_all
    (fun (c : M.constr) ->
      match c.M.k with
      | M.Int_lin_le (ts, r) -> value ts <= r
      | M.Int_lin_eq (ts, r) -> value ts = r
      | M.Int_le (a, b) -> operand a <= operand b
      | M.Int_lt (a, b) -> operand a < operand b
      | M.Int_eq (a, b) -> operand a = operand b
      (* Written from the FlatZinc definition of each builtin, deliberately NOT by
         calling [Model.check_assignment]: this helper's whole value is that it is a
         second, independent reading of what a constraint means (see its header). Two
         copies that agree are evidence; one copy called twice is not. An empty [xs] is
         the identity of its connective -- or([]) false, and([]) true -- which
         [List.exists]/[List.for_all] already give. M2-T1/M2-T2. *)
      | M.Bool_clause (ps, ns) ->
          List.exists truth ps || List.exists (fun o -> not (truth o)) ns
      | M.Array_bool_or (xs, r) -> truth r = List.exists truth xs
      | M.Array_bool_and (xs, r) -> truth r = List.for_all truth xs
      | M.Bool2int (b, x) -> operand x = if truth b then 1 else 0
      | M.Bool_eq (a, b) -> truth a = truth b
      | M.Bool_not (a, b) -> truth a <> truth b
      (* M1-T40. This arm used to be a [failwith] saying "compile rejects these",
         which stopped being true at M1-T11 -- so from M1-T11 until now the oracle had
         never once been run on a disequality, and the only thing standing between it
         and a silently wrong answer was that no model in this file contained one.
         The semantics below are the FlatZinc definition of the two builtins, read off
         the spec and deliberately NOT off [Model.check_assignment] or off
         [lib/core/prop/ne.ml] -- same rule as the Boolean row above, and the reason
         [evaluate] exists at all.

         The deliverable of M1-T40 is not these two lines, it is
         [test_end_to_end]'s three disequality models below: an oracle branch nobody
         has seen run is exactly what D-0030 is about, so the semantics and the models
         that reach them land together. Confirmed by inverting each arm in turn and
         watching those models fail. *)
      | M.Int_lin_ne (ts, r) -> value ts <> r
      | M.Int_ne (a, b) -> operand a <> operand b
      (* M3-T2. Same rule again: read off the FlatZinc definition of each reified
         builtin, as an equivalence in both directions, and NOT off
         [Model.check_assignment] or off lib/core/prop/reif*.ml. The `_reif` row of
         SPEC 2.1's M3 table is exactly these four, and [test_reified]'s run_model
         lanes below are what reach them. *)
      | M.Int_lin_le_reif (ts, r, b) -> truth b = (value ts <= r)
      | M.Int_le_reif (a, b, r) -> truth r = (operand a <= operand b)
      | M.Int_eq_reif (a, b, r) -> truth r = (operand a = operand b)
      | M.Int_ne_reif (a, b, r) -> truth r = (operand a <> operand b)
      (* M4-T4b, and the rule once more: read off docs/SPEC.md 2.1, not off
         [Model.check_assignment] and not off [Baguette_core.Arith.is_in_relation].
         [Stdlib.(/)] truncates toward zero, which is what the spec asks for; y = 0 is
         simply not in the relation, which is D-0033's "relational, not an error".

         The auxiliary Booleans are checked here too. They are ordinary variables of
         the model, so a brute-force enumeration reaches assignments that violate their
         definitions, and an oracle that ignored them would call those solutions -- and
         then disagree with [Model.check_assignment], which does not. *)
      | M.Int_times (a, b, c, aux) ->
          operand a * operand b = operand c && arith_aux a b aux
      | M.Int_div (a, b, c, aux) ->
          operand b <> 0 && operand a / operand b = operand c && arith_aux a b aux
      | M.Int_abs (a, c, aux) -> operand c = abs (operand a) && arith_aux a a aux
      (* M4-T1. The RELATION, restated here rather than shared with
         [Model.check_assignment] -- this oracle exists to disagree with the solver, and
         all_different's decomposition into pairwise rows is exactly the thing it has to
         be able to disagree about. *)
      | M.All_different xs ->
          let vs = List.map operand xs in
          let rec distinct = function
            | [] -> true
            | v :: rest -> (not (List.mem v rest)) && distinct rest
          in
          distinct vs
      (* M4-T3. This file's own reading of the relation, kept separate from
         [Model.check_assignment]'s: the index is 1-based and must land inside the array,
         and an out-of-range index makes the constraint FALSE rather than vacuous. Two
         independent statements of one rule is the point -- [test_element_oracle] above
         judges with [Model.check_assignment], this one judges the end-to-end solutions. *)
      | M.Array_int_element (i, vs, c) ->
          let k = operand i in
          k >= 1 && k <= Array.length vs && vs.(k - 1) = operand c
      (* M7-T16. Again this file's own reading, for the reason above: a tally per cover
         value, compared against that position's count. Written as the obvious scan
         rather than shared with [Model.check_assignment], so that the two would have to
         be wrong in the same way to agree. *)
      | M.Global_cardinality (xs, cover, counts) ->
          let vs = List.map operand xs in
          List.for_all2
            (fun cv cnt -> List.length (List.filter (fun v -> v = cv) vs) = operand cnt)
            (Array.to_list cover) counts
      (* M4-T9, written apart from [Model.check_assignment] for the same reason: m is a
         member of the values and bounds every one of them. *)
      | M.Array_int_maximum (mo, xs) ->
          let vs = List.map operand xs in
          List.mem (operand mo) vs && List.for_all (fun v -> v <= operand mo) vs
      | M.Array_int_minimum (mo, xs) ->
          let vs = List.map operand xs in
          List.mem (operand mo) vs && List.for_all (fun v -> v >= operand mo) vs
      (* M4-T10. This file's own reading: at every integer time, the tasks with a
         positive duration and resource running there sum to at most cap. Scanned over
         the whole span rather than at the starts, so the two oracles differ in shape. *)
      | M.Cumulative (ss, ds, rs, cap) ->
          let tasks = List.mapi (fun i s -> (operand s, ds.(i), rs.(i))) ss in
          let tasks = List.filter (fun (_, d, r) -> d > 0 && r > 0) tasks in
          let lo = List.fold_left (fun a (s, _, _) -> min a s) max_int tasks in
          let hi = List.fold_left (fun a (s, d, _) -> max a (s + d)) min_int tasks in
          (ss = [] || cap >= 0)
          && List.for_all
               (fun t ->
                 List.fold_left
                   (fun a (s, d, r) -> if s <= t && t < s + d then a + r else a)
                   0 tasks
                 <= cap)
               (if tasks = [] then [] else List.init (hi - lo) (fun k -> lo + k))
      (* M7-T28 (D-0146), written apart from [Model.check_assignment]: walk the table by
         index, a letter outside the symbol range failing, and require each layer's
         flags to sum to one with the run's state the one set. *)
      | M.Regular r ->
          let nq = r.M.r_nq in
          let w = Array.length r.M.r_delta / nq in
          let flags = Array.of_list (List.map operand r.M.r_flags) in
          let layer_ok i q =
            let sum = ref 0 in
            for k = 0 to nq - 1 do
              sum := !sum + flags.((i * nq) + k)
            done;
            !sum = 1 && flags.((i * nq) + q - 1) = 1
          in
          let q = ref r.M.r_q0 and ok = ref (layer_ok 0 r.M.r_q0) in
          List.iteri
            (fun i x ->
              let k = operand x - r.M.r_smin in
              if !ok then
                if k < 0 || k >= w then ok := false
                else (
                  q := r.M.r_delta.(((!q - 1) * w) + k);
                  ok := !q > 0 && layer_ok (i + 1) !q))
            r.M.r_xs;
          !ok && Array.exists (fun f -> f = !q) r.M.r_final
      (* M7-T28 (D-0151), written apart from [Model.check_assignment]: the two arrays as
         association lists from index to value, each one's pairs found in the other
         reversed. *)
      | M.Inverse iv ->
          let assoc base ops = List.mapi (fun k x -> (base + k, operand x)) ops in
          let f = assoc iv.M.inv_fmin iv.M.inv_f and g = assoc iv.M.inv_gmin iv.M.inv_g in
          List.for_all (fun (i, j) -> List.assoc_opt j g = Some i) f
          && List.for_all (fun (j, i) -> List.assoc_opt i f = Some j) g
      (* M7-T28 (D-0159), written apart from [Model.check_assignment]: the positions the
         selectors name, all equal to y, and at least one of them. *)
      | M.Member mb ->
          let named =
            List.filteri
              (fun k _ -> operand (List.nth mb.M.mem_b k) = 1)
              (List.map operand mb.M.mem_x)
          in
          named <> [] && List.for_all (( = ) (operand mb.M.mem_y)) named
      (* M18-coverage-T1 (D-0206), written apart from [Model.check_assignment]: the
         tuples the selectors name, all equal to x, and at least one of them. *)
      | M.Table tb ->
          let x = List.map operand tb.M.tab_x in
          let n = List.length x in
          let named =
            List.filteri (fun k _ -> operand (List.nth tb.M.tab_s k) = 1) tb.M.tab_s
            |> List.length
          in
          named > 0
          && List.for_all
               (fun k ->
                 operand (List.nth tb.M.tab_s k) = 0
                 || List.for_all2 ( = ) x
                      (List.init n (fun i -> tb.M.tab_t.((k * n) + i))))
               (List.init (List.length tb.M.tab_s) Fun.id)
      (* M18-coverage-T3 (D-0217), written apart from [Model.check_assignment]: the
         successors are a permutation of the nodes, the orbit of the root is all of them,
         and every position is the step at which the orbit reaches its node. *)
      | M.Circuit c ->
          let x = Array.of_list (List.map operand c.M.cir_x) in
          let p = Array.of_list (List.map operand c.M.cir_pos) in
          let n = Array.length x and r = c.M.cir_root in
          let in_s v = v >= r && v < r + n in
          let perm =
            Array.for_all in_s x
            && List.sort compare (Array.to_list x) = List.init n (fun i -> r + i)
          in
          perm
          &&
          let orbit = List.init n (fun d -> d) in
          let node_at = Array.make n r in
          List.iter (fun d -> if d > 0 then node_at.(d) <- x.(node_at.(d - 1) - r)) orbit;
          List.length (List.sort_uniq compare (Array.to_list node_at)) = n
          && List.for_all (fun d -> d = 0 || p.(node_at.(d) - r - 1) = d) orbit)
    m.M.constraints

(* Brute force over the declared box: the independent oracle for the expected answer.
   Nothing here is hand-asserted, for the reason test_endtoend.ml gives -- a test whose
   expected answer is written by hand is a test that can be talked into a bug. *)
let brute_force (m : M.t) =
  let n = M.nvars m in
  let assign = Array.make n 0 in
  let bounds =
    Array.map
      (fun (v : M.var) ->
        match v.M.v_dom with
        | M.Dbool -> (0, 1)
        | M.Drange (l, u) -> (l, u)
        | M.Dset _ -> failwith "test_compile: brute_force does not do set domains")
      m.M.vars
  in
  let found = ref None in
  (* The inner [if] is parenthesised on purpose: written without it, the dangling
     [else] binds to [if evaluate m assign] instead of to [if i = n], and [go 0] on a
     model with any variables at all falls through to [()] without ever enumerating
     anything -- [brute_force] then returns [None] for every model and silently agrees
     with any UNSAT the solver reports. *)
  let rec go i =
    if !found = None then
      if i = n then (if evaluate m assign then found := Some (Array.copy assign))
      else
        let lo, hi = bounds.(i) in
        for v = lo to hi do
          if !found = None then (
            assign.(i) <- v;
            go (i + 1))
        done
  in
  go 0;
  !found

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

(* The CLI's own conversion, written here the way bin/main.ml has to write it: a
   Search.assignment indexed by Var.t becomes an int array indexed by *model* variable
   index. This is the step that silently breaks if compile stops preserving order, so
   the end-to-end models below all go through it. *)
let assignment_array (m : M.t) (a : Search.assignment) =
  let arr = Array.make (M.nvars m) 0 in
  List.iter (fun (v, value) -> arr.(Var.to_int v) <- value) a;
  arr

(* BAGUETTE_ELEMENT_SCALE=on for the length of [f] (D-0392). *)
let with_element_scale f =
  let saved = !Compile.element_scale in
  Compile.element_scale := Some Compile.Scale_on;
  Fun.protect ~finally:(fun () -> Compile.element_scale := saved) f

(* [?order] defaults to the model's OWN compiled annotation, which is what bin/main.ml
   passes (`?order:compiled.Compile.order` at its two Search call sites). So an
   annotated model run through here is searched the way the annotation says and its
   proof is checked in that shape -- M7-T2 obligation (c). [~order] overrides it, and
   exists for the break lane below. *)
let run_model_with ?order ?mutate ?(expect_reject = false) ?expect_sat ?(scale = false)
    ~title ~src () =
  (* D-0392: [~scale:true] solves the model [Compile.rewrite_elements] makes under
     BAGUETTE_ELEMENT_SCALE=on, as bin/main.ml does, and re-checks every solution against
     the model AS WRITTEN as well; the brute force reads the model as written. *)
  let written = build src in
  let m =
    if scale then with_element_scale (fun () -> Compile.rewrite_elements written)
    else written
  in
  let evaluate m' a =
    evaluate m' a
    && (written == m' || written == m
       || evaluate written (Array.sub a 0 (M.nvars written)))
  in
  let brute_force _ = brute_force written in
  let c = Compile.compile m in
  let order = match order with Some o -> Some o | None -> c.Compile.order in
  (* M18-coverage-T2: [?expect_sat] replaces the box enumeration by the caller's own
     oracle, for scenes whose Booleans make the box too large to walk (diffn's four
     reifiers per pair) and whose oracle must not read the model anyway. *)
  let expect_sat = match expect_sat with Some b -> b | None -> brute_force m <> None in
  let dir = Filename.temp_file "baguette_compile" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "model.opb" in
  let pbp = Filename.concat dir "model.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ title ] c.Compile.encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let writer = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof c.Compile.encoding writer;
  (* This used to install a [~model_id] thunk that failed, to catch a propagator
     instance built without its row id. M1-T31 deleted the field: there is no ambient
     row for such an instance to fall back on, so the guard has nothing to guard. *)
  let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
  let entry_level = Store.level c.Compile.store in
  let outcome =
    Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
      ~check:(fun a -> evaluate m (assignment_array m a))
      ?order ()
  in
  close_out oc;
  check
    (Printf.sprintf "%s: decision level restored on return (I-S3)" title)
    (entry_level = Store.level c.Compile.store);
  (match outcome with
  | Search.Sat a ->
      check (Printf.sprintf "%s: agrees with brute force (SAT)" title) expect_sat;
      check
        (Printf.sprintf "%s: the solution satisfies the model, re-checked (I-S1)" title)
        (evaluate m (assignment_array m a));
      check
        (Printf.sprintf "%s: the assignment covers every model variable" title)
        (List.length a = M.nvars m)
  | Search.Unsat ->
      check (Printf.sprintf "%s: agrees with brute force (UNSAT)" title) (not expect_sat));
  (* M7-T2 break lane: rewrite the emitted proof before the checker sees it. The
     mutation runs on the REAL proof of an annotated run, so what it corrupts is a line
     the annotated tree actually produced -- a lane that mutated a hand-written proof
     would prove nothing about this tree. *)
  (match mutate with
  | None -> ()
  | Some f ->
      let lines = String.split_on_char '\n' (read_file pbp) in
      let oc = open_out pbp in
      List.iter (fun l -> output_string oc (l ^ "\n")) (f lines);
      close_out oc);
  (match veripb_path () with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- I-X1 was NOT checked. Do not treat this as a pass.\n"
        title
  | Some veripb ->
      let log = Filename.concat dir "log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
      in
      if expect_reject then (
        (* The break lane. An exit status alone cannot tell a JUDGEMENT from a parse
           error (CLAUDE.md, "A lane that asserts a rejection must assert the checker's
           WORDING"), so the wording is asserted too and the log is printed when it is
           not what was expected. *)
        let out = read_file log in
        check
          (Printf.sprintf "%s: veripb REJECTS the proof" title)
          (rc <> 0
          && (contains ~needle:"reverse unit propagation" out
             || contains ~needle:"Failed to check" out
             || contains ~needle:"not implied" out));
        if rc = 0 then
          Printf.printf "  veripb ACCEPTED a proof this lane requires it to reject.\n")
      else (
        check (Printf.sprintf "%s: veripb accepts the proof (I-X1)" title) (rc = 0);
        if rc <> 0 then
          Printf.printf "  veripb said:\n%s\n  model:\n%s\n  proof:\n%s\n" (read_file log)
            (read_file opb) (read_file pbp)));
  List.iter
    (fun f -> try Sys.remove f with _ -> ())
    [ opb; pbp; Filename.concat dir "log" ];
  try Sys.rmdir dir with _ -> ()

(* The pre-M7-T2 shape, kept so that every existing end-to-end call site reads exactly as
   it did. It takes the model's own compiled order, which for an unannotated model is
   [None] and therefore [Search.solve]'s own default. *)
let run_model ~title ~src = run_model_with ~title ~src ()

let test_end_to_end () =
  (* SAT. Offset domains and a mix of constraint kinds, so the answer depends on the
     variable order being right: a permutation of x and y would break int_lt. *)
  run_model ~title:"e2e sat: x < y, x + y <= 5"
    ~src:
      "var 1..4: x;\n\
       var 1..4: y;\n\
       constraint int_lin_le([1,1],[x,y],5);\n\
       constraint int_lt(x,y);\n\
       solve satisfy;\n";
  (* UNSAT, refuted at the root by bounds propagation with no decision active: the >=
     row forces x2 >= 1, the <= row forces x2 <= 1, and 2*x1 = 3 has no integer
     solution. D-0013/D-0015: this is the case whose derivation veripb accepts. *)
  run_model ~title:"e2e unsat: 2*x1 + 4*x2 = 7 over [0,3]"
    ~src:
      "var 0..3: x1;\n\
       var 0..3: x2;\n\
       constraint int_lin_eq([2,4],[x1,x2],7);\n\
       solve satisfy;\n";
  (* UNSAT from a ground constraint alone: int_le(2, 1) folds to an empty term list
     with a negative right-hand side. The .opb row is `>= 1 ;` with no literals and the
     propagator conflicts on the first pass; both halves of that had to be checked
     against the real checker rather than assumed, which is what this run does. *)
  run_model ~title:"e2e unsat: a ground constraint that does not hold"
    ~src:
      "var 1..3: x;\nconstraint int_le(x,3);\nconstraint int_le(2,1);\nsolve satisfy;\n";
  (* M1-T40: the three models that reach [evaluate]'s disequality arms. Before these,
     both arms were a [failwith] nothing had ever executed.

     SAT, int_ne: the search must branch (a disequality infers nothing until all but
     one of its terms is fixed), so [evaluate] is called by [brute_force] over the
     whole box, again as [Search.solve]'s [~check], and once more on the answer. *)
  run_model ~title:"e2e sat: int_ne, the search must branch to find a witness"
    ~src:"var 1..2: x;\nvar 1..2: y;\nconstraint int_ne(x,y);\nsolve satisfy;\n";
  (* SAT, int_lin_ne, with coefficients past +/-1 so that [value]'s multiplication is
     exercised rather than only its addition: 2x + 3y <> 7 rules out (2,1) and (5,-1),
     and of those only (2,1) is in the box, so the oracle must reject exactly one of
     the four assignments -- an arm that answered [=] would pick that one and nothing
     else, which is what makes this model able to see the inversion. *)
  run_model ~title:"e2e sat: int_lin_ne, 2x + 3y <> 7, coefficients past +/-1"
    ~src:
      "var 1..2: x;\n\
       var 1..2: y;\n\
       constraint int_lin_ne([2,3],[x,y],7);\n\
       solve satisfy;\n";
  (* UNSAT at the root, and the case where the two arms cannot cover for each other:
     int_ne(x,x) is false for every x, so [brute_force] must return [None] -- an arm
     reading [=] makes it satisfiable everywhere and the run disagrees with the solver
     rather than merely picking a different witness. Compile folds the two occurrences
     into a zero coefficient and the empty false sum (see compile.ml's header), so the
     solver reaches UNSAT by a route that shares nothing with the oracle's reading. *)
  run_model ~title:"e2e unsat: int_ne(x, x) is false for every x"
    ~src:"var 1..3: x;\nconstraint int_ne(x,x);\nsolve satisfy;\n";

  (* M3-T2, against the independent oracle and against veripb. Five lanes, one per
     dispatcher case plus the two degenerate conditions [Encoding]'s doors refuse by
     name -- a model that says something trivially true is still a model, and what
     compile does with it is answer, not raise. *)
  run_model ~title:"e2e reif: the reifier is decided by the domains (refuted)"
    ~src:
      "var 0..3: x;\n\
       var 0..3: y;\n\
       var bool: b;\n\
       constraint int_le_reif(x,y,b);\n\
       constraint int_lin_le([-1],[x],-3);\n\
       constraint int_lin_le([1],[y],1);\n\
       solve satisfy;\n";
  run_model ~title:"e2e reif: int_eq_reif with the equality entailed"
    ~src:
      "var 0..2: x;\n\
       var 0..2: y;\n\
       var bool: b;\n\
       constraint int_eq_reif(x,y,b);\n\
       constraint int_lin_le([1],[x],1);\n\
       constraint int_lin_le([-1],[x],-1);\n\
       constraint int_lin_le([1],[y],1);\n\
       constraint int_lin_le([-1],[y],-1);\n\
       solve satisfy;\n";
  run_model ~title:"e2e reif: int_ne_reif is the same author, inverted"
    ~src:
      "var 0..2: x;\n\
       var 0..2: y;\n\
       var bool: b;\n\
       constraint int_ne_reif(x,y,b);\n\
       constraint int_lin_le([1],[y],0);\n\
       constraint int_lin_le([-1],[y],0);\n\
       constraint bool_clause([b],[]);\n\
       solve satisfy;\n";
  run_model ~title:"e2e reif: a condition the declared domains already entail"
    ~src:
      "var 0..1: x;\n\
       var 2..3: y;\n\
       var bool: b;\n\
       constraint int_le_reif(x,y,b);\n\
       solve satisfy;\n";
  run_model ~title:"e2e reif: a condition the declared domains already refute"
    ~src:
      "var 2..3: x;\n\
       var 0..1: y;\n\
       var bool: b;\n\
       constraint int_le_reif(x,y,b);\n\
       solve satisfy;\n";
  (* M4-T4b. [brute_force] enumerates the declared box, [evaluate]'s three new arms
     judge it, and [Search.solve] has to agree -- including about the AUXILIARY
     Booleans, which the enumeration also ranges over. An oracle branch nobody has seen
     run is what D-0030 is about, so these lanes land with the arms they reach.

     Domains are deliberately tiny: the enumeration is over every variable including
     the auxiliaries, so a case variable of width w costs a factor of 2^w on its own. *)
  run_model ~title:"e2e arith: int_times over two straddling factors"
    ~src:
      "var -2..2: x;\n\
       var -1..1: y;\n\
       var -2..2: z;\n\
       constraint int_times(x,y,z);\n\
       solve satisfy;\n";
  (* M8-bits-encoding-T3 continuation (D-0134 section 10): the NARROWER operand is the
     case variable. A 0..1 first factor against a 0..3 second one is split over the
     0..1 factor -- one guard Boolean, not three -- and the answers and the proof are
     judged as every other lane here. *)
  run_model ~title:"e2e arith: int_times splits over the narrower factor"
    ~src:
      "var 0..1: b;\n\
       var 0..3: y;\n\
       var 0..3: z;\n\
       constraint int_times(b,y,z);\n\
       solve satisfy;\n";
  (match
     List.filter_map
       (fun (c : M.constr) ->
         match c.M.k with M.Int_times (x, y, _, aux) -> Some (x, y, aux) | _ -> None)
       (build
          "var 0..1: b;\n\
           var 0..3: y;\n\
           var 0..3: z;\n\
           constraint int_times(b,y,z);\n\
           solve satisfy;\n")
         .M.constraints
   with
  | [ (M.Var x, M.Var y, aux) ] ->
      check "int_times: the 0..3 factor is first and the 0..1 factor is the case variable"
        (x = 1 && y = 0 && List.length aux.M.y_ge = 1)
  | _ -> check "int_times: one Int_times over two variables" false);
  run_model ~title:"e2e arith: int_div, divisor may be zero (D-0033)"
    ~src:
      "var -2..2: x;\n\
       var -1..1: y;\n\
       var -2..2: q;\n\
       constraint int_div(x,y,q);\n\
       solve satisfy;\n";
  run_model ~title:"e2e arith: int_div whose only divisor is zero is UNSAT, not an error"
    ~src:
      "var 1..2: x;\n\
       var 0..0: y;\n\
       var 0..2: q;\n\
       constraint int_div(x,y,q);\n\
       solve satisfy;\n";
  run_model ~title:"e2e arith: int_abs across zero"
    ~src:"var -2..2: x;\nvar 0..2: z;\nconstraint int_abs(x,z);\nsolve satisfy;\n";
  run_model ~title:"e2e arith: int_abs whose z cannot hold every |x| is still SAT"
    ~src:"var -3..3: x;\nvar 0..1: z;\nconstraint int_abs(x,z);\nsolve satisfy;\n"

(* ------------------------------------------------------- M3: the reified builtins *)

(* The front end's half of M3-T2: the four builtins are compiled, the two things that
   can be wrong about a reifier are positioned diagnostics, and a condition the declared
   domains already settle keeps its meaning instead of raising out of [Encoding]. *)
let test_reified () =
  expect_accepted "accept: int_lin_le_reif compiles (M3-T2)"
    "var 0..3: x;\n\
     var 0..3: y;\n\
     var bool: b;\n\
     constraint int_lin_le_reif([1,-1],[x,y],0,b);\n\
     solve satisfy;\n";
  expect_accepted "accept: int_le_reif compiles (M3-T2)"
    "var 0..3: x;\n\
     var 0..3: y;\n\
     var bool: b;\n\
     constraint int_le_reif(x,y,b);\n\
     solve satisfy;\n";
  expect_accepted "accept: int_eq_reif compiles (M3-T2)"
    "var 0..3: x;\n\
     var 0..3: y;\n\
     var bool: b;\n\
     constraint int_eq_reif(x,y,b);\n\
     solve satisfy;\n";
  expect_accepted "accept: int_ne_reif compiles (M3-T2)"
    "var 0..3: x;\n\
     var 0..3: y;\n\
     var bool: b;\n\
     constraint int_ne_reif(x,y,b);\n\
     solve satisfy;\n";
  (* A reifier is a `var bool` (D-0007), and the diagnostic says which variable. *)
  expect_rejected "reject: a non-Boolean reifier names the variable and the builtin"
    ~needles:[ "int_le_reif"; "`r`" ]
    "var 0..3: x;\n\
     var 0..3: y;\n\
     var 0..3: r;\n\
     constraint int_le_reif(x,y,r);\n\
     solve satisfy;\n";
  (* b <-> C(b) is not a definition -- [Encoding.For_tests.reif_rows] raises [Reif_in_condition]
     for the same shape, and compile refuses it earlier, with a position. *)
  expect_rejected "reject: a reifier occurring in its own condition"
    ~needles:[ "int_lin_le_reif"; "`b`"; "not a definition" ]
    "var 0..3: x;\n\
     var bool: b;\n\
     constraint int_lin_le_reif([1,1],[x,b],2,b);\n\
     solve satisfy;\n";
  (* The degenerate cases. `x <= y` is entailed by the declared domains, so this is not
     a reification at all: [Encoding]'s doors refuse such a condition by name, and
     compile answers with a unit row fixing the reifier rather than propagating the
     exception. The two run_model lanes below are what check the ANSWER. *)
  expect_accepted "accept: a condition the declared domains entail fixes the reifier"
    "var 0..1: x;\n\
     var 2..3: y;\n\
     var bool: b;\n\
     constraint int_le_reif(x,y,b);\n\
     solve satisfy;\n";
  expect_accepted "accept: a condition the declared domains refute fixes the reifier"
    "var 2..3: x;\n\
     var 0..1: y;\n\
     var bool: b;\n\
     constraint int_le_reif(x,y,b);\n\
     solve satisfy;\n";
  expect_accepted "accept: an equality the declared domains settle fixes the reifier"
    "var 1..1: x;\n\
     var 1..1: y;\n\
     var bool: b;\n\
     constraint int_eq_reif(x,y,b);\n\
     solve satisfy;\n"

(* --------------------------------------------------- M4-T3: array_int_element *)

(* THE BRUTE-FORCE ORACLE, and the distinction lib/core/interval.ml's own tests make
   between equality and containment.

   Every total assignment over the DECLARED box is enumerated and judged by
   [Model.check_assignment] -- which is written from docs/SPEC.md and from nothing in
   lib/core/prop/, so it cannot agree with the propagator by construction -- and the
   survivors are projected back onto each variable. That projection is the
   domain-consistent closure of the WHOLE model.

   For a model whose only constraint is the element, the closure and the propagator's
   fixpoint must be EQUAL: lib/core/prop/element.ml declares [Domain], and D-0059 is
   explicit that the tag is a claim the code is held to. With a second constraint in the
   model, propagation to a fixpoint is not global domain consistency and only CONTAINMENT
   is claimed -- asserting equality there would be asserting something false about
   propagation in general rather than about this propagator. *)
let closure_and_fixpoint src =
  let m = build src in
  let c = Compile.compile m in
  (* M6-T8 (D-0091): the D-0026 agreement check forces every justification at push
     time, and element needs a proof started for its ids; the CLI always has one. *)
  Baguette_proof.Encoding.start_proof c.Compile.encoding
    (Baguette_proof.Writer.create (open_out "/dev/null"));
  let n = M.nvars m in
  let decl = Array.init n (fun i -> Store.get c.Compile.store (Var.of_int i)) in
  let acc = Array.make n [] in
  let values = Array.make n 0 in
  let rec go i =
    if i = n then (
      if M.check_assignment m values then
        Array.iteri
          (fun k v -> if not (List.mem v acc.(k)) then acc.(k) <- v :: acc.(k))
          values)
    else
      Domain.iter
        (fun v ->
          values.(i) <- v;
          go (i + 1))
        decl.(i)
  in
  go 0;
  let fixpoint =
    match Engine.propagate c.Compile.engine c.Compile.store with
    | Engine.Conflict _ -> None
    | Engine.Fixpoint ->
        Some
          (Array.init n (fun i ->
               Domain.to_list (Store.get c.Compile.store (Var.of_int i))))
  in
  (Array.map (List.sort compare) acc, fixpoint, c, m)

let show l = String.concat "," (List.map string_of_int l)

let test_element_oracle () =
  (* Exact: the element is the whole model, so the fixpoint IS the closure. `c`'s
     projection is {3, 5, 7} -- two interior HOLES, at 4 and 6, which a bounds-consistent
     element would not punch. That is the assertion D-0059 says starts separating the
     Bounds and Domain tags, and a propagator that only pushed bounds reddens here. *)
  let closure, fixpoint, _, _ =
    closure_and_fixpoint
      "var 1..4: i;\n\
       var 0..9: c;\n\
       constraint array_int_element(i, [3, 7, 3, 5], c);\n\
       solve satisfy;\n"
  in
  (match fixpoint with
  | None -> check "element (a): the single-constraint scene is satisfiable" false
  | Some f ->
      check "element (a): index -- fixpoint EQUALS the domain-consistent closure"
        (List.equal Int.equal f.(0) closure.(0));
      if not (List.equal Int.equal f.(1) closure.(1)) then
        fail "element (a): result -- fixpoint EQUALS the domain-consistent closure"
          (Printf.sprintf "closure {%s}, fixpoint {%s}" (show closure.(1)) (show f.(1)))
      else
        check "element (a): result -- fixpoint EQUALS the domain-consistent closure" true;
      check
        "element (a): and the closure really has interior holes, so the scene is one a \
         Bounds propagator would fail"
        (List.equal Int.equal closure.(1) [ 3; 5; 7 ]));
  (* Exact, and empty: every array value is outside c's declared range, so the closure is
     empty and the propagator must refute rather than merely narrow. *)
  let closure, fixpoint, _, _ =
    closure_and_fixpoint
      "var 1..3: i;\n\
       var 0..4: c;\n\
       constraint array_int_element(i, [7, 8, 9], c);\n\
       solve satisfy;\n"
  in
  check "element (a): the closure of the out-of-range scene is empty" (closure.(0) = []);
  check "element (a): and the propagator reports the conflict, not a narrowing"
    (fixpoint = None);
  (* Containment only: a second constraint is in the model. *)
  let closure, fixpoint, _, _ =
    closure_and_fixpoint
      "var 1..4: i;\n\
       var 0..9: c;\n\
       constraint array_int_element(i, [3, 7, 3, 5], c);\n\
       constraint int_le(c, 4);\n\
       solve satisfy;\n"
  in
  match fixpoint with
  | None -> check "element (a): the two-constraint scene is satisfiable" false
  | Some f ->
      check "element (a): index -- the fixpoint CONTAINS the closure (two constraints)"
        (List.for_all (fun v -> List.mem v f.(0)) closure.(0));
      check "element (a): result -- the fixpoint CONTAINS the closure (two constraints)"
        (List.for_all (fun v -> List.mem v f.(1)) closure.(1))

(* M4-T3's obligation (d): the index really is a VIEW.

   D-0058 bought exactly one property and this is it -- there is no auxiliary variable
   between the propagator and the index, so a value-level pruning lands in the index's
   OWN domain with no channelling step at which to lose it. Two independent assertions,
   because each fails differently:

   1. the store holds exactly the model's variables. An auxiliary [p = i - 1] would be a
      third one, and [Store.n_vars] would say so.
   2. the pruning is an interior HOLE in `i`. A channelled auxiliary could carry the two
      BOUNDS back to `i`, so a test that only checked lo/hi would pass against the shape
      D-0058 rejected; a hole is what a bounds-consistent channel cannot carry, which is
      why this is the assertion and not the bounds. *)
let test_element_view () =
  let src =
    "var 1..4: i;\n\
     var 0..9: c;\n\
     constraint array_int_element(i, [3, 7, 3, 5], c);\n\
     constraint int_le(c, 4);\n\
     solve satisfy;\n"
  in
  let m = build src in
  let c = Compile.compile m in
  (* M6-T8 (D-0091): the D-0026 agreement check forces every justification at push
     time, and element needs a proof started for its ids; the CLI always has one. *)
  Baguette_proof.Encoding.start_proof c.Compile.encoding
    (Baguette_proof.Writer.create (open_out "/dev/null"));
  check "element (d): the model has exactly two variables" (M.nvars m = 2);
  check
    "element (d): and the store holds exactly those -- no auxiliary for the shifted \
     index (D-0058)"
    (Store.n_vars c.Compile.store = M.nvars m);
  (match Engine.propagate c.Compile.engine c.Compile.store with
  | Engine.Conflict _ -> check "element (d): the scene propagates without conflict" false
  | Engine.Fixpoint ->
      let d = Store.get c.Compile.store (Var.of_int 0) in
      check "element (d): the index keeps both ends" (Domain.lo d = 1 && Domain.hi d = 3);
      check "element (d): and the pruning is an interior HOLE in the index's OWN domain"
        (Domain.is_hole d 2);
      check "element (d): every trail entry names a model variable, never a third one"
        (List.for_all
           (fun (e : Store.entry) -> Var.to_int e.Store.var < M.nvars m)
           (Store.For_tests.trail_entries c.Compile.store)));
  check
    "element (d): the propagator declares DOMAIN consistency, and the oracle holds it to \
     it (D-0059)"
    (Baguette_core.Element.consistency = Baguette_core.Propagator.Domain)

let test_element_shape () =
  let three body =
    Printf.sprintf "var 1..3: i;\nvar 0..3: c;\n%s\nsolve satisfy;\n" body
  in
  let n, _ = instances_and_rows (three "constraint array_int_element(i, [1,2,3], c);") in
  check "element: one instance for one array_int_element" (n = 1);
  (* A constant index never reaches the propagator: compile.ml decomposes it to the
     int_eq shape, which is TWO Linear instances (D-0011) and no element at all. *)
  let n, _ = instances_and_rows (three "constraint array_int_element(2, [1,2,3], c);") in
  check
    "element: a constant index decomposes to int_eq -- two Linear instances, no element \
     instance"
    (n = 2);
  let n, rows =
    instances_and_rows (three "constraint array_int_element(4, [1,2,3], c);")
  in
  check "element: an out-of-range constant index is one ground row" (n = 1 && rows >= 1)

(* M4-T8 obligation (d): D-0064's level rule, demonstrated rather than asserted.

   A bound the ROOT fixpoint sets stays citable via [Explanation.Defining] at any
   search depth; one a DECISION sets is not, and lib/core/prop/element.ml's
   [established_at_root] is the per-literal check that draws that line (mirroring
   lib/core/prop/alldiff.ml:179's function of the same name -- alldiff.ml is
   read-only to this task, so this is element.ml's own copy, not a shared one).

   The check below reads the forced [Explanation.Combine]'s own summand list rather
   than going through [Search.rests_on_a_clause]: that function answers a narrower
   question ("would a root-conflict CLOSE its own pol"), and a [Defining] OMITTED
   (scene B, below) looks identical to it as "no Clause present either" -- both give
   [false] -- so it cannot tell "omitted" from "cancelled". Looking for the actual
   [Defining (_, Lit.le "c" 2)] summand is the direct question this test asks.

   Both scenes are the IDENTICAL model -- test/models/element_moved_unsat.fzn's own
   source, restated -- and reach the identical conflict; what differs is only the LEVEL
   it is reached at. [established_at_root] does not care whether a genuine decision
   literal sits on the trail, only where the support that moved the bound was pushed
   (lib/core/store.ml's [level_of_index]), so scene B pushes one bare level with
   [Store.new_level] before propagating and never resolves it -- the cheapest honest way
   to make every trail entry this run produces belong to level 1 rather than level 0,
   without hand-building a [Reason.justified] this test does not otherwise need. *)

(* A live proof writer, so [Encoding.at_least_one_id] and friends have an id to hand
   back when the conflict's explanation is forced -- without one, [Element]'s [need]
   raises exactly as it should (see its own comment), which is right for a
   propagate-only test elsewhere but not for one that deliberately forces the
   derivation here. The temp file is discarded; nothing about this test reads it back,
   only the constraint ids [start_proof] mints as a side effect of writing it. *)
let with_proof m f =
  let c = Compile.compile m in
  let dir = Filename.temp_file "baguette_el_lvl" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let oc = open_out (Filename.concat dir "p.pbp") in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof c.Compile.encoding writer;
  let result = f c in
  close_out oc;
  (try Sys.remove (Filename.concat dir "p.pbp") with _ -> ());
  (try Sys.rmdir dir with _ -> ());
  result

(* Whether the conflict's own top-level combine cites [Explanation.Defining] on
   exactly the literal this scene's residue would cancel: [c]'s moved upper bound,
   "c <= 2". Top level only -- residue_cancel's summands land directly in
   [no_position_conflict]'s own [Combine], never nested inside a [Term]. *)
let cites_defining_le (e : Baguette_core.Explanation.t) ~name ~bound =
  match Baguette_core.Explanation.force e with
  | Baguette_core.Explanation.Combine { divisor = _; _ } as c_ ->
      let summands = Baguette_core.Explanation.summands_list c_ in
      List.exists
        (function
          | Baguette_core.Explanation.Defining (_, l) ->
              Baguette_proof.Lit.equal l (Baguette_proof.Lit.le name bound)
          | _ -> false)
        summands
  | _ -> false

let test_element_defining_level_rule () =
  let src_a =
    "var 1..2: i;\n\
     var 1..2: j;\n\
     var 0..9: c;\n\
     constraint array_int_element(i, [1, 2], c);\n\
     constraint array_int_element(j, [3, 4], c);\n\
     solve satisfy;\n"
  in
  let m_a = build src_a in
  with_proof m_a (fun ca ->
      match Engine.propagate ca.Compile.engine ca.Compile.store with
      | Engine.Conflict c ->
          check
            "element (d) scene A: at the ROOT, `conclusion UNSAT`'s own derivation cites \
             Defining(c <= 2) -- the moved bound IS cancelled exactly"
            (cites_defining_le c.Store.c_why ~name:"c" ~bound:2)
      | Engine.Fixpoint ->
          check "element (d) scene A: the root scene is UNSAT, not a fixpoint" false);
  let m_b = build src_a in
  with_proof m_b (fun cb ->
      Store.new_level cb.Compile.store;
      match Engine.propagate cb.Compile.engine cb.Compile.store with
      | Engine.Conflict c ->
          check
            "element (d) scene B: the IDENTICAL conflict, reached one level deeper, does \
             NOT cite Defining(c <= 2) -- a bound this run only ever set at level 1 is \
             not cited, D-0064's level rule holding exactly where scene A shows it not \
             holding"
            (not (cites_defining_le c.Store.c_why ~name:"c" ~bound:2))
      | Engine.Fixpoint ->
          check "element (d) scene B: the scene is UNSAT one level deeper too" false)

(* ----------------------------------------- 5b. M7-T2: the annotation, HONOURED

   docs/SPEC.md 3.4 says a search annotation MUST be honoured when present. Until M7-T2
   the only way to honour it was to refuse the model; now it is implemented, and
   "implemented" is a claim about WHICH VARIABLE GETS BRANCHED ON, not about the answer.
   Two strategies that agree on every test are not tested -- a solver that ignored the
   annotation entirely would pass a suite that only checked answers, because the answer
   set does not depend on the order at all.

   So every assertion here is on the DECISION: [Compile.t.order] is called directly with
   the store and a candidate array, and its [d_var] / [d_split] / [d_high_first] are
   asserted. *)

let decision_of ?cands src =
  let m = build src in
  let c = Compile.compile m in
  let order =
    match c.Compile.order with
    | Some o -> o
    | None -> failwith "decision_of: this model was expected to carry a search annotation"
  in
  let cands =
    match cands with
    | Some idxs -> Array.of_list (List.map Var.of_int idxs)
    | None -> Search.unfixed c.Compile.store
  in
  (* M7-T12: every value choice this file exercises is a [Split]; [as_split] says so
     rather than letting an [Assign] be silently mis-read. *)
  (m, c, Search.as_split (order c.Compile.store cands))

(* The scene for obligation (a). Two variables that every strategy can tell apart:

     wide   0..7   declared first, WIDEST domain
     narrow 0..1   declared second, NARROWEST domain

   input_order must pick [wide] (it is first in the annotation's array); first_fail must
   pick [narrow] (its domain has 2 values against 8). The two provably disagree, on the
   same model, differing in one token of the annotation. Neither constraint prunes, so
   both variables are still unfixed when the order is asked. *)
let scene ?(vars = "wide,narrow") ?(vsel = "input_order") ?(valsel = "indomain_min") () =
  Printf.sprintf
    "var 0..7: wide;\n\
     var 0..1: narrow;\n\
     constraint int_le(wide,7);\n\
     constraint int_le(narrow,1);\n\
     solve :: int_search([%s],%s,%s,complete) satisfy;\n"
    vars vsel valsel

let test_search_annotations () =
  print_endline "";
  (* --- (a) the variable choice. The two strategies disagree, and each is right. *)
  let _, _, d_in = decision_of (scene ~vsel:"input_order" ()) in
  let _, _, d_ff = decision_of (scene ~vsel:"first_fail" ()) in
  check "(a) input_order picks the FIRST variable of the annotation array (wide)"
    (Var.to_int d_in.Search.d_var = 0);
  check "(a) first_fail picks the SMALLEST-domain variable (narrow)"
    (Var.to_int d_ff.Search.d_var = 1);
  check "(a) ... and those are different variables, on one and the same model"
    (Var.to_int d_in.Search.d_var <> Var.to_int d_ff.Search.d_var);
  (* input_order reads the ANNOTATION's order, not declaration order. This is the
     assertion that fails if [phase.p_vars] is ever rebuilt from the store instead of
     from the array the annotation wrote: with the array reversed, input_order must
     follow it, and first_fail must NOT move. *)
  let _, _, d_in_rev = decision_of (scene ~vars:"narrow,wide" ~vsel:"input_order" ()) in
  let _, _, d_ff_rev = decision_of (scene ~vars:"narrow,wide" ~vsel:"first_fail" ()) in
  check "(a) input_order follows the ARRAY order, not declaration order"
    (Var.to_int d_in_rev.Search.d_var = 1);
  check "(a) ... while first_fail is indifferent to it"
    (Var.to_int d_ff_rev.Search.d_var = 1);
  (* --- (a) the value choice, on the SAME variable, so only the split can differ.
     indomain_min splits at lo and takes the low side first (that branch fixes x = lo);
     indomain_max splits at hi-1 and takes the HIGH side first (that branch fixes
     x = hi). Both halves have to move: "the same split, other side first" would be a
     different strategy, and asserting only [d_high_first] would not see it. *)
  let _, _, d_min = decision_of (scene ~vars:"wide" ~valsel:"indomain_min" ()) in
  let _, _, d_max = decision_of (scene ~vars:"wide" ~valsel:"indomain_max" ()) in
  check "(a) indomain_min splits at lo, low side first"
    (Var.to_int d_min.Search.d_var = 0
    && d_min.Search.d_split = 0 && not d_min.Search.d_high_first);
  check "(a) indomain_max splits at hi-1, HIGH side first"
    (Var.to_int d_max.Search.d_var = 0
    && d_max.Search.d_split = 6 && d_max.Search.d_high_first);
  check "(a) ... so the two value choices really do differ on the same variable"
    (d_min.Search.d_split <> d_max.Search.d_split
    && d_min.Search.d_high_first <> d_max.Search.d_high_first);

  (* --- (b) seq_search composes: the SECOND annotation is consulted only once the
     first has no unfixed variable left.

     The phases are given in the order [b] then [a], against declaration order [a] then
     [b], so "consult the first phase" and "take the lowest-indexed variable" give
     different answers and the assertion can tell them apart. The candidate array is the
     handle: [order] is documented to receive the UNFIXED variables, so dropping b from
     it is exactly the state "b is fixed", with no store surgery and nothing faked about
     what the order sees. *)
  let seq_src =
    "var 0..3: a;\n\
     var 0..3: b;\n\
     var 0..3: spare;\n\
     constraint int_le(a,3);\n\
     constraint int_le(b,3);\n\
     constraint int_le(spare,3);\n\
     solve :: \
     seq_search([int_search([b],input_order,indomain_min,complete),int_search([a],input_order,indomain_min,complete)]) \
     satisfy;\n"
  in
  let _, _, d1 = decision_of ~cands:[ 0; 1; 2 ] seq_src in
  check "(b) seq_search takes the FIRST phase while it still has an unfixed variable (b)"
    (Var.to_int d1.Search.d_var = 1);
  let _, _, d2 = decision_of ~cands:[ 0; 2 ] seq_src in
  check "(b) ... and only then the second phase (a)" (Var.to_int d2.Search.d_var = 0);
  (* And the fallback, which is the part of SPEC 3.4 that has to be written down: a
     variable no annotation mentions still has to be branched on, so when every phase is
     exhausted the order is [spec_order]. `spare` is in neither phase. *)
  let _, _, d3 = decision_of ~cands:[ 2 ] seq_src in
  check "(b) a variable no phase mentions falls back to SPEC 3.4's default"
    (Var.to_int d3.Search.d_var = 2 && d3.Search.d_split = 0 && not d3.Search.d_high_first);
  (* M6-T13/D-0087: the STAGED form [Search.dfs] now asks first must give the decision the
     full order gives on [Search.unfixed] -- in each of the three states above, built here
     by declaring a variable as a singleton rather than by trimming the candidate array,
     because the staged form reads the STORE and has no candidate array to trim. And it
     must exist at all: a [sequence] order with no staged form would still be correct, but
     every node would pay for every variable again, which is the regression this row
     removed, so its absence is a failure and not a fallback. *)
  let staged_agrees label ~a ~b ~expect ~want =
    let src =
      Printf.sprintf
        "var %s: a;\n\
         var %s: b;\n\
         var 0..3: spare;\n\
         constraint int_le(spare,3);\n\
         solve :: \
         seq_search([int_search([b],input_order,indomain_min,complete),int_search([a],input_order,indomain_min,complete)]) \
         satisfy;\n"
        a b
    in
    let c = Compile.compile (build src) in
    let store = c.Compile.store in
    let order = Option.get c.Compile.order in
    let full = Search.as_split (order store (Search.unfixed store)) in
    match Search.staged_of order with
    | None -> check (label ^ ": a seq_search order carries its staged form") false
    | Some st ->
        let ok =
          match (expect, st store) with
          | `Phase, Some ch -> Search.as_split ch = full
          (* D-0376: once every phase is exhausted the staged form answers the default
             fallback itself, off the store's unfixed set ([Search.spec_order_unfixed]),
             where it returned [None] and [dfs] built [unfixed store] for the full order;
             it must give the full order's decision, which is checked here *)
          | `Fallback, Some ch -> Search.as_split ch = full
          | _ -> false
        in
        check
          (label ^ ": the staged form agrees with the full order on [unfixed]")
          (ok && Var.to_int full.Search.d_var = want)
  in
  staged_agrees "(M6-T13) first phase live" ~a:"0..3" ~b:"0..3" ~expect:`Phase ~want:1;
  staged_agrees "(M6-T13) first phase exhausted" ~a:"0..3" ~b:"2..2" ~expect:`Phase
    ~want:0;
  staged_agrees "(M6-T13) every phase exhausted" ~a:"1..1" ~b:"2..2" ~expect:`Fallback
    ~want:2

(* --- (c) and its break. Changing the search changes the TREE and therefore the PROOF,
   so the annotation's real test is the checker.

   The models branch (2x + 2y = 5 is UNSAT by parity, which bounds propagation cannot
   see, so the refutation is the search's and not the root's), and each is run under the
   annotation it carries.

   THE BREAK. The hazard [Search.sequence] introduces is that a phase names variables by
   index and does not itself know which are still unfixed: drop the filter against the
   candidate array and the order hands back a decision on an ALREADY FIXED variable. That
   is not a worse search, it is an unsound proof -- the push is not narrowing, so the
   two child nogoods no longer resolve on one literal. [bad_order] is that mistake made
   deliberately, and the checker must refuse the result. *)
let test_search_annotated_proofs () =
  print_endline "";
  let parity_unsat vsel valsel =
    Printf.sprintf
      "var 0..3: x;\n\
       var 0..3: y;\n\
       constraint int_lin_eq([2,2],[x,y],5);\n\
       solve :: int_search([x,y],%s,%s,complete) satisfy;\n"
      vsel valsel
  in
  run_model ~title:"(c) annotated UNSAT: input_order + indomain_min"
    ~src:(parity_unsat "input_order" "indomain_min");
  run_model ~title:"(c) annotated UNSAT: input_order + indomain_max"
    ~src:(parity_unsat "input_order" "indomain_max");
  run_model ~title:"(c) annotated UNSAT: first_fail + indomain_max"
    ~src:(parity_unsat "first_fail" "indomain_max");
  run_model ~title:"(c) annotated SAT: 2x + 2y = 6 under indomain_max"
    ~src:
      "var 0..3: x;\n\
       var 0..3: y;\n\
       constraint int_lin_eq([2,2],[x,y],6);\n\
       solve :: int_search([y,x],input_order,indomain_max,complete) satisfy;\n";
  run_model ~title:"(c) annotated UNSAT under seq_search, two phases"
    ~src:
      "var 0..3: x;\n\
       var 0..3: y;\n\
       constraint int_lin_eq([2,2],[x,y],5);\n\
       solve :: \
       seq_search([int_search([y],input_order,indomain_max,complete),int_search([x],first_fail,indomain_min,complete)]) \
       satisfy;\n";
  (* The break. [bad_order] is [Search.sequence] with its liveness filter removed: it
     returns the first variable of the phase whatever its domain now is. *)
  (* --- BREAK 1: the order itself. [Search.branch] holds the decision contract -- a
     split must lie in [lo, hi) so that BOTH branches strictly narrow -- and an order
     that hands back an already-fixed variable violates it. This is where a mis-order is
     caught, and it is caught BEFORE the proof: the run raises rather than emitting a
     tree the checker would have to judge.

     That is the honest finding and it is why BREAK 2 exists as well. Search order is
     not a soundness property -- any tree that partitions is refutable, so an order that
     merely chooses BADLY produces a different proof that veripb still accepts. What
     veripb can catch is a proof line that does not follow, so BREAK 2 corrupts one. *)
  let fired = ref false in
  let bad_order (store : Store.t) (cands : Var.t array) =
    if !fired then Search.spec_order store cands
    else (
      fired := true;
      let v = Var.of_int 0 in
      let d = Store.get store v in
      Search.Split { Search.d_var = v; d_split = Domain.lo d; d_high_first = false })
  in
  let colouring ann =
    Printf.sprintf
      "var 2..2: x;\n\
       var 0..1: a;\n\
       var 0..1: b;\n\
       var 0..1: c;\n\
       constraint int_le(x,2);\n\
       constraint int_ne(a,b);\n\
       constraint int_ne(b,c);\n\
       constraint int_ne(a,c);\n\
       solve :: %s satisfy;\n"
      ann
  in
  let ann_min = "int_search([a,b,c],input_order,indomain_min,complete)" in
  let ann_max = "int_search([a,b,c],input_order,indomain_max,complete)" in
  (match
     try
       run_model_with ~order:bad_order ~title:"(c) BREAK 1 (should not be reached)"
         ~src:(colouring ann_min) ();
       `No_raise
     with Invalid_argument msg -> `Raised msg
   with
  | `Raised msg ->
      check "(c) BREAK 1: a decision on an already-fixed variable is REFUSED, by name"
        (contains ~needle:"Search.branch" msg
        && contains ~needle:"outside" msg
        && contains ~needle:"strictly narrow" msg)
  | `No_raise ->
      fail "(c) BREAK 1: a decision on an already-fixed variable is REFUSED, by name"
        "the run completed; the decision contract did not fire");

  (* --- BREAK 2: the checker, over the annotated tree's OWN proof, and over a
     SATISFIABLE model -- which is the whole design of this lane.

     Measured while writing it, on the annotated UNSAT models above: with the database
     already contradictory, veripb 3.0.2 ACCEPTS a `rup` clause with a literal removed
     and ACCEPTS one with a literal's polarity flipped. That is the same vacuity D-0053
     records for `red`, here for `rup`: everything is RUP once the database is
     contradictory, so a break lane over an UNSAT model tests nothing. The model below is
     SAT, and it backtracks before it succeeds (indomain_max tries the value the
     disequalities refuse), so its proof carries real decision nogoods that the final
     `sol` has to be consistent with.

     The mutation flips the polarity of the single literal in a UNIT nogood. Removing a
     literal instead was measured and is NOT enough even here -- both weakenings this
     lane tried were still RUP-derivable. The assertion is on the checker's WORDING at
     full strength (CLAUDE.md: an exit status cannot tell a judgement from a parse
     error). *)
  let backtracking_sat ann =
    Printf.sprintf
      "var 0..2: a;\n\
       var 0..2: b;\n\
       constraint int_lin_le([1,1],[a,b],2);\n\
       constraint int_lin_le([-1,-1],[a,b],-2);\n\
       constraint int_ne(a,b);\n\
       constraint int_ne(a,2);\n\
       solve :: %s satisfy;\n"
      ann
  in
  let flip_a_unit_nogood lines =
    let flipped = ref false in
    let flip line =
      match String.split_on_char ' ' line with
      | [ id; "rup"; "+1"; lit; ">="; "1"; ";" ] when not !flipped ->
          flipped := true;
          let lit' =
            if String.length lit > 0 && lit.[0] = '~' then
              String.sub lit 1 (String.length lit - 1)
            else "~" ^ lit
          in
          String.concat " " [ id; "rup"; "+1"; lit'; ">="; "1"; ";" ]
      | _ -> line
    in
    (* Last such line, not the first: the earlier units are the ones the search has
       already resolved away, and the final one is the one the solution must respect. *)
    List.rev (List.map flip (List.rev lines))
  in
  run_model_with ~title:"(c) annotated UNSAT: graph colouring under indomain_max"
    ~src:(colouring ann_max) ();
  let ann_ab_max = "int_search([a,b],input_order,indomain_max,complete)" in
  run_model_with ~title:"(c) annotated SAT that backtracks first, under indomain_max"
    ~src:(backtracking_sat ann_ab_max) ();
  run_model_with ~expect_reject:true ~mutate:flip_a_unit_nogood
    ~title:"(c) BREAK 2: a unit nogood of the annotated tree, flipped, is REFUSED"
    ~src:(backtracking_sat ann_ab_max) ()

(* -------------------------------------------- set domains: the holes, in the .opb *)

(* M7-T11 / D-0072 test (c). Asserted on the EMITTED ARTEFACT -- the text
   [Encoding.write_opb] produces, which is byte-for-byte the .opb the CLI writes and
   the checker reads -- and not on a counter, because a counter that says "2 holes" is
   satisfied by two rows of the wrong polarity.

   THE POLARITY IS THE WHOLE POINT. PROOF-FORMAT section 3 fixes the ladder as

     +1 ~x_ge_(v+1) +1 x_ge_v >= 1        x >= v+1 -> x >= v      (downward)

   and `x = h` is `x >= h` AND NOT `x >= h+1`, so the row that forbids it is the
   MIRROR of the rung at the same value:

     +1 ~x_ge_h +1 x_ge_(h+1) >= 1        x >= h -> x >= h+1      (upward)

   Writing the ladder's own direction there would be implied by the ladder and forbid
   nothing, leaving the .opb a relaxation of the declared domain -- and veripb would
   then happily verify refutations of a model nobody wrote. So both rows are matched
   literally, and the ladder rows are matched too, so that a change which collapsed the
   two into one shape could not pass. *)
let opb_text src =
  let c = Compile.compile (build src) in
  let file = Filename.temp_file "baguette_holes" ".opb" in
  let oc = open_out file in
  Encoding.write_opb c.Compile.encoding oc;
  close_out oc;
  let ic = open_in file in
  let n = in_channel_length ic in
  let text = really_input_string ic n in
  close_in ic;
  Sys.remove file;
  (c, text)

let contains hay needle =
  let nh = String.length hay and nn = String.length needle in
  let rec go i = i + nn <= nh && (String.sub hay i nn = needle || go (i + 1)) in
  nn = 0 || go 0

let test_set_domain_holes () =
  let c, text = opb_text "var {1,3,5}: x;\nconstraint int_le(x,5);\nsolve satisfy;\n" in
  check "M7-T11: the hull's ladder rung at 2 is in the .opb, DOWNWARD"
    (contains text "+1 ~x_ge_3 +1 x_ge_2 >= 1");
  check "M7-T11: the hole at 2 is in the .opb, UPWARD -- the mirror of that rung"
    (contains text "+1 ~x_ge_2 +1 x_ge_3 >= 1");
  check "M7-T11: the hole at 4 is in the .opb, UPWARD"
    (contains text "+1 ~x_ge_4 +1 x_ge_5 >= 1");
  (* One clause per hole and nothing else: [Encoding.add_int_lin_ne] would have minted
     an auxiliary Boolean named `ne<n>` and two rows instead. Its absence is what makes
     "one clause per hole" a property of the artefact. *)
  check "M7-T11: a hole costs no auxiliary Boolean" (not (contains text "ne1_ge_1"));
  (* Hull 1..5 is 3 ladder rows; 2 holes are 2 more; the model row is 1. *)
  check "M7-T11: 3 ladder + 2 hole + 1 model row"
    (Encoding.For_tests.n_constraints c.Compile.encoding = 6);
  (* One [Ne] instance per hole, and one [Linear] for the model row (D-0011). *)
  check "M7-T11: one propagator instance per hole"
    (Engine.n_instances c.Compile.engine = 3);
  (* And a domain with no holes gains nothing: the mechanism is off unless asked for. *)
  let c2, text2 = opb_text "var 1..5: x;\nconstraint int_le(x,5);\nsolve satisfy;\n" in
  check "M7-T11: a range domain is unchanged -- 3 ladder + 1 model row"
    (Encoding.For_tests.n_constraints c2.Compile.encoding = 4
    && not (contains text2 "+1 ~x_ge_2 +1 x_ge_3 >= 1"))

(* M7-T18 / M7-T17 (D-0082): global_cardinality with CONSTANT counts, and no direct
   encoding for its scope.

   A constant count is [View.const k], and lib/core/prop/gcc.ml's header argues its
   counting row is the one-value variable's row with an empty ladder. That is checked
   here as the artefact rather than as the argument: the .opb a constant-count model
   writes is BYTE-IDENTICAL to the one its `var k..k` twin writes, and the twin is the
   form every M7-T16 lane was already built on. Same instance count, too, so the
   constant reaches the propagator rather than being decomposed away.

   And the M7-T16 stopgap stays gone: nothing in the gcc scope has a direct encoding,
   because derive-ahead no longer needs one to fire (M7-T17). *)
(* D-0260: a cover that repeats a value is MERGED by [Builder.merge_gcc_cover_repeats] before
   compile.ml sees it -- one occurrence per value for gcc.ml, and every later count tied to
   the first one's by an [Int_lin_eq] with [c_id = ""] -- and compile.ml refuses a repeated
   cover that reaches it anyway. The tie table of builder.ml's header, one scene per row. *)
let test_gcc_cover_repeats () =
  let decls =
    "var 0..3: x1;\n\
     var 0..3: x2;\n\
     var 0..3: x3;\n\
     var 0..3: a;\n\
     var 0..3: b;\n\
     var 0..3: c;\n"
  in
  let gcc cover counts =
    build
      (decls
      ^ Printf.sprintf
          "constraint fzn_global_cardinality([x1,x2,x3],%s,%s);\nsolve satisfy;\n" cover
          counts)
  in
  let idx m name =
    let r = ref (-1) in
    for i = 0 to M.nvars m - 1 do
      if String.equal (M.var m i).M.v_name name then r := i
    done;
    !r
  in
  let gccs m =
    List.filter_map
      (fun (k : M.constr) ->
        match k.M.k with
        | M.Global_cardinality (_, cover, counts) -> Some (cover, counts)
        | _ -> None)
      m.M.constraints
  in
  let ties m =
    List.filter_map
      (fun (k : M.constr) ->
        match k.M.k with
        | M.Int_lin_eq (ts, r) when k.M.c_id = "" -> Some (ts, r)
        | _ -> None)
      m.M.constraints
  in
  let m = gcc "[2,2,2]" "[a,b,c]" in
  let ia = idx m "a" and ib = idx m "b" and ic = idx m "c" in
  check "D-0260: a cover [2,2,2] reaches compile.ml as the cover [2] with the first count"
    (gccs m = [ ([| 2 |], [ M.Var ia ]) ]);
  check "D-0260: ... and the two later counts are tied to it, var to var"
    (ties m = [ ([ (1, ia); (-1, ib) ], 0); ([ (1, ia); (-1, ic) ], 0) ]);
  let m = gcc "[1,2,1]" "[a,b,a]" in
  check "D-0260: the same count variable twice for one value needs no tie"
    (gccs m = [ ([| 1; 2 |], [ M.Var (idx m "a"); M.Var (idx m "b") ]) ] && ties m = []);
  let m = gcc "[1,1]" "[a,2]" in
  check "D-0260: a variable and a constant count: the tie a = 2"
    (ties m = [ ([ (1, idx m "a") ], 2) ]);
  let m = gcc "[1,1]" "[2,a]" in
  check "D-0260: a constant and a variable count: the tie a = 2"
    (ties m = [ ([ (1, idx m "a") ], 2) ]);
  let m = gcc "[1,1]" "[2,2]" in
  check "D-0260: two equal constant counts: no tie, the cover [1] with the count 2"
    (gccs m = [ ([| 1 |], [ M.Const 2 ]) ] && ties m = []);
  let m = gcc "[1,1]" "[1,2]" in
  check "D-0260: two different constant counts: the false row 0 = 1" (ties m = [ ([], 1) ]);
  let m = gcc "[1,2,3]" "[a,b,c]" in
  check "D-0260: a cover with no repeat comes back PHYSICALLY unchanged"
    (F.Builder.normalise_gcc m == m && ties m = []);
  (* The guard: a model built by other means, with the repeat put back after the
     builder's normalisation, is refused with a position rather than compiled. *)
  let m = gcc "[1,2,3]" "[a,b,c]" in
  let repeated =
    {
      m with
      M.constraints =
        List.map
          (fun (k : M.constr) ->
            match k.M.k with
            | M.Global_cardinality (xs, _, counts) ->
                { k with M.k = M.Global_cardinality (xs, [| 1; 1; 3 |], counts) }
            | _ -> k)
          m.M.constraints;
    }
  in
  match Compile.compile repeated with
  | exception F.Error.Error e ->
      check "D-0260: compile.ml refuses a repeated cover value that reaches it"
        (contains (F.Error.to_string e) "the cover names the same value more than once")
  | exception exn -> fail "D-0260: the guard" ("raised: " ^ Printexc.to_string exn)
  | _ -> fail "D-0260: the guard" "a repeated cover value was compiled"

let test_gcc_constant_counts () =
  let body =
    "var 1..3: x1;\n\
     var 1..3: x2;\n\
     var 1..3: x3;\n\
     var 1..3: x4;\n\
     constraint int_lin_le([1,1],[x1,x2],4);\n"
  in
  let const_src =
    body
    ^ "constraint fzn_global_cardinality([x1,x2,x3,x4],[1,2,3],[1,1,2]);\n\
       solve satisfy;\n"
  in
  let twin_src =
    "var 1..1: n1;\nvar 1..1: n2;\nvar 2..2: n3;\n" ^ body
    ^ "constraint fzn_global_cardinality([x1,x2,x3,x4],[1,2,3],[n1,n2,n3]);\n\
       solve satisfy;\n"
  in
  match (opb_text const_src, opb_text twin_src) with
  | exception Baguette_flatzinc.Error.Error _ ->
      check "M7-T18: a constant gcc count is accepted (it was refused until M7-T18)" false
  | (c, text), (c', text') ->
      check "M7-T18: a constant gcc count is accepted (it was refused until M7-T18)" true;
      check "M7-T18: the constant-count .opb is byte-identical to its var k..k twin's"
        (String.equal text text');
      check "M7-T18: ... and compiles to the same number of instances"
        (Engine.n_instances c.Compile.engine = Engine.n_instances c'.Compile.engine);
      check
        "M7-T17: no variable of the gcc scope has a direct encoding (the stopgap is gone)"
        (List.for_all
           (fun x -> not (Encoding.For_tests.has_direct c.Compile.encoding x))
           [ "x1"; "x2"; "x3"; "x4" ])

(* M4-T9 (D-0095): array_int_maximum / array_int_minimum and FlatZinc's int_max / int_min.

   Shape: n [Linear] rows plus ONE maxmin instance, and int_max(x, y, z) is the array form
   over [x, y] -- the same .opb byte for byte. Then the degenerate operands the front end
   lets through (a constant, a repeat, m inside its own array, a constant result, a
   ground model), each solved, re-checked against brute force (I-S1) and its proof
   checked. An empty array is refused with a position. *)
let test_maxmin () =
  let decl = "var 0..3: a;\nvar 0..3: b;\nvar 0..3: c;\nvar 0..3: m;\n" in
  let n, rows =
    instances_and_rows
      (decl ^ "constraint array_int_maximum(m,[a,b,c]);\nsolve satisfy;\n")
  in
  check "M4-T9: array_int_maximum over 3 is 3 linear rows + 1 maxmin instance" (n = 4);
  (* 3 ladders of 2 clauses each for a, b, c, m (4 x 2), 3 linear rows, and C_1..C_3. *)
  check
    (Printf.sprintf "M4-T9: ... and its .opb is ladders + 3 linear rows + C_1..C_3 (%d)"
       rows)
    (rows = (4 * 2) + 3 + 3);
  let _, t1 = opb_text (decl ^ "constraint int_max(a,b,m);\nsolve satisfy;\n")
  and _, t2 =
    opb_text (decl ^ "constraint array_int_maximum(m,[a,b]);\nsolve satisfy;\n")
  in
  check "M4-T9: int_max(a,b,m) writes the same .opb as array_int_maximum(m,[a,b])"
    (String.equal t1 t2);
  let _, t1 = opb_text (decl ^ "constraint int_min(a,b,m);\nsolve satisfy;\n")
  and _, t2 =
    opb_text (decl ^ "constraint array_int_minimum(m,[a,b]);\nsolve satisfy;\n")
  in
  check "M4-T9: int_min(a,b,m) writes the same .opb as array_int_minimum(m,[a,b])"
    (String.equal t1 t2);
  (* D-0083's rule for the result: an undomained `var int` maximum is bounded by the
     hull of its operands (measured need: 2010_filters_filter's objective). *)
  let inferred src =
    match build src with
    | exception Baguette_flatzinc.Error.Error _ -> None
    | m ->
        Array.to_list m.M.vars
        |> List.find_map (fun (v : M.var) ->
               if v.M.v_name = "r" then
                 match v.M.v_dom with M.Drange (l, u) -> Some (l, u) | _ -> None
               else None)
  in
  let ab = "var 1..3: a;\nvar 2..5: b;\nvar int: r;\n" in
  check "M4-T9 D-0083: an undomained maximum is inferred to the hull 2..5"
    (inferred (ab ^ "constraint array_int_maximum(r,[a,b]);\nsolve satisfy;\n")
    = Some (2, 5));
  check "M4-T9 D-0083: an undomained int_min is inferred to the hull 1..3"
    (inferred (ab ^ "constraint int_min(a,b,r);\nsolve satisfy;\n") = Some (1, 3));
  (match build (decl ^ "constraint array_int_maximum(m,[]);\nsolve satisfy;\n") with
  | exception Baguette_flatzinc.Error.Error _ ->
      check "M4-T9: an empty array is refused with a positioned error" true
  | _ -> check "M4-T9: an empty array is refused with a positioned error" false);
  List.iter
    (fun (title, body) ->
      run_model ~title:("M4-T9 " ^ title) ~src:(decl ^ body ^ "solve satisfy;\n"))
    [
      ( "max with a constant operand, SAT",
        "constraint array_int_maximum(m,[a,2]);\nconstraint int_le(a,1);\n" );
      ( "max with a constant operand, UNSAT",
        "constraint array_int_maximum(m,[a,2]);\nconstraint int_le(m,1);\n" );
      ( "min with a repeated operand",
        "constraint array_int_minimum(m,[a,a,b]);\n\
         constraint int_lin_le([-1],[m],-2);\n\
         constraint int_le(b,2);\n" );
      ( "m inside its own array",
        "constraint array_int_maximum(m,[m,a]);\nconstraint int_lt(m,a);\n" );
      ( "a constant result",
        "constraint array_int_maximum(3,[a,b,c]);\n\
         constraint int_lt(a,3);\n\
         constraint int_lt(b,3);\n" );
      ( "a constant result, UNSAT",
        "constraint array_int_minimum(2,[a,b]);\nconstraint int_lt(a,2);\n" );
      ("ground and false", "constraint array_int_maximum(3,[1,2]);\n");
      ("ground and true", "constraint array_int_minimum(1,[1,2]);\n");
      ( "max = min forces equality",
        "constraint array_int_maximum(m,[a,b,c]);\n\
         constraint array_int_minimum(m,[a,b,c]);\n\
         constraint int_ne(a,0);\n\
         constraint int_lin_le([1,1,1],[a,b,c],5);\n" );
    ]

(* ------------------------------------------------------------------------- main *)

(* ------------------------------------------------------------- M8-bits-encoding-T2 *)

(* Eligibility for the bits encoding is decided HERE, from the model's scopes, before
   any declaration (D-0130 section 3.4, D-0132 section 2.7). Width is
   [Encoding.wants_bits]; scope is [Compile.held_families]. These tests set the
   threshold and restore it, because every other test in this binary runs at the
   default and must keep seeing the order encoding. *)
let with_bits_above w f =
  let saved = (Encoding.For_tests.default ()).Encoding.bits_above in
  Encoding.For_tests.update_default (fun c -> { c with Encoding.bits_above = w });
  Fun.protect
    ~finally:(fun () ->
      Encoding.For_tests.update_default (fun c -> { c with Encoding.bits_above = saved }))
    f

let bits_scope_model =
  {|
var 0..9: a;
var 0..9: b;
var 0..9: c;
var 0..1: w;
var 0..9: n;
var 0..9: m;
var {1,3,5}: h;
var 0..9: e;
var 0..9: r;
var 0..9: s;
var bool: f;
var 0..9: q;
var 0..9: g;
var 0..9: cnt;
var 0..9: mx;
var 0..9: k;
constraint all_different_int([a, b]);
constraint int_lin_le([1, 1, 1], [a, b, c], 12);
constraint int_ne(n, 3);
constraint int_lin_ne([1, 1], [m, c], 4);
constraint int_lin_le([1, 1], [h, e], 7);
constraint int_eq_reif(r, s, f);
constraint bool2int(f, q);
constraint fzn_global_cardinality([g], [2], [cnt]);
constraint array_int_maximum(mx, [k, c]);
solve satisfy;
|}

let test_bits_eligibility () =
  with_bits_above (Some 0) (fun () ->
      let c = Compile.compile (build bits_scope_model) in
      let enc = c.Compile.encoding in
      let on = Encoding.is_bits enc in
      (* M8-bits-encoding-T3 (D-0134 section 6): int_ne / int_lin_ne hold nothing any
         more, so c (int_lin_ne, maxmin), n (int_ne) and m (int_lin_ne) go on bits. *)
      check "bits elig: c is released (int_lin_ne and maxmin, both T3)" (on "c");
      check "bits elig: e is eligible and goes on bits" (on "e");
      check "bits elig: a, b held by alldiff" ((not (on "a")) && not (on "b"));
      check "bits elig: w has width 1 and stays order by rule" (not (on "w"));
      check "bits elig: n (int_ne) and m (int_lin_ne) released by T3 and on bits"
        (on "n" && on "m");
      check "bits elig: h has holes and stays order" (not (on "h"));
      (* M8-bits-encoding-T3 continuation (D-0134 section 8): int_eq_reif holds nothing
         any more; r and s go on bits, f is a bool and stays order by rule. *)
      check "bits elig: r, s released by T3 (int_eq_reif) and on bits"
        (on "r" && on "s" && not (on "f"));
      (* D-0134 section 9: bool2int holds nothing either; q is posted as its two rows
         with a [Linear] each and goes on bits. *)
      check "bits elig: q released by T3 (bool2int) and on bits" (on "q");
      check "bits elig: g, cnt held by gcc" ((not (on "g")) && not (on "cnt"));
      (* M8-bits-encoding-T3 (D-0134 section 2.5): maxmin holds nothing any more. mx and
         k are named by nothing else and go on bits. *)
      check "bits elig: mx, k released by T3 and on bits" (on "mx" && on "k");
      let held = (Encoding.cost enc).Encoding.c_held_back in
      let n f = Option.value (List.assoc_opt f held) ~default:0 in
      check "bits elig: --stats counts the held-back per family"
        (n "alldiff" = 2
        && n "int_ne" = 0
        && n "holes" = 1
        && n "int_eq_reif" = 0
        && n "bool2int" = 0
        && n "gcc" = 2
        && n "maxmin" = 0);
      check "bits elig: exactly nine variables went on bits (e, mx, k, c, n, m, r, s, q)"
        ((Encoding.cost enc).Encoding.c_bits_vars = 9);
      check "bits elig: the maxmin scope posted ONE choice group of two selectors"
        ((Encoding.cost enc).Encoding.c_choices = 1
        && List.length
             (List.filter
                (fun x -> String.length x > 3 && String.sub x 0 3 = "$mx")
                (Encoding.For_tests.vars enc))
           = 2))

(* M8-bits-encoding-T3 (D-0134 sections 2.1, 2.5): the shape is chosen per SCOPE. A
   maxmin whose every variable stays on the order ladder (width <= 1 here) keeps
   D-0095's per-value rows at any W and registers no choice; one with a bits variable
   posts n selector rows and the clause, and its rows are those [Maxmin.selector_rows]
   spells -- the base coefficients, M_i = dhi(m) - dlo(x_i), and the right-hand side. *)
let test_bits_maxmin_shape () =
  with_bits_above (Some 0) (fun () ->
      let narrow =
        Compile.compile
          (build
             {|
var 0..1: m;
var 0..1: x;
var 0..1: y;
constraint array_int_maximum(m, [x, y]);
solve satisfy;
|})
      in
      check "bits maxmin: an all-order scope keeps the per-value rows, no choice"
        ((Encoding.cost narrow.Compile.encoding).Encoding.c_choices = 0
        && Encoding.n_bits_vars narrow.Compile.encoding = 0);
      let wide =
        Compile.compile
          (build
             {|
var 0..7: m;
var 2..7: x;
var 0..3: y;
constraint array_int_minimum(m, [x, y, 5]);
solve satisfy;
|})
      in
      let enc = wide.Compile.encoding in
      check "bits maxmin: a bits scope posts one group"
        ((Encoding.cost enc).Encoding.c_choices = 1);
      (* three linear rows + three selector rows + the clause, after six bound rows *)
      check "bits maxmin: 3 linear + 3 selector rows + 1 clause beside the bound rows"
        (Encoding.For_tests.n_constraints enc = 6 + 3 + 3 + 1);
      (* the minimum's first selector row is x - m + M b <= M, M = dhi(x) - dlo(m) = 7,
         which normalises (x = 2 + bits, m = bits) to a `>=` row whose selector
         coefficient is 7; y's is dhi(y) - dlo(m) = 3 and the constant operand's
         dhi(5) - dlo(m) = 5. *)
      let opb = Buffer.create 256 in
      let path = Filename.temp_file "bits_maxmin" ".opb" in
      let oc = open_out path in
      Encoding.write_opb enc oc;
      close_out oc;
      let ic = open_in path in
      (try
         while true do
           Buffer.add_string opb (input_line ic);
           Buffer.add_char opb '\n'
         done
       with End_of_file -> close_in ic);
      Sys.remove path;
      let text = Buffer.contents opb in
      let has needle =
        let n = String.length needle and t = String.length text in
        let rec go i = i + n <= t && (String.sub text i n = needle || go (i + 1)) in
        go 0
      in
      check "bits maxmin: the selector rows name $mxN with M_i = 7, 3, 5"
        (has "+7 ~_mx0_ge_1" && has "+3 ~_mx1_ge_1" && has "+5 ~_mx2_ge_1");
      check "bits maxmin: the clause over the selectors"
        (has "+1 _mx0_ge_1 +1 _mx1_ge_1 +1 _mx2_ge_1 >= 1"))

let test_bits_default_is_order () =
  (* At the default threshold nothing is on bits, whatever the scope: today's solver. *)
  let c = Compile.compile (build bits_scope_model) in
  check "bits elig: at --bits-above none no variable is on bits"
    (Encoding.n_bits_vars c.Compile.encoding = 0
    && (Encoding.cost c.Compile.encoding).Encoding.c_held_back = [])

let test_bits_mixed_row_is_the_opb_row () =
  (* D-0132 section 2.7 packed a Linear instance over a row with a bits term WITHOUT its
     PB row. D-0153 offers it, spelled as the .opb holds it -- the bits block at
     [a * 2^i] on [x_bit_i] -- so that PB conflict analysis can instantiate it through its
     bridges. The row offered must BE the committed row, term for term and degree for
     degree: an instantiation of anything else derives a row the checker's `ia` refuses.
     [Engine.row_of] is what the analysis asks. *)
  with_bits_above (Some 0) (fun () ->
      let src =
        {|
var 0..9: x;
var 0..3: y;
var 0..9: z;
var 0..9: w;
constraint int_lin_le([1, 1], [x, y], 7);
constraint int_lin_le([1, -1], [y, z], 0);
constraint all_different_int([z, w]);
solve satisfy;
|}
      in
      let c = Compile.compile (build src) in
      let enc = c.Compile.encoding in
      (* z was held by int_ne until T3 released it (D-0134); alldiff still holds. *)
      check "bits pb_row: x on bits, y (width 3) on bits, z held by alldiff"
        (Encoding.is_bits enc "x" && Encoding.is_bits enc "y"
        && not (Encoding.is_bits enc "z"));
      let committed = Array.of_list (Encoding.For_tests.constraints enc) in
      let same_as_opb i =
        match Engine.row_of c.Compile.engine c.Compile.store i with
        | None -> false
        | Some r ->
            let mine = Learned.of_pb_row r in
            let opb = committed.(r.Propagator.r_cid - 1) in
            let theirs = Learned.make (Opb.terms opb) opb.Opb.rhs in
            Learned.terms mine = Learned.terms theirs
            && Learned.degree mine = Learned.degree theirs
            && List.exists (fun l -> Lit.is_bit l.Lit.v) (Learned.lits mine)
      in
      check "bits pb_row: the mixed row x + y <= 7 offers the .opb's row, bits and all"
        (same_as_opb 0);
      check "bits pb_row: the row y - z <= 0 (y on bits, z on the ladder) likewise"
        (same_as_opb 1));
  (* And at the default every Linear instance still offers its row. *)
  let c =
    Compile.compile
      (build
         {|
var 0..9: x;
var 0..3: y;
constraint int_lin_le([1, 1], [x, y], 7);
solve satisfy;
|})
  in
  check "bits pb_row: at the default the row is offered"
    (Option.is_some (Engine.row_of c.Compile.engine c.Compile.store 0))

(* M7-T28 (D-0151 section 2): `baguette_inverse`, end to end. Each scene is brute-forced
   over its declared box by [brute_force] (with the oracle arm above, written apart from
   [Model.check_assignment]), solved, and its proof checked by veripb ([run_model]). The
   scenes cover what [post_inverse] folds: a SAT that needs search, index
   sets that do not start at 1, a constant inside an array, declared domains wider than
   the other index set (the unit restriction rows), arrays of different lengths (no
   bijection), and an involution, f = g, where the same variables are on both sides. *)
let inverse_src ~decls ~call ~extra =
  String.concat ""
    (List.map
       (fun (x, lo, hi) -> Printf.sprintf "var %d..%d: %s :: output_var;\n" lo hi x)
       decls
    @ [ Printf.sprintf "constraint baguette_inverse(%s);\n" call ]
    @ List.map (fun c -> "constraint " ^ c ^ ";\n") extra
    @ [ "solve satisfy;\n" ])

let test_inverse_models () =
  let v3 p = List.init 3 (fun k -> (Printf.sprintf "%s%d" p (k + 1), 1, 3)) in
  let v4 p = List.init 4 (fun k -> (Printf.sprintf "%s%d" p (k + 1), 1, 4)) in
  run_model ~title:"inverse: SAT, g3 <= 1 pins f1"
    ~src:
      (inverse_src
         ~decls:(v3 "f" @ v3 "g")
         ~call:"[f1, f2, f3], 1, [g1, g2, g3], 1"
         ~extra:[ "int_ne(f1, 1)"; "int_lin_le([1], [g3], 1)" ]);
  run_model ~title:"inverse: SAT under search (sums 5 both ways, f3 <> 3, f2 <> 3)"
    ~src:
      (inverse_src
         ~decls:(v4 "f" @ v4 "g")
         ~call:"[f1, f2, f3, f4], 1, [g1, g2, g3, g4], 1"
         ~extra:
           [
             "int_lin_eq([1, 1], [f1, f2], 5)";
             "int_lin_eq([1, 1], [g1, g2], 5)";
             "int_ne(f3, 3)";
             "int_ne(f2, 3)";
             "int_ne(f1, 1)";
           ]);
  run_model ~title:"inverse: SAT, f indexed from 0, g from 1"
    ~src:
      (inverse_src
         ~decls:
           (List.init 3 (fun k -> (Printf.sprintf "f%d" k, 1, 3))
           @ List.init 3 (fun k -> (Printf.sprintf "g%d" (k + 1), 0, 2)))
         ~call:"[f0, f1, f2], 0, [g1, g2, g3], 1"
         ~extra:[ "int_lin_eq([1], [f0], 3)"; "int_ne(g1, 1)" ]);
  run_model ~title:"inverse: SAT with a constant in f"
    ~src:
      (inverse_src
         ~decls:([ ("f1", 1, 3); ("f3", 1, 3) ] @ v3 "g")
         ~call:"[f1, 3, f3], 1, [g1, g2, g3], 1" ~extra:[ "int_ne(f1, 1)" ]);
  run_model ~title:"inverse: UNSAT, a constant in f that no g can mirror"
    ~src:
      (inverse_src
         ~decls:([ ("f1", 1, 3); ("f2", 1, 3) ] @ v3 "g")
         ~call:"[f1, f2, 3], 1, [g1, g2, g3], 1" ~extra:[ "int_ne(g3, 3)" ]);
  run_model ~title:"inverse: SAT, declared domains wider than the index sets"
    ~src:
      (inverse_src
         ~decls:
           (List.init 3 (fun k -> (Printf.sprintf "f%d" (k + 1), 0, 4))
           @ List.init 3 (fun k -> (Printf.sprintf "g%d" (k + 1), 1, 5)))
         ~call:"[f1, f2, f3], 1, [g1, g2, g3], 1" ~extra:[ "int_ne(f2, 2)" ]);
  run_model ~title:"inverse: UNSAT, three f into two g"
    ~src:
      (inverse_src
         ~decls:(v3 "f" @ [ ("g1", 1, 3); ("g2", 1, 3) ])
         ~call:"[f1, f2, f3], 1, [g1, g2], 1" ~extra:[]);
  run_model ~title:"inverse: SAT, an involution (f = g), no fixed point at 1"
    ~src:
      (inverse_src ~decls:(v3 "x") ~call:"[x1, x2, x3], 1, [x1, x2, x3], 1"
         ~extra:[ "int_ne(x1, 1)" ])

(* M7-T28 (D-0159): `baguette_member`, end to end, as [test_inverse_models] does it: each
   scene brute-forced over its declared box -- the selectors included, with the oracle arm
   above written apart from [Model.check_assignment] -- solved, and its proof checked. The
   scenes cover what [post_member] folds: a constant in x, a constant y, y one of the x,
   a variable twice in x (the [Aliased] packing), disjoint hulls (the row is `~b_k`
   alone), root holes that interleave (the bound-form chase; this file's brute force does
   no set domains, so the holes are int_ne rows), an empty x, and the
   Boolean spelling. Then the four shapes the front end refuses, by their message. *)
let member_src ?(bools = []) ~ints ~call ~extra () =
  String.concat ""
    (List.map (fun (x, dom) -> Printf.sprintf "var %s: %s :: output_var;\n" dom x) ints
    @ List.map (fun b -> Printf.sprintf "var bool: %s;\n" b) bools
    @ [ Printf.sprintf "constraint %s;\n" call ]
    @ List.map (fun c -> "constraint " ^ c ^ ";\n") extra
    @ [ "solve satisfy;\n" ])

let test_member_models () =
  let r4 = "1..4" in
  let sels n = List.init n (fun k -> Printf.sprintf "b%d" (k + 1)) in
  run_model ~title:"member: SAT, y differs from x1, x3 small, y large: y = x2"
    ~src:
      (member_src
         ~ints:[ ("x1", r4); ("x2", r4); ("x3", r4); ("y", r4) ]
         ~bools:(sels 3) ~call:"baguette_member([x1, x2, x3], y, [b1, b2, b3])"
         ~extra:
           [ "int_ne(y, x1)"; "int_lin_le([1], [x3], 2)"; "int_lin_le([-1], [y], -3)" ]
         ());
  run_model ~title:"member: UNSAT, y differs from x1 and x2, x3 <= 2 < 3 <= y"
    ~src:
      (member_src
         ~ints:[ ("x1", r4); ("x2", r4); ("x3", r4); ("y", r4) ]
         ~bools:(sels 3) ~call:"baguette_member([x1, x2, x3], y, [b1, b2, b3])"
         ~extra:
           [
             "int_ne(y, x1)";
             "int_ne(y, x2)";
             "int_lin_le([1], [x3], 2)";
             "int_lin_le([-1], [y], -3)";
           ]
         ());
  run_model ~title:"member: SAT, a constant in x is the only match"
    ~src:
      (member_src
         ~ints:[ ("x1", r4); ("x3", r4); ("y", r4) ]
         ~bools:(sels 3) ~call:"baguette_member([x1, 3, x3], y, [b1, b2, b3])"
         ~extra:[ "int_ne(y, x1)"; "int_ne(y, x3)" ]
         ());
  run_model ~title:"member: UNSAT, a constant y above both hulls (rows ~b_k alone)"
    ~src:
      (member_src
         ~ints:[ ("x1", "1..2"); ("x2", "1..3") ]
         ~bools:(sels 2) ~call:"baguette_member([x1, x2], 5, [b1, b2])" ~extra:[] ());
  run_model ~title:"member: SAT, y is one of the x"
    ~src:
      (member_src
         ~ints:[ ("x2", r4); ("y", r4) ]
         ~bools:(sels 2) ~call:"baguette_member([y, x2], y, [b1, b2])"
         ~extra:[ "int_ne(y, x2)" ] ());
  run_model ~title:"member: SAT, x1 twice in x (Aliased), y forced onto it"
    ~src:
      (member_src
         ~ints:[ ("x1", r4); ("x2", r4); ("y", r4) ]
         ~bools:(sels 3) ~call:"baguette_member([x1, x1, x2], y, [b1, b2, b3])"
         ~extra:[ "int_ne(y, x2)"; "int_lin_le([-1], [x1], -2)" ]
         ());
  run_model ~title:"member: UNSAT, x over {1, 3, 5} and y over {2, 4}: holes interleave"
    ~src:
      (member_src
         ~ints:[ ("x1", "1..5"); ("x2", "1..5"); ("y", "2..4") ]
         ~bools:(sels 2) ~call:"baguette_member([x1, x2], y, [b1, b2])"
         ~extra:
           [
             "int_ne(x1, 2)";
             "int_ne(x1, 4)";
             "int_ne(x2, 2)";
             "int_ne(x2, 4)";
             "int_ne(y, 3)";
           ]
         ());
  run_model ~title:"member: UNSAT, an empty x"
    ~src:(member_src ~ints:[ ("y", r4) ] ~call:"baguette_member([], y, [])" ~extra:[] ());
  run_model ~title:"member: SAT, the Boolean spelling, q forced false, only p3 false"
    ~src:
      (member_src ~ints:[]
         ~bools:([ "p1"; "p2"; "p3"; "q" ] @ sels 3)
         ~call:"baguette_member_bool([p1, p2, p3], q, [b1, b2, b3])"
         ~extra:
           [
             "bool_clause([p1], [])"; "bool_clause([p2], [])"; "bool_clause([], [q, p1])";
           ]
         ());
  let ints = [ ("x1", r4); ("x2", r4); ("y", r4) ] in
  expect_rejected "member: a selector count other than one per position is refused"
    ~needles:[ "baguette_member"; "selectors for 2 positions" ]
    (member_src ~ints ~bools:(sels 1) ~call:"baguette_member([x1, x2], y, [b1])" ~extra:[]
       ());
  expect_rejected "member: a selector declared wider than 0..1 is refused"
    ~needles:[ "baguette_member"; "not a Boolean variable declared on 0..1" ]
    (member_src
       ~ints:(ints @ [ ("c", "0..2") ])
       ~bools:(sels 1) ~call:"baguette_member([x1, x2], y, [b1, c])" ~extra:[] ());
  expect_rejected "member: a selector that is also one of the x is refused"
    ~needles:[ "baguette_member"; "distinct from x and y" ]
    (member_src
       ~ints:[ ("x1", "0..1"); ("y", "0..1") ]
       ~bools:(sels 1) ~call:"baguette_member([x1, b1], y, [b1, x1])" ~extra:[] ());
  expect_rejected "member: a selector given twice is refused"
    ~needles:[ "baguette_member"; "a selector occurs twice" ]
    (member_src ~ints ~bools:(sels 1) ~call:"baguette_member([x1, x2], y, [b1, b1])"
       ~extra:[] ())

(* M18-coverage-T1 (D-0206): `baguette_table`, end to end, as [test_member_models] does
   it: each scene brute-forced over its declared box, the selectors included, solved, and
   its proof checked. The scenes cover what [post_table] folds: a constant in x (equal,
   and differing: the row `~s_t`), a tuple outside a declared hull (`~s_t`), a variable
   twice in x (the [Aliased] packing), holes punched by int_ne, an empty table, and the
   Boolean spelling. Then the refusals, by their message. *)
let test_table_models () =
  let r4 = "1..4" in
  let sels n = List.init n (fun k -> Printf.sprintf "s%d" (k + 1)) in
  let call xs tups =
    let n = List.length tups in
    Printf.sprintf "baguette_table([%s], [%s], [%s])" xs
      (String.concat ", " (List.map string_of_int (List.concat tups)))
      (String.concat ", " (sels n))
  in
  let tups = [ [ 1; 2; 3 ]; [ 2; 2; 4 ]; [ 3; 1; 1 ]; [ 4; 4; 2 ]; [ 2; 3; 1 ] ] in
  run_model ~title:"table: SAT, x1 + x3 >= 6 picks (2, 2, 4) or (4, 4, 2)"
    ~src:
      (member_src
         ~ints:[ ("x1", r4); ("x2", r4); ("x3", r4) ]
         ~bools:(sels 5) ~call:(call "x1, x2, x3" tups)
         ~extra:[ "int_lin_le([-1, -1], [x1, x3], -6)"; "int_ne(x2, x3)" ]
         ());
  run_model ~title:"table: UNSAT, x2 <> 2, 4 and x3 <> 1"
    ~src:
      (member_src
         ~ints:[ ("x1", r4); ("x2", r4); ("x3", r4) ]
         ~bools:(sels 5) ~call:(call "x1, x2, x3" tups)
         ~extra:[ "int_ne(x2, 2)"; "int_ne(x2, 4)"; "int_ne(x3, 1)" ]
         ());
  run_model ~title:"table: SAT, a constant in x matches two tuples, differs from three"
    ~src:
      (member_src
         ~ints:[ ("x1", r4); ("x3", r4) ]
         ~bools:(sels 5) ~call:(call "x1, 2, x3" tups) ~extra:[ "int_ne(x1, 1)" ] ());
  run_model ~title:"table: UNSAT, every tuple leaves a declared hull (rows ~s_t alone)"
    ~src:
      (member_src
         ~ints:[ ("x1", "1..2"); ("x2", "3..4") ]
         ~bools:(sels 3)
         ~call:(call "x1, x2" [ [ 1; 2 ]; [ 3; 3 ]; [ 0; 4 ] ])
         ~extra:[] ());
  run_model
    ~title:
      "table: SAT, x1 twice in x (Aliased), (2, 2, 4) and (4, 4, 2) agree with themselves"
    ~src:
      (member_src
         ~ints:[ ("x1", r4); ("y", r4) ]
         ~bools:(sels 5) ~call:(call "x1, x1, y" tups) ~extra:[] ());
  run_model ~title:"table: UNSAT, x1 twice in x and y <> 4"
    ~src:
      (member_src
         ~ints:[ ("x1", r4); ("y", r4) ]
         ~bools:(sels 5) ~call:(call "x1, x1, y" tups)
         ~extra:[ "int_ne(y, 4)"; "int_ne(x1, 4)" ]
         ());
  run_model ~title:"table: UNSAT, an empty table"
    ~src:
      (member_src ~ints:[ ("x1", r4) ] ~call:"baguette_table([x1], [], [])" ~extra:[] ());
  run_model ~title:"table: SAT, the Boolean spelling, exactly one of three, not p1"
    ~src:
      (member_src ~ints:[]
         ~bools:([ "p1"; "p2"; "p3" ] @ sels 3)
         ~call:
           "baguette_table_bool([p1, p2, p3], [1, 0, 0, 0, 1, 0, 0, 0, 1], [s1, s2, s3])"
         ~extra:[ "bool_clause([], [p1])"; "bool_clause([], [p2])" ]
         ());
  let ints = [ ("x1", r4); ("x2", r4) ] in
  expect_rejected "table: a tuple count other than one value per cell is refused"
    ~needles:[ "baguette_table"; "one per cell" ]
    (member_src ~ints ~bools:(sels 2)
       ~call:"baguette_table([x1, x2], [1, 2, 3], [s1, s2])" ~extra:[] ());
  expect_rejected "table: a selector declared wider than 0..1 is refused"
    ~needles:[ "baguette_table"; "not a Boolean variable declared on 0..1" ]
    (member_src
       ~ints:(ints @ [ ("c", "0..2") ])
       ~bools:(sels 1) ~call:"baguette_table([x1, x2], [1, 2, 3, 4], [s1, c])" ~extra:[]
       ());
  expect_rejected "table: a selector that is also one of the x is refused"
    ~needles:[ "baguette_table"; "distinct from x" ]
    (member_src
       ~ints:[ ("x1", "0..1") ]
       ~bools:(sels 1) ~call:"baguette_table([x1, s1], [0, 1, 1, 0], [s1, x1])" ~extra:[]
       ());
  expect_rejected "table: a selector given twice is refused"
    ~needles:[ "baguette_table"; "a selector occurs twice" ]
    (member_src ~ints ~bools:(sels 1)
       ~call:"baguette_table([x1, x2], [1, 2, 3, 4], [s1, s1])" ~extra:[] ());
  expect_rejected "table: a variable among the tuples is refused"
    ~needles:[ "baguette_table"; "every tuple value must be a constant" ]
    (member_src ~ints ~bools:(sels 1) ~call:"baguette_table([x1, x2], [1, x2], [s1])"
       ~extra:[] ())

(* M18-coverage-T3 (D-0217): `baguette_circuit`, end to end, as [test_table_models]: each
   scene brute-forced over its declared box, the positions included, solved, and its
   proof checked. The scenes cover what [post_circuit] folds: successors declared over
   the whole node range (R's unit rows: the self-loop), a successor declared outside S
   (the bound unit rows), a constant successor, a root other than 1, a cycle closed
   through the root and one closed away from it, with and without all_different. Then
   the refusals, by their message. *)
let test_circuit_models () =
  let ints4 ?(lo = 1) dom =
    List.init 4 (fun k -> (Printf.sprintf "s%d" (k + lo), dom))
    @ List.init 3 (fun k -> (Printf.sprintf "p%d" (k + lo + 1), "1..3"))
  in
  let call ?(lo = 1) succ =
    Printf.sprintf "baguette_circuit([%s], [%s], %d)" succ
      (String.concat ", " (List.init 3 (fun k -> Printf.sprintf "p%d" (k + lo + 1))))
      lo
  in
  let s4 = "s1, s2, s3, s4" in
  run_model ~title:"circuit: SAT, four nodes declared 1..4 (self-loops by R's unit rows)"
    ~src:(member_src ~ints:(ints4 "1..4") ~call:(call s4) ~extra:[ "int_ne(s1, 2)" ] ());
  run_model ~title:"circuit: UNSAT, 1 and 2 point among themselves (through the root)"
    ~src:
      (member_src ~ints:(ints4 "1..4") ~call:(call s4)
         ~extra:[ "int_le(s1, 2)"; "int_le(s2, 2)" ]
         ());
  run_model ~title:"circuit: UNSAT, 3 and 4 point among themselves (away from the root)"
    ~src:
      (member_src ~ints:(ints4 "1..4") ~call:(call s4)
         ~extra:
           [ "int_le(3, s3)"; "int_le(3, s4)"; "all_different_int([s1, s2, s3, s4])" ]
         ());
  run_model
    ~title:"circuit: SAT, successors declared 0..5, outside S (the bound unit rows)"
    ~src:(member_src ~ints:(ints4 "0..5") ~call:(call s4) ~extra:[ "int_le(s4, 2)" ] ());
  run_model ~title:"circuit: SAT, root 3, a constant successor (node 4 -> 6)"
    ~src:
      (member_src ~ints:(ints4 ~lo:3 "3..6") ~call:(call ~lo:3 "s3, 6, s5, s6")
         ~extra:[ "int_ne(s3, 5)" ] ());
  run_model ~title:"circuit: UNSAT, root 3 and constants closing 4 -> 5 -> 4"
    ~src:
      (member_src ~ints:(ints4 ~lo:3 "3..6") ~call:(call ~lo:3 "s3, 5, 4, s6") ~extra:[]
         ());
  expect_rejected "circuit: a position count other than n - 1 is refused"
    ~needles:[ "baguette_circuit"; "there must be n - 1" ]
    (member_src ~ints:(ints4 "1..4")
       ~call:"baguette_circuit([s1, s2, s3, s4], [p2, p3], 1)" ~extra:[] ());
  expect_rejected "circuit: a position declared outside 1..n-1 is refused"
    ~needles:[ "baguette_circuit"; "a position declared outside 1..3" ]
    (member_src
       ~ints:(ints4 "1..4" @ [ ("q", "0..3") ])
       ~call:"baguette_circuit([s1, s2, s3, s4], [p2, p3, q], 1)" ~extra:[] ());
  expect_rejected "circuit: a position that is also a successor is refused"
    ~needles:[ "baguette_circuit"; "also a successor" ]
    (member_src ~ints:(ints4 "1..3")
       ~call:"baguette_circuit([s1, s2, s3, p2], [p2, p3, p4], 1)" ~extra:[] ());
  expect_rejected "circuit: a variable root is refused"
    ~needles:[ "baguette_circuit"; "the root must be a constant" ]
    (member_src
       ~ints:(ints4 "1..4" @ [ ("r", "1..1") ])
       ~call:"baguette_circuit([s1, s2, s3, s4], [p2, p3, p4], r)" ~extra:[] ())

(* M16-file-review-T5 (D-0193): under [Discard_rows] (`--no-proof`) the objective's .opb
   line is not built, because nothing reads it; under the sinks that write the .opb it is
   there, the order encoding of the objective variable. *)
let test_objective_line_by_sink () =
  let src = "var 0..5: x;\nconstraint int_le(x, 3);\nsolve maximize x;\n" in
  let objective_under sink =
    let saved = (Encoding.For_tests.default ()).Encoding.row_sink in
    Encoding.For_tests.update_default (fun c -> { c with Encoding.row_sink = sink });
    let c =
      Fun.protect
        ~finally:(fun () ->
          Encoding.For_tests.update_default (fun c ->
              { c with Encoding.row_sink = saved }))
        (fun () -> Compile.compile (build src))
    in
    (Encoding.For_tests.objective c.Compile.encoding, c.Compile.objective <> None)
  in
  let discarded, searched = objective_under Encoding.Discard_rows in
  check "objective: no .opb line under Discard_rows" (discarded = None);
  check "objective: the search still optimises under Discard_rows" searched;
  match objective_under Encoding.Retain_rows with
  | Some o, true ->
      check "objective: the .opb line under Retain_rows is the variable's 5 rungs"
        (List.length o.Opb.obj_terms = 5)
  | _ -> check "objective: an .opb line under Retain_rows" false

(* M18-coverage-T2 (D-0213): diffn's two cumulative relaxations.

   mznlib/fzn_diffn.mzn adds, beside std's pairwise disjunction,

     cumulative(x, lb(dx), lb(dy), Hy)   and   cumulative(y, lb(dy), lb(dx), Wx)

   over the rectangles T with lb(dx) > 0 and lb(dy) > 0, Hy = max_T (ub(y) + ub(dy)) -
   min_T lb(y). Those rows are MODEL rows: the checker never re-derives them (D-0213
   section 3), so the theorem they rest on is checked here instead, by enumeration.
   [diffn_relax] restates mznlib's formula; [diffn_pairs_ok] is the predicate's own
   definition (std's, strict and non-strict), written geometrically. *)

type drect = { xd : int * int; yd : int * int; wd : int * int; hd : int * int }

(* One projection's (tasks, capacity) as mznlib computes it: [along] picks the
   coordinate and size the cumulative runs over, [across] the other pair. A task is
   (index, duration, resource). *)
let diffn_projection (rs : drect array) ~along ~across =
  let t =
    List.filter
      (fun i -> fst (snd (along rs.(i))) > 0 && fst (snd (across rs.(i))) > 0)
      (List.init (Array.length rs) Fun.id)
  in
  match t with
  | [] | [ _ ] -> None
  | _ ->
      let hi =
        List.fold_left
          (fun a i ->
            let (_, cu), (_, du) = across rs.(i) in
            max a (cu + du))
          min_int t
      and lo = List.fold_left (fun a i -> min a (fst (fst (across rs.(i))))) max_int t in
      Some
        ( List.map (fun i -> (i, fst (snd (along rs.(i))), fst (snd (across rs.(i))))) t,
          hi - lo )

let along_x r = (r.xd, r.wd)
let along_y r = (r.yd, r.hd)

(* A projection's row at every integer t, for one placement [s] of the coordinates
   along it: the tasks running at t weigh at most [cap]. *)
let diffn_row_holds tasks cap (s : int array) =
  let lo = List.fold_left (fun a (i, _, _) -> min a s.(i)) max_int tasks
  and hi = List.fold_left (fun a (i, d, _) -> max a (s.(i) + d)) min_int tasks in
  let ok = ref true in
  for t = lo to hi - 1 do
    let load =
      List.fold_left
        (fun a (i, d, r) -> if s.(i) <= t && t < s.(i) + d then a + r else a)
        0 tasks
    in
    if load > cap then ok := false
  done;
  !ok

let diffn_pairs_ok ~strict (x : int array) (y : int array) (w : int array) (h : int array)
    =
  let n = Array.length x in
  let ok = ref true in
  for i = 0 to n - 1 do
    for j = i + 1 to n - 1 do
      let sep =
        x.(i) + w.(i) <= x.(j)
        || y.(i) + h.(i) <= y.(j)
        || x.(j) + w.(j) <= x.(i)
        || y.(j) + h.(j) <= y.(i)
      in
      let escape = (not strict) && (w.(i) = 0 || w.(j) = 0 || h.(i) = 0 || h.(j) = 0) in
      if not (sep || escape) then ok := false
    done
  done;
  !ok

(* Every placement and every size inside the declared box that satisfies the pairwise
   disjunction satisfies both projections' rows. [cap_shift] = -1 is the control: the
   same enumeration with every capacity one too small must find a violation on some
   scene, or the enumeration is not looking. Returns (placements checked, violations). *)
let diffn_theorem_scene ~strict ~cap_shift (rs : drect array) =
  let n = Array.length rs in
  let px = diffn_projection rs ~along:along_x ~across:along_y
  and py = diffn_projection rs ~along:along_y ~across:along_x in
  let x = Array.make n 0
  and y = Array.make n 0
  and w = Array.make n 0
  and h = Array.make n 0 in
  let seen = ref 0 and bad = ref 0 in
  let doms =
    Array.concat
      [
        Array.map (fun r -> r.xd) rs;
        Array.map (fun r -> r.yd) rs;
        Array.map (fun r -> r.wd) rs;
        Array.map (fun r -> r.hd) rs;
      ]
  in
  let set k v =
    let a = [| x; y; w; h |].(k / n) in
    a.(k mod n) <- v
  in
  let rec go k =
    if k = 4 * n then (
      if diffn_pairs_ok ~strict x y w h then (
        incr seen;
        let holds p s =
          match p with
          | None -> true
          | Some (tasks, cap) -> diffn_row_holds tasks (cap + cap_shift) s
        in
        if not (holds px x && holds py y) then incr bad))
    else
      let lo, hi = doms.(k) in
      for v = lo to hi do
        set k v;
        go (k + 1)
      done
  in
  go 0;
  (!seen, !bad)

let diffn_random_rect st ~fixed =
  let dom lo span = (lo, lo + Random.State.int st (span + 1)) in
  let size () =
    if fixed then
      let v = 1 + Random.State.int st 3 in
      (v, v)
    else dom (Random.State.int st 3) 1
  in
  {
    xd = dom (Random.State.int st 2) 2;
    yd = dom (Random.State.int st 2) 2;
    wd = size ();
    hd = size ();
  }

(* M18-coverage-T4 (D-0220): bin packing through `baguette_bool_lin_eq` and
   `baguette_bool_lin_le`, end to end, as [test_circuit_models]: the scenes are written the
   way mznlib/fzn_bin_packing_load.mzn and fzn_bin_packing_capa.mzn write them (one
   int_eq_reif indicator per (item, bin) pair of the item's domain, the range restriction,
   one row per bin over the indicators; the loads' restriction to their reachable sums is
   mznlib's and implied, so it is left out here), solved
   under both encodings, the proof checked each time. The fixed scenes are brute-forced over
   their declared box; the random ones, whose box the indicators and loads make too wide to
   walk, take [?expect_sat] from an oracle written apart from the model: enumerate the bins
   only, sum the weights per bin, compare with the load's declared domain or the capacity.
   Then the refusals, by their message. *)
type bp_scene = {
  bp_doms : (int * int) list; (* item i's declared bin domain *)
  bp_ws : int list;
  bp_bins : int * int; (* the bin range b0..b1 *)
  bp_load : (int * int) list option; (* Some: the loads' declared domains; None: capa *)
  bp_capa : int list;
  bp_extra : string list;
}

let bp_src sc =
  let b0, b1 = sc.bp_bins in
  let n = List.length sc.bp_doms in
  let items = List.init n Fun.id in
  let bins = List.init (b1 - b0 + 1) (fun k -> b0 + k) in
  let w i = List.nth sc.bp_ws i in
  let dom i = List.nth sc.bp_doms i in
  let pairs b =
    List.filter
      (fun i ->
        let lo, hi = dom i in
        w i <> 0 && lo <= b && b <= hi)
      items
  in
  let ind i b = Printf.sprintf "e%d_%d" (i + 1) (b - b0) in
  let decl =
    List.map
      (fun i ->
        let lo, hi = dom i in
        Printf.sprintf "var %d..%d: x%d :: output_var;\n" lo hi (i + 1))
      items
    @ (match sc.bp_load with
      | Some ls ->
          List.mapi
            (fun k (lo, hi) ->
              Printf.sprintf "var %d..%d: l%d :: output_var;\n" lo hi (k + 1))
            ls
      | None -> [])
    @ List.concat_map
        (fun b ->
          List.map (fun i -> Printf.sprintf "var bool: %s;\n" (ind i b)) (pairs b))
        bins
  in
  let cons =
    List.concat_map
      (fun b ->
        List.map
          (fun i -> Printf.sprintf "int_eq_reif(x%d, %d, %s)" (i + 1) b (ind i b))
          (pairs b))
      bins
    @ List.concat_map
        (fun i ->
          [
            Printf.sprintf "int_le(%d, x%d)" b0 (i + 1);
            Printf.sprintf "int_le(x%d, %d)" (i + 1) b1;
          ])
        items
    @ List.mapi
        (fun k b ->
          let ps = pairs b in
          let ws = String.concat ", " (List.map (fun i -> string_of_int (w i)) ps) in
          let es = String.concat ", " (List.map (fun i -> ind i b) ps) in
          match sc.bp_load with
          | Some _ -> Printf.sprintf "baguette_bool_lin_eq([%s], [%s], l%d)" ws es (k + 1)
          | None ->
              Printf.sprintf "baguette_bool_lin_le([%s], [%s], %d)" ws es
                (List.nth sc.bp_capa k))
        bins
    @ sc.bp_extra
  in
  String.concat ""
    ([
       "predicate baguette_bool_lin_eq(array [int] of int: a, array [int] of var bool: \
        x, var int: y);\n";
       "predicate baguette_bool_lin_le(array [int] of int: a, array [int] of var bool: \
        x, int: c);\n";
     ]
    @ decl
    @ List.map (fun c -> "constraint " ^ c ^ ";\n") cons
    @ [ "solve satisfy;\n" ])

(* The oracle, apart from the model: some assignment of the bins inside their declared
   domains and the bin range whose per-bin weight sums lie inside the loads' declared
   domains (or under the capacities). [bp_extra] is not read: random scenes have none. *)
let bp_oracle sc =
  let b0, b1 = sc.bp_bins in
  let m = b1 - b0 + 1 in
  let rec go acc = function
    | [] -> (
        let load = Array.make m 0 in
        List.iter2 (fun b w -> load.(b - b0) <- load.(b - b0) + w) (List.rev acc) sc.bp_ws;
        match sc.bp_load with
        | Some ls ->
            List.for_all2 (fun (lo, hi) x -> lo <= x && x <= hi) ls (Array.to_list load)
        | None -> List.for_all2 (fun c x -> x <= c) sc.bp_capa (Array.to_list load))
    | (lo, hi) :: rest ->
        List.exists
          (fun v -> go (v :: acc) rest)
          (List.filter
             (fun v -> v >= b0 && v <= b1)
             (List.init (hi - lo + 1) (fun d -> lo + d)))
  in
  go [] sc.bp_doms

let test_bin_packing_models () =
  let both ~title ?expect_sat src =
    List.iter
      (fun (w, tag) ->
        with_bits_above w (fun () ->
            run_model_with ?expect_sat ~title:(Printf.sprintf "%s [%s]" title tag) ~src ()))
      [ (None, "order"); (Some 0, "bits") ]
  in
  let a =
    {
      bp_doms = [ (1, 2); (1, 2); (1, 2) ];
      bp_ws = [ 2; 1; 1 ];
      bp_bins = (1, 2);
      bp_load = Some [ (0, 4); (0, 4) ];
      bp_capa = [];
      bp_extra = [ "int_le(3, l1)" ];
    }
  in
  both ~title:"bin_packing_load: SAT, three items, bin 1 loaded to 3 or more" (bp_src a);
  both ~title:"bin_packing_load: UNSAT, both loads at least 3 of a total 4"
    (bp_src { a with bp_extra = [ "int_le(3, l1)"; "int_le(3, l2)" ] });
  let c =
    {
      bp_doms = [ (1, 2); (1, 2); (1, 2) ];
      bp_ws = [ 3; 3; 3 ];
      bp_bins = (1, 2);
      bp_load = None;
      bp_capa = [ 4; 5 ];
      bp_extra = [];
    }
  in
  both ~title:"bin_packing_capa: UNSAT, three 3s into capacities 4 and 5" (bp_src c);
  both ~title:"bin_packing_capa: SAT, three 3s into capacities 4 and 6"
    (bp_src { c with bp_capa = [ 4; 6 ] });
  both ~title:"bin_packing_load: SAT, domains wider than the bins and a zero weight"
    (bp_src
       {
         a with
         bp_doms = [ (0, 2); (1, 3); (2, 2) ];
         bp_ws = [ 2; 0; 1 ];
         bp_extra = [ "int_le(2, l1)" ];
       });
  (* the builtin's own folding: a constant indicator, a constant load, a negative weight *)
  let fold call =
    String.concat ""
      [
        "predicate baguette_bool_lin_eq(array [int] of int: a, array [int] of var bool: \
         x, var int: y);\n";
        "predicate baguette_bool_lin_le(array [int] of int: a, array [int] of var bool: \
         x, int: c);\n";
        "var bool: p :: output_var;\n\
         var bool: q :: output_var;\n\
         var 0..4: y :: output_var;\n";
        Printf.sprintf "constraint %s;\n" call;
        "solve satisfy;\n";
      ]
  in
  both ~title:"baguette_bool_lin_eq: a constant indicator and a constant sum"
    (fold "baguette_bool_lin_eq([2, 3, 1], [p, true, q], 4)");
  both
    ~title:"baguette_bool_lin_eq: UNSAT, a constant false indicator and a constant sum"
    (fold "baguette_bool_lin_eq([2, 3, 1], [p, false, q], 4)");
  both ~title:"baguette_bool_lin_eq: a negative weight against a variable sum"
    (fold "baguette_bool_lin_eq([3, -1, 2], [p, q, true], y)");
  both ~title:"baguette_bool_lin_le: UNSAT, a constant true indicator over the bound"
    (fold "baguette_bool_lin_le([2, 3], [p, true], 2)");
  (* random scenes: 2 or 3 items, 2 or 3 bins, weights 0..3, domains around the range *)
  let st = Random.State.make [| 220 |] in
  let sat = ref 0 and unsat = ref 0 in
  for k = 1 to 24 do
    let n = 2 + Random.State.int st 2 and m = 2 + Random.State.int st 2 in
    let b0 = Random.State.int st 2 in
    let doms =
      List.init n (fun _ ->
          let lo = b0 - 1 + Random.State.int st 2 in
          (lo, lo + Random.State.int st (m + 1)))
    in
    let ws = List.init n (fun _ -> Random.State.int st 4) in
    let load = Random.State.bool st in
    let sc =
      {
        bp_doms = doms;
        bp_ws = ws;
        bp_bins = (b0, b0 + m - 1);
        bp_load =
          (if load then
             Some
               (List.init m (fun _ ->
                    let lo = Random.State.int st 3 in
                    (lo, lo + Random.State.int st 4)))
           else None);
        bp_capa = List.init m (fun _ -> Random.State.int st 5);
        bp_extra = [];
      }
    in
    let expect = bp_oracle sc in
    if expect then incr sat else incr unsat;
    both ~expect_sat:expect
      ~title:
        (Printf.sprintf "bin packing, random scene %d (%s, %d items, %d bins)" k
           (if load then "load" else "capa")
           n m)
      (bp_src sc)
  done;
  check "bin packing: the random scenes are not all of one answer" (!sat > 0 && !unsat > 0);
  let hdr =
    "predicate baguette_bool_lin_eq(array [int] of int: a, array [int] of var bool: x, \
     var int: y);\n\
     predicate baguette_bool_lin_le(array [int] of int: a, array [int] of var bool: x, \
     int: c);\n\
     var bool: p;\n\
     var bool: q;\n\
     var 0..4: y;\n\
     var 0..4: z;\n"
  in
  expect_rejected "baguette_bool_lin_eq: a variable coefficient is refused"
    ~needles:[ "baguette_bool_lin_eq"; "every coefficient must be a constant" ]
    (hdr ^ "constraint baguette_bool_lin_eq([z, 1], [p, q], y);\nsolve satisfy;\n");
  expect_rejected "baguette_bool_lin_le: a variable bound is refused"
    ~needles:[ "baguette_bool_lin_le"; "the right-hand side must be a constant" ]
    (hdr ^ "constraint baguette_bool_lin_le([1, 1], [p, q], y);\nsolve satisfy;\n");
  expect_rejected
    "baguette_bool_lin_eq: coefficient and Boolean arrays of different lengths"
    ~needles:[ "baguette_bool_lin_eq"; "the coefficient array has 1 element(s)" ]
    (hdr ^ "constraint baguette_bool_lin_eq([1], [p, q], y);\nsolve satisfy;\n")

let test_diffn_relaxation_theorem () =
  let st = Random.State.make [| 2013 |] in
  let seen = ref 0 and bad = ref 0 and control_caught = ref 0 and scenes = ref 0 in
  for k = 0 to 199 do
    let strict = k mod 2 = 0 and fixed = k mod 4 < 2 in
    let n = 2 + Random.State.int st 2 in
    let rs = Array.init n (fun _ -> diffn_random_rect st ~fixed) in
    let s, b = diffn_theorem_scene ~strict ~cap_shift:0 rs in
    incr scenes;
    seen := !seen + s;
    bad := !bad + b;
    let _, cb = diffn_theorem_scene ~strict ~cap_shift:(-1) rs in
    if cb > 0 then incr control_caught
  done;
  check
    (Printf.sprintf
       "diffn relaxation: %d placements satisfying the pairs over %d random scenes \
        (strict and non-strict, fixed and variable sizes) all satisfy both projections' \
        rows"
       !seen !scenes)
    (!bad = 0 && !seen > 1000);
  check
    (Printf.sprintf
       "diffn relaxation control: a capacity one too small is violated on %d of %d scenes"
       !control_caught !scenes)
    (!control_caught > 0)

(* End to end: FlatZinc scenes written the way mznlib flattens them -- the four reified
   disjuncts and the clause per pair, the order COPIES tied by two int_lin_le rows, and
   baguette_cumulative over the copies when the projection can prune -- brute-forced by
   the geometric oracle over the coordinates alone (the oracle knows no relaxation, so a
   relaxation stronger than diffn turns a SAT into a disagreement), solved, and the proof
   checked by veripb on the default bits encoding and under --bits-above none. *)
let diffn_src (rs : (int * int * int * int * int * int) array) =
  let n = Array.length rs in
  let b = Buffer.create 1024 in
  let p fmt = Printf.bprintf b fmt in
  p
    "predicate baguette_cumulative(array [int] of var int: s,array [int] of int: d,array \
     [int] of int: r,int: b);\n";
  Array.iteri
    (fun i (xl, xu, yl, yu, _, _) ->
      p "var %d..%d: x%d :: output_var;\nvar %d..%d: y%d :: output_var;\n" xl xu i yl yu i)
    rs;
  for i = 0 to n - 1 do
    for j = i + 1 to n - 1 do
      for k = 1 to 4 do
        p "var bool: b%d_%d_%d;\n" i j k
      done
    done
  done;
  let copy c i lo hi =
    if lo = hi then string_of_int lo
    else (
      p "var %d..%d: %s%d;\n" lo hi c i;
      Printf.sprintf "%s%d" c i)
  in
  let proj ~cname ~coord ~sz ~across ~asz =
    let cap =
      Array.fold_left (fun a r -> max a (snd (across r) + asz r)) min_int rs
      - Array.fold_left (fun a r -> min a (fst (across r))) max_int rs
    in
    let total = Array.fold_left (fun a r -> a + asz r) 0 rs in
    if total <= cap then None
    else
      let starts =
        Array.to_list
          (Array.mapi (fun i r -> copy cname i (fst (coord r)) (snd (coord r))) rs)
      in
      Some
        (Printf.sprintf "baguette_cumulative([%s], [%s], [%s], %d)"
           (String.concat ", " starts)
           (String.concat ", "
              (Array.to_list (Array.map (fun r -> string_of_int (sz r)) rs)))
           (String.concat ", "
              (Array.to_list (Array.map (fun r -> string_of_int (asz r)) rs)))
           cap)
  in
  let xc (xl, xu, _, _, _, _) = (xl, xu) and yc (_, _, yl, yu, _, _) = (yl, yu) in
  let wf (_, _, _, _, w, _) = w and hf (_, _, _, _, _, h) = h in
  let px = proj ~cname:"cx" ~coord:xc ~sz:wf ~across:yc ~asz:hf in
  let py = proj ~cname:"cy" ~coord:yc ~sz:hf ~across:xc ~asz:wf in
  for i = 0 to n - 1 do
    for j = i + 1 to n - 1 do
      let w_ = wf rs.(i) and h_ = hf rs.(i) and wj = wf rs.(j) and hj = hf rs.(j) in
      p "constraint int_lin_le_reif([1, -1], [x%d, x%d], %d, b%d_%d_1);\n" i j (-w_) i j;
      p "constraint int_lin_le_reif([1, -1], [y%d, y%d], %d, b%d_%d_2);\n" i j (-h_) i j;
      p "constraint int_lin_le_reif([1, -1], [x%d, x%d], %d, b%d_%d_3);\n" j i (-wj) i j;
      p "constraint int_lin_le_reif([1, -1], [y%d, y%d], %d, b%d_%d_4);\n" j i (-hj) i j;
      p "constraint bool_clause([b%d_%d_1, b%d_%d_2, b%d_%d_3, b%d_%d_4], []);\n" i j i j
        i j i j
    done
  done;
  let tie c v i lo hi =
    if lo < hi then (
      p "constraint int_lin_le([1, -1], [%s%d, %s%d], 0);\n" c i v i;
      p "constraint int_lin_le([-1, 1], [%s%d, %s%d], 0);\n" c i v i)
  in
  if px <> None then Array.iteri (fun i r -> tie "cx" "x" i (fst (xc r)) (snd (xc r))) rs;
  if py <> None then Array.iteri (fun i r -> tie "cy" "y" i (fst (yc r)) (snd (yc r))) rs;
  List.iter (function Some c -> p "constraint %s;\n" c | None -> ()) [ px; py ];
  p "solve :: int_search([%s], input_order, indomain_min, complete) satisfy;\n"
    (String.concat ", "
       (List.init n (fun i -> Printf.sprintf "x%d" i)
       @ List.init n (fun i -> Printf.sprintf "y%d" i)));
  (Buffer.contents b, px <> None || py <> None)

let diffn_oracle (rs : (int * int * int * int * int * int) array) =
  let n = Array.length rs in
  let x = Array.make n 0 and y = Array.make n 0 in
  let w = Array.map (fun (_, _, _, _, w, _) -> w) rs
  and h = Array.map (fun (_, _, _, _, _, h) -> h) rs in
  let found = ref false in
  let rec go k =
    if not !found then
      if k = 2 * n then (if diffn_pairs_ok ~strict:true x y w h then found := true)
      else
        let xl, xu, yl, yu, _, _ = rs.(k mod n) in
        let lo, hi = if k < n then (xl, xu) else (yl, yu) in
        for v = lo to hi do
          (if k < n then x else y).(k mod n) <- v;
          go (k + 1)
        done
  in
  go 0;
  !found

let test_diffn_models () =
  let st = Random.State.make [| 213 |] in
  let relaxed = ref 0 and sat = ref 0 and unsat = ref 0 in
  for k = 1 to 16 do
    let n = 3 + Random.State.int st 2 in
    let bw = 3 + Random.State.int st 3 and bh = 3 + Random.State.int st 2 in
    let rs =
      Array.init n (fun _ ->
          let w = 1 + Random.State.int st (min 3 bw)
          and h = 1 + Random.State.int st (min 3 bh) in
          let xl = Random.State.int st 2 and yl = 0 in
          (min xl (bw - w), bw - w, yl, bh - h, w, h))
    in
    let src, has_relax = diffn_src rs in
    let expect = diffn_oracle rs in
    if has_relax then incr relaxed;
    if expect then incr sat else incr unsat;
    List.iter
      (fun (enc, w) ->
        with_bits_above w (fun () ->
            run_model_with ~expect_sat:expect
              ~title:
                (Printf.sprintf "diffn scene %d (%d rectangles in %dx%d, %s, %s)" k n bw
                   bh
                   (if has_relax then "relaxed" else "pairs only")
                   enc)
              ~src ()))
      [ ("bits", Some 0); ("order", None) ]
  done;
  check
    (Printf.sprintf "diffn scenes: %d of 16 post a relaxation, %d SAT and %d UNSAT"
       !relaxed !sat !unsat)
    (!relaxed >= 8 && !sat > 0 && !unsat > 0)

(* ------------------------------------- an element result through a scaled auxiliary

   D-0392, BAGUETTE_ELEMENT_SCALE (lib/flatzinc/compile.ml, "An element result through a
   SCALED auxiliary"). Checked here, whatever the default:

     (a) the rewrite's decisions: which elements it rewrites (each of the header's five
         conditions failing alone keeps the model), and what it writes: the auxiliary's
         domain, the array as' (W + 1 outside P), the row x - g y = v0;
     (b) with the switch off, or with nothing to rewrite, the model comes back
         PHYSICALLY unchanged, which is what makes every artefact byte-identical there;
     (c) the rewritten model has the same solutions over the original variables as the
         model as written, on every point of the box (brute force over both);
     (d) scenes solved end to end on the rewritten model: the answer agrees with the
         brute force over the model as written, every solution satisfies both models,
         veripb accepts every proof, and x is on the bits encoding there. *)
let element_scale_src ?(x = "var 0..40: x;") ?(arr = "[40, 20, 0]") ?(extra = "") () =
  Printf.sprintf
    "var 1..3: i;\n\
     %s\n\
     var 0..80: o;\n\
     constraint array_int_element(i, %s, x);\n\
     constraint int_lin_le([1, -1], [x, o], 0);\n\
     %s\n\
     solve satisfy;\n"
    x arr extra

let rewritten src = with_element_scale (fun () -> Compile.rewrite_elements (build src))

let test_element_scale_body () =
  (* (a) the rewrite of the plain scene: x over 0..40, as = [40, 20, 0], so v0 = 0,
     g = 20, W = 2, as' = [2, 1, 0]. *)
  let m0 = build (element_scale_src ()) in
  let m = rewritten (element_scale_src ()) in
  check "D-0392 (a): one auxiliary appended" (M.nvars m = M.nvars m0 + 1);
  check "D-0392 (a): the model's variables keep their indices"
    (Array.for_all2
       (fun (a : M.var) (b : M.var) -> a.M.v_name = b.M.v_name)
       m0.M.vars
       (Array.sub m.M.vars 0 (M.nvars m0)));
  let y = M.nvars m0 in
  let x = Option.get (M.find_var m "x") and i = Option.get (M.find_var m "i") in
  check "D-0392 (a): the auxiliary is X_INTRODUCED_element_0 over 0..2"
    ((M.var m y).M.v_name = "X_INTRODUCED_element_0"
    && (M.var m y).M.v_dom = M.Drange (0, 2));
  let ks = List.map (fun (c : M.constr) -> c.M.k) m.M.constraints in
  check "D-0392 (a): the element names the auxiliary over as' = [2, 1, 0]"
    (List.mem (M.Array_int_element (M.Var i, [| 2; 1; 0 |], M.Var y)) ks);
  check "D-0392 (a): and the row x - 20 y = 0 follows it"
    (List.mem (M.Int_lin_eq ([ (1, x); (-20, y) ], 0)) ks);
  check "D-0392 (a): two constraints in place of one"
    (List.length m.M.constraints = List.length m0.M.constraints + 1);
  (* A value outside the hull and a negative offset: x over -30..30, as = [-30, 0, 30,
     60], i over {1, 2, 4}: P = {1, 2} (3 is not an index value, 60 is outside the hull),
     V = {-30, 0}, v0 = -30, g = 30, W = 1, as' = [0, 1, 2, 2]. *)
  let src =
    "var {1, 2, 4}: i;\n\
     var -30..30: x;\n\
     var -30..30: o;\n\
     constraint array_int_element(i, [-30, 0, 30, 60], x);\n\
     constraint int_lin_le([1, -1], [x, o], 0);\n\
     solve satisfy;\n"
  in
  let m = rewritten src in
  let y = M.nvars m - 1 in
  let ks = List.map (fun (c : M.constr) -> c.M.k) m.M.constraints in
  check "D-0392 (a): as' maps the positions outside P to W + 1, v0 negative"
    (List.mem (M.Array_int_element (M.Var 0, [| 0; 1; 2; 2 |], M.Var y)) ks
    && List.mem (M.Int_lin_eq ([ (1, 1); (-30, y) ], -30)) ks
    && (M.var m y).M.v_dom = M.Drange (0, 1));
  (* (a) and (b): each condition failing alone keeps the model, physically. *)
  let kept what src =
    let m0 = build src in
    let m = with_element_scale (fun () -> Compile.rewrite_elements m0) in
    check (Printf.sprintf "D-0392 (a): not rewritten when %s" what) (m == m0)
  in
  kept "x is also in an all_different (condition 1)"
    (element_scale_src ~extra:"var 0..40: z;\nconstraint all_different_int([x, z]);" ());
  kept "a second element names x (condition 1)"
    (element_scale_src
       ~extra:"var 1..3: j;\nconstraint array_int_element(j, [0, 20, 40], x);" ());
  kept "x is the index of another element (condition 1)"
    (element_scale_src
       ~extra:"var 0..9: z;\nconstraint array_int_element(x, [1, 2, 3], z);" ());
  kept "x has a set domain (condition 2)" (element_scale_src ~x:"var {0, 20, 40}: x;" ());
  kept "V has one value (condition 4)" (element_scale_src ~arr:"[20, 20, 20]" ());
  kept "the auxiliary would be wider than an eighth (condition 4)"
    (element_scale_src ~arr:"[0, 3, 40]" ());
  with_bits_above None (fun () ->
      kept "--bits-above none (condition 3)" (element_scale_src ()));
  (let m0 = build (element_scale_src ()) in
   let config =
     { (Encoding.resolve_config None) with Encoding.e2e_request = Some "/nonexistent" }
   in
   let m =
     with_element_scale (fun () -> Compile.rewrite_elements ~encoding_config:config m0)
   in
   check "D-0392 (a): not rewritten under --e2e (condition 5)" (m == m0));
  (let m0 = build (element_scale_src ()) in
   let saved = !Compile.element_scale in
   Compile.element_scale := Some Compile.Scale_off;
   let m = Compile.rewrite_elements m0 in
   Compile.element_scale := saved;
   check "D-0392 (b): the switch off returns the model physically" (m == m0));
  (* (c) the same solutions over the original variables, on every point of the box. *)
  let same_solutions what src =
    let m0 = build src in
    let m = rewritten src in
    let n0 = M.nvars m0 in
    (* the declared values: [evaluate] reads the constraints, not the declarations *)
    let values (v : M.var) =
      match v.M.v_dom with
      | M.Dbool -> [ 0; 1 ]
      | M.Drange (l, u) -> List.init (u - l + 1) (fun k -> l + k)
      | M.Dset vs -> List.sort_uniq compare vs
    in
    let assign = Array.make (M.nvars m) 0 and ok = ref true and n_sol = ref 0 in
    (* every assignment of the original variables: it satisfies the original iff some
       value of the auxiliaries satisfies the rewritten model *)
    let rec aux k =
      if k = M.nvars m then evaluate m assign
      else
        List.exists
          (fun v ->
            assign.(k) <- v;
            aux (k + 1))
          (values (M.var m k))
    in
    let rec go k =
      if k = n0 then (
        let a = evaluate m0 (Array.sub assign 0 n0) and b = aux n0 in
        if a then incr n_sol;
        if a <> b then ok := false)
      else
        List.iter
          (fun v ->
            assign.(k) <- v;
            go (k + 1))
          (values (M.var m k))
    in
    go 0;
    check
      (Printf.sprintf "D-0392 (c): %s: the same %d solutions over the original variables"
         what !n_sol)
      (!ok && !n_sol > 0 && M.nvars m > n0)
  in
  same_solutions "the plain scene" (element_scale_src ());
  same_solutions "a value outside the hull, a negative offset" src;
  same_solutions "two results over one index"
    "var 1..4: i;\n\
     var 0..40: x;\n\
     var 0..60: z;\n\
     constraint array_int_element(i, [40, 0, 20, 40], x);\n\
     constraint array_int_element(i, [0, 60, 40, 20], z);\n\
     constraint int_lin_le([1, 1], [x, z], 60);\n\
     solve satisfy;\n";
  (* (d) end to end on the rewritten model, proofs checked. *)
  let scenes =
    [
      ( None,
        "D-0392 (d): two results, a bits sum, SAT",
        "var 1..3: i;\n\
         var 1..3: j;\n\
         var 0..40: x;\n\
         var 0..40: y;\n\
         var 0..80: o;\n\
         constraint array_int_element(i, [40, 20, 0], x);\n\
         constraint array_int_element(j, [0, 40, 20], y);\n\
         constraint int_lin_eq([1, 1, -1], [x, y, o], 0);\n\
         constraint int_lin_le([1], [o], 20);\n\
         constraint int_lin_le([-1], [o], -20);\n\
         constraint int_ne(i, j);\n\
         solve satisfy;\n" );
      ( None,
        "D-0392 (d): one index, two results whose sum is fixed, UNSAT",
        "var 1..3: i;\n\
         var 0..40: x;\n\
         var 0..40: y;\n\
         var 0..80: o;\n\
         constraint array_int_element(i, [0, 20, 40], x);\n\
         constraint array_int_element(i, [40, 20, 0], y);\n\
         constraint int_lin_eq([1, 1, -1], [x, y, o], 0);\n\
         constraint int_lin_le([1], [o], 30);\n\
         solve satisfy;\n" );
      (* an index over a set domain, which [brute_force] does not walk: the answers
         are (c)'s, i = 1 and x = -30 for the first, none for the second (x >= 1 needs
         position 3, outside the index's domain, or 60, outside x's hull) *)
      ( Some true,
        "D-0392 (d): a value outside the hull, a negative offset, an index hole, SAT",
        src );
      ( Some false,
        "D-0392 (d): the out-of-hull position is the only way, UNSAT",
        "var {1, 2, 4}: i;\n\
         var -30..30: x;\n\
         constraint array_int_element(i, [-30, 0, 30, 60], x);\n\
         constraint int_lin_le([-1], [x], -1);\n\
         solve satisfy;\n" );
    ]
  in
  List.iter
    (fun (expect_sat, title, src) ->
      let m = rewritten src in
      let c = Compile.compile m in
      let x = Option.get (M.find_var m "x") in
      check
        (title ^ ": rewritten, x on the bits encoding")
        (M.nvars m > M.nvars (build src)
        && Encoding.is_bits c.Compile.encoding (M.var m x).M.v_name);
      run_model_with ?expect_sat ~scale:true ~title ~src ())
    scenes

(* Under the solver's default, `--bits-above 0` (the tests' own default is the order
   encoding, [test_bits_default_is_order]), since condition 3 reads it. *)
let test_element_scale () = with_bits_above (Some 0) test_element_scale_body

let () =
  print_endline "";
  test_variable_identity ();
  test_objective_line_by_sink ();
  test_instance_counts ();
  test_normalise_terms ();
  test_constant_folding ();
  test_duplicate_coefficients ();
  test_ground_constraints ();
  test_disequalities ();
  test_rejections ();
  test_reified ();
  test_end_to_end ();
  test_element_shape ();
  test_element_oracle ();
  test_element_view ();
  test_element_defining_level_rule ();
  test_element_scale ();
  test_search_annotations ();
  test_search_annotated_proofs ();
  test_set_domain_holes ();
  test_gcc_constant_counts ();
  test_gcc_cover_repeats ();
  test_maxmin ();
  test_bits_maxmin_shape ();
  test_bits_eligibility ();
  test_bits_default_is_order ();
  test_bits_mixed_row_is_the_opb_row ();
  test_inverse_models ();
  test_member_models ();
  test_table_models ();
  test_circuit_models ();
  test_bin_packing_models ();
  test_diffn_relaxation_theorem ();
  test_diffn_models ();
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "\ncompile tests passed"
