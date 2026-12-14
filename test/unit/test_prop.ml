(* Unit tests for propagators (lib/core/prop/).

   M1-T7a: the int_lin_le reference propagator (lib/core/prop/linear.ml) and the shared
   chain helper it uses (lib/core/prop/order_reason.ml, docs/DECISIONS.md D-0010).
   Follows test_core.ml's shape: a [check] counter, one function per area, exit 1 on any
   failure. See docs/INVARIANTS.md for I-P1..I-P4, which the sections below are named
   after.

   M1-T8 adds int_lin_eq, int_le, int_lt, int_eq (lib/core/prop/lin_eq.ml,
   lib/core/prop/int_le.ml, int_lt.ml, int_eq.ml). All four delegate their actual
   propagation to [Linear]/[Lin_eq], so their explanations are, unmodified, exactly
   [Linear]'s [Cut (Trivial, Linear (units, units_rhs), 1, 1)] shape -- the sections
   below re-run [Linear]'s own I-P1..I-P4 style checks against them (soundness,
   checking, idempotence, the max-attainable guard) and, per this task, add one
   end-to-end veripb check per propagator with a multi-step bound-fact chain, the case
   D-0010 shows is the one a green suite can otherwise miss entirely. *)

module Domain = Baguette_core.Domain
module Counters = Baguette_core.Counters
module Store = Baguette_core.Store
module Var = Baguette_core.Var
module Explanation = Baguette_core.Explanation
module Reason = Baguette_core.Reason
module Propagator = Baguette_core.Propagator
module Linear = Baguette_core.Linear
module Lin_eq = Baguette_core.Lin_eq
module Int_le = Baguette_core.Int_le
module Int_lt = Baguette_core.Int_lt
module Int_eq = Baguette_core.Int_eq
module Order_reason = Baguette_core.Order_reason
module Lit = Baguette_proof.Lit
module Opb = Baguette_proof.Opb
module Writer = Baguette_proof.Writer
module Encoding = Baguette_proof.Encoding
module Justify = Baguette_core.Justify
module Ne = Baguette_core.Ne
module Trace = Baguette_core.Trace
module Engine = Baguette_core.Engine
module Oracle = Baguette_core.Oracle
module Search = Baguette_core.Search
module Checked = Baguette_core.Checked

(* M2-L12/D-0052: bool_clause.ml was widened to general order literals and renamed
   [Clause]; the Boolean face this file exercises is [Clause.make] plus the DOMAIN-
   declaring submodules. Aliased under the old name so that every check below still says
   which propagator it is about. What the widening ADDED is tested in test_clause.ml. *)
module Bool_clause = Baguette_core.Clause
module Bool2int = Baguette_core.Bool2int
module Reif = Baguette_core.Reif
module Reif_lin_le = Baguette_core.Reif_lin_le
module Reif_lin_eq = Baguette_core.Reif_lin_eq
module Flatzinc = Baguette_flatzinc
module Compile = Baguette_flatzinc.Compile
module Model = Baguette_flatzinc.Model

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

(* Stands in for "some earlier derivation already established this", which is what
   [Explanation.trivial] meant at the setup pushes throughout this file until M1-T31
   deleted it. [Model_row] is the honest spelling of that -- a bound that came from a
   row -- and it keeps these setups on [linear.ml]'s citing path, which is what the
   shape tests below are about. The four [decision_scene_*] builders deliberately do
   NOT use it: what they simulate is a search decision, and that is now a different
   constructor with a different rendering (M1-T50). The id is out of range of every
   encoding in this file on purpose: nothing renders this citation, and if something
   ever did, veripb would reject the id rather than quietly accept a plausible one. *)
let placeholder_reason = Explanation.model_row 901

(* The same placeholder as ONE [Reason.justified], which is the shape every store mutator
   takes since M2-T8 (D-0026): the justification above plus [Reason.none]. The reason is
   empty because these setups are about [linear.ml]'s *citing* path and not about the
   trace line; a test that wants facts on the entry builds its own reason (see
   [test_trace_facts] and the D-0026 tests at the end of this file). It has to be written
   out, which is the point of the collapse -- before M2-T8 [Store.set_lo] meant
   "no facts" silently and [set_lo_with_facts] was the opt-in. *)
let placeholder_pruning = Reason.because ~concludes:None Reason.none placeholder_reason

let check name cond =
  if cond then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n" name)

(* ------------------------------------------------------------------- helpers *)

let mk_store bounds =
  (* [bounds] : (name, lo, hi) list, one per variable, in Var.of_int order. These are
     the *declared* domains: nothing here ever mutates them behind a propagator's back
     except a test that deliberately wants to simulate an earlier propagator having
     already narrowed a variable (D-0010: declared vs. current). *)
  let names = Array.of_list (List.map (fun (n, _, _) -> n) bounds) in
  let domains = Array.of_list (List.map (fun (_, lo, hi) -> Domain.make lo hi) bounds) in
  Store.create ~names ~domains

let var i = Var.of_int i

(* Cartesian product of a list of (lo, hi) ranges, as int lists in the same order. *)
let rec cartesian ranges =
  match ranges with
  | [] -> [ [] ]
  | (lo, hi) :: rest ->
      let tails = cartesian rest in
      List.concat_map
        (fun v -> List.map (fun t -> v :: t) tails)
        (List.init (hi - lo + 1) (fun k -> lo + k))

let satisfies coeffs rhs assignment =
  List.fold_left2 (fun acc a v -> acc + (a * v)) 0 coeffs assignment <= rhs

(* Decode the value an order-encoding literal names, undoing the [le] encoding's +1
   shift (lib/proof/lit.ml: [le x v = neg (Ge (x, v + 1))]). *)
let decode_bound (l : Lit.t) =
  match l.Lit.v with
  | Lit.Ge (_, v) -> if l.Lit.positive then v else v - 1
  | Lit.Eq (_, v) -> v
  | Lit.Bit _ -> invalid_arg "decode_bound: a bit is not a bound"

(* The largest value a Linear row's term list can attain: each literal is 0/1, so a
   term with coefficient [a] contributes at most [max a 0]. A row whose own terms can
   never reach its stated [rhs] is unsatisfiable and no proof state accepts it -
   docs/DECISIONS.md D-0010 was exactly a row that failed this. *)
let max_attainable lterms = List.fold_left (fun acc (a, _) -> acc + max a 0) 0 lterms

(* ----------------------------------------------------- D-0013 Combine shape checks *)

(* D-0013: verify one summand of a [Combine] against the term it stands for --
   [bounds]/[terms] are the index-aligned (name, decl_lo, decl_hi) / (coeff, var)
   lists the test built the propagator from, [idx] the term's position. Declared
   (current bound == declared bound) must render as [Weaken], derived (tighter than
   declared) must render as [Term] citing something -- never the other way around,
   which is exactly the D-0009 distinction D-0013 makes structural. A [Weaken]
   chain's own literals are checked against [Order_reason.weaken_declared]'s output
   verbatim (not just its length), and against I-D0010's max-attainable guard: the
   chain's own literals, all at 1, must reach at least its own contribution -- true
   by construction here, but asserted directly rather than assumed, per this task's
   own instruction that every explanation's row gets this check. *)
(* [~strict] holds when the caller's [coeff] is known to be exactly what the
   *producing* instance itself used internally (true for [Linear] driven directly --
   [test_conflict], [check_entailment_case], [test_multi_step_chain]). [Lin_eq]'s
   [ge] half negates every coefficient before handing it to [Linear.make] (see
   lib/core/prop/lin_eq.ml), so a generic checker fed the *un*negated [terms] cannot
   know, from the sign of [coeff] alone, which of [x]'s two bounds the *actual*
   producing half cared about -- only its magnitude survives negation. Non-strict
   mode checks exactly that: the summand's own coefficient magnitude, and, for a
   [Weaken], that its literals are [Order_reason.weaken_declared]'s output at
   *either* polarity (the actual polarity is determined by the sign the producing
   half really used, invisible here) -- still catching a wrong chain, wrong
   magnitude, or wrong-shaped summand, just not "should this have cited instead". *)
let verify_one_summand ?(strict = true) test_name store bounds idx coeff summand =
  let ok = ref true in
  let expect cond msg =
    if not cond then ok := false;
    check (Printf.sprintf "%s: %s" test_name msg) cond
  in
  let name, decl_lo, decl_hi = List.nth bounds idx in
  let mag = abs coeff in
  let pos_lits, pos_c = Order_reason.weaken_declared ~coeff:mag ~name ~decl_lo ~decl_hi in
  let neg_lits, neg_c =
    Order_reason.weaken_declared ~coeff:(-mag) ~name ~decl_lo ~decl_hi
  in
  (* M8-bits-encoding-T2 (D-0132 section 2.4): the summand is now the term's snapshot,
     [Explanation.Linear_term], and the weakening chain is what the ORDER arm renders it
     as -- [Explanation.For_tests.lt_axiom_lits], asserted against [Order_reason.weaken_declared]
     literal for literal, at the row's own coefficient magnitude. *)
  let check_weaken (r : Explanation.linear_term) =
    let lits = Explanation.For_tests.lt_axiom_lits r in
    let pos = List.map snd pos_lits and negs = List.map snd neg_lits in
    expect
      (lits = pos || lits = negs)
      (Printf.sprintf
         "%s: weaken chain matches Order_reason.weaken_declared (coeff magnitude %d)" name
         mag);
    expect
      (abs r.Explanation.lt_coeff = mag)
      (Printf.sprintf "%s: the term carries the row's coefficient magnitude %d" name mag);
    let contribution = if lits = pos then pos_c else neg_c in
    expect
      (max_attainable (List.map (fun l -> (mag, l)) lits) >= contribution)
      (Printf.sprintf "%s: weaken chain can attain its own contribution" name)
  in
  let not_linear_term s =
    expect false
      (Printf.sprintf "%s: int_lin_le builds only Linear_term summands, got %s" name
         (Explanation.summand_to_string s))
  in
  (if not strict then
     match summand with
     | Explanation.Linear_term r -> (
         expect
           (String.equal r.Explanation.lt_name name)
           (name ^ ": the term names its variable");
         match r.Explanation.lt_cited with
         | [] -> check_weaken r
         | _ :: _ ->
             expect
               (abs r.Explanation.lt_coeff = mag)
               (Printf.sprintf "%s: cited derived bound is scaled by abs(coeff) = %d" name
                  mag))
     | ( Explanation.Weaken _ | Explanation.Term _ | Explanation.Defining _
       | Explanation.Rows _ ) as s ->
         not_linear_term s
   else
     let d = Store.get store (var idx) in
     let still_declared =
       if coeff >= 0 then Domain.lo d <= decl_lo else Domain.hi d >= decl_hi
     in
     match summand with
     | Explanation.Linear_term r -> (
         expect
           (String.equal r.Explanation.lt_name name)
           (name ^ ": the term names its variable");
         match (r.Explanation.lt_cited, still_declared) with
         | [], true -> check_weaken r
         | _ :: _, false ->
             expect
               (abs r.Explanation.lt_coeff = mag)
               (Printf.sprintf "%s: cited derived bound is scaled by abs(coeff) = %d" name
                  mag)
         | [], false ->
             expect false
               (Printf.sprintf
                  "%s: bound is derived (tighter than declared) but the summand weakens \
                   instead of citing"
                  name)
         | _ :: _, true ->
             expect false
               (Printf.sprintf
                  "%s: bound is still declared but the summand cites instead of weakening"
                  name))
     | ( Explanation.Weaken _ | Explanation.Term _ | Explanation.Defining _
       | Explanation.Rows _ ) as s ->
         not_linear_term s);
  !ok

(* Verify a whole [Combine (summands, divisor)] against the row it came from:
   [excluded] is [Some idx], the pushed variable (excluded from the sum, divisor is
   [abs] its coefficient), or [None] for a row-level conflict (every term
   participates, divisor 1). Checks the base summand is [Term (1, Model_row _)] --
   never bare [Trivial], see explanation.ml's header on why -- and that every other
   nonzero term gets exactly one summand, verified by [verify_one_summand], in the
   same order as [terms]. *)
let verify_combine ?(strict = true) test_name store bounds terms expl ~excluded =
  let ok = ref true in
  let expect cond msg =
    if not cond then ok := false;
    check (Printf.sprintf "%s: %s" test_name msg) cond
  in
  match expl with
  | Explanation.Combine { divisor; _ } as c
    when match Explanation.summands_list c with [] -> false | _ :: _ -> true ->
      let base, rest =
        match Explanation.summands_list c with s :: r -> (s, r) | [] -> assert false
      in
      let expected_divisor =
        match excluded with None -> 1 | Some idx -> abs (fst (List.nth terms idx))
      in
      expect (divisor = expected_divisor) "divisor is abs(pushed coefficient), or 1";
      (match base with
      | Explanation.Term (1, Explanation.Model_row _) -> ()
      | _ -> expect false "first summand is Term (1, Model_row _), not Trivial");
      let expected_others =
        List.mapi (fun i t -> (i, t)) terms
        |> List.filter (fun (i, (a, _)) -> a <> 0 && Some i <> excluded)
      in
      if List.length rest <> List.length expected_others then
        expect false "one summand per nonzero, non-pushed term"
      else
        List.iter2
          (fun (idx, (coeff, _x)) summand ->
            if not (verify_one_summand ~strict test_name store bounds idx coeff summand)
            then ok := false)
          expected_others rest;
      !ok
  | _ ->
      expect false "top-level shape is Combine (_ :: _, _)";
      false

(* The bound a D-0013 derivation pushes, recomputed independently from the store
   rather than from the [Explanation.t] itself (I-P1's own discipline: check the
   *effect*, not the mechanism that produced it) -- the sum, over every *other*
   nonzero term, of its current minimum contribution ([term_min]'s own formula),
   subtracted from [rhs]. Matches [Linear.propagate]'s [max_term] exactly. *)
let others_min store terms ~excluded =
  List.mapi (fun i t -> (i, t)) terms
  |> List.filter (fun (i, (a, _)) -> a <> 0 && Some i <> excluded)
  |> List.fold_left
       (fun acc (idx, (a, _x)) ->
         let d = Store.get store (var idx) in
         acc + if a >= 0 then a * Domain.lo d else a * Domain.hi d)
       0

(* ---------------------------------------------------------- I-P1: soundness *)

(* Brute force: enumerate every assignment within the *original* box, compute which
   values of each variable have support (extend to a full solution of the constraint
   over that same box), run the propagator once, and check every value it kept a bound
   for is consistent with - and every value it excluded had no - support. Bounds-only
   propagation can only report a value absent by moving lo/hi past it, so "excluded" is
   simply "outside the propagated [lo, hi]". *)
let check_soundness_case name coeffs rhs ranges =
  let n = List.length coeffs in
  let bounds = List.mapi (fun i (lo, hi) -> (Printf.sprintf "x%d" i, lo, hi)) ranges in
  let assignments = cartesian ranges in
  let solutions = List.filter (satisfies coeffs rhs) assignments in
  let has_support i v = List.exists (fun sol -> List.nth sol i = v) solutions in
  let store = mk_store bounds in
  let raw_terms = List.mapi (fun i a -> (a, var i)) coeffs in
  let prop = Linear.make store raw_terms rhs ~row_id:1 in
  let result = Linear.propagate prop store in
  match result with
  | Propagator.Conflict _ ->
      (* Sound iff there really is no solution at all in the original box. *)
      check (Printf.sprintf "%s: conflict only when truly unsat" name) (solutions = [])
  | Propagator.Fixpoint ->
      let ok = ref true in
      for i = 0 to n - 1 do
        let lo, hi = List.nth ranges i in
        let d = Store.get store (var i) in
        for v = lo to hi do
          let supported = has_support i v in
          let kept = Domain.mem d v in
          (* I-P1: never remove a supported value. It is fine (bounds consistency,
             not domain consistency) to keep an unsupported one. *)
          if supported && not kept then ok := false
        done
      done;
      check (Printf.sprintf "%s: I-P1 no supported value removed" name) !ok

let test_soundness () =
  check_soundness_case "2 vars, positive coeffs" [ 1; 1 ] 2 [ (-3, 3); (-3, 3) ];
  check_soundness_case "2 vars, one negative coeff" [ 1; -1 ] 0 [ (-3, 3); (-3, 3) ];
  check_soundness_case "3 vars, mixed signs" [ 2; -1; 3 ] 4 [ (-3, 3); (-3, 3); (-3, 3) ];
  check_soundness_case "3 vars, one zero coeff" [ 1; 0; -2 ] 1
    [ (-2, 2); (-2, 2); (-2, 2) ];
  check_soundness_case "2 vars, all-negative coeffs" [ -2; -3 ] (-5) [ (-3, 3); (-3, 3) ];
  check_soundness_case "tight, likely conflict" [ 1; 1; 1 ] (-8)
    [ (-3, 3); (-3, 3); (-3, 3) ]

(* -------------------------------------------------------- bounds consistency *)

(* After [propagate] returns [Fixpoint], each variable's lo and hi must have support in
   the relaxation: an assignment of the *other* variables within their (already
   tightened) domains that, together with this bound, satisfies the constraint. *)
let test_bounds_consistency () =
  let coeffs = [ 2; -1; 3 ] and rhs = 4 in
  let ranges = [ (-3, 3); (-3, 3); (-3, 3) ] in
  let bounds = List.mapi (fun i (lo, hi) -> (Printf.sprintf "x%d" i, lo, hi)) ranges in
  let store = mk_store bounds in
  let raw_terms = List.mapi (fun i a -> (a, var i)) coeffs in
  let prop = Linear.make store raw_terms rhs ~row_id:1 in
  match Linear.propagate prop store with
  | Propagator.Conflict _ -> check "bounds consistency: expected Fixpoint" false
  | Propagator.Fixpoint ->
      let n = List.length coeffs in
      let current_ranges =
        List.init n (fun i ->
            let d = Store.get store (var i) in
            (Domain.lo d, Domain.hi d))
      in
      let has_support_for i target =
        (* fix i to [target], let the others range over their current domain *)
        let other_ranges = List.filteri (fun j _ -> j <> i) current_ranges in
        let others = cartesian other_ranges in
        List.exists
          (fun other ->
            let full = ref [] and k = ref 0 in
            for j = n - 1 downto 0 do
              if j = i then full := target :: !full
              else (
                full := List.nth other !k :: !full;
                incr k)
            done;
            satisfies coeffs rhs !full)
          others
      in
      let ok = ref true in
      for i = 0 to n - 1 do
        let lo, hi = List.nth current_ranges i in
        if not (has_support_for i lo) then ok := false;
        if not (has_support_for i hi) then ok := false
      done;
      check "bounds consistency: lo/hi of every var has support" !ok

(* -------------------------------------------------------------- I-P2/I-P3 *)

let test_idempotence () =
  let coeffs = [ 2; -1; 3 ] and rhs = 4 in
  let ranges = [ (-3, 3); (-3, 3); (-3, 3) ] in
  let bounds = List.mapi (fun i (lo, hi) -> (Printf.sprintf "x%d" i, lo, hi)) ranges in
  let store = mk_store bounds in
  let raw_terms = List.mapi (fun i a -> (a, var i)) coeffs in
  let prop = Linear.make store raw_terms rhs ~row_id:1 in
  (match Linear.propagate prop store with
  | Propagator.Conflict _ -> check "idempotence: expected Fixpoint first pass" false
  | Propagator.Fixpoint -> check "idempotence: first pass is a fixpoint result" true);
  let snap = Store.For_tests.snapshot store in
  (match Linear.propagate prop store with
  | Propagator.Conflict _ -> check "I-P2: second propagate must not conflict" false
  | Propagator.Fixpoint -> check "I-P2: second propagate reports Fixpoint" true);
  check "I-P2/I-P3: second propagate changed nothing"
    (Store.For_tests.same_domains store snap)

(* -------------------------------------------------------------------- conflict *)

let test_conflict () =
  (* 2x + 3y <= 1, x and y declared [0,3] but already known (some earlier propagator)
     to be >= 1 each: min is 2+3=5 > 1. Declared bounds differ from current on
     purpose (D-0013's own case: both bounds here are derived, not declared, so the
     conflict cites rather than weakens both terms) -- at the declared bounds
     themselves the model row alone is already infeasible and needs no extra
     citation, which would make this a degenerate test of I-P1/I-P3 conflict
     reporting but not of the Combine shape. *)
  let bounds = [ ("x", 0, 3); ("y", 0, 3) ] in
  let store = mk_store bounds in
  let raw_terms = [ (2, var 0); (3, var 1) ] in
  let prop = Linear.make store raw_terms 1 ~row_id:1 in
  ignore (Store.set_lo store (var 0) 1 placeholder_pruning);
  ignore (Store.set_lo store (var 1) 1 placeholder_pruning);
  match Linear.propagate prop store with
  | Propagator.Fixpoint -> check "conflict: expected Conflict" false
  | Propagator.Conflict c ->
      let e = c.Store.c_why in
      (* [Explanation.For_tests.lits] walks into [Combine]'s [Weaken] summands but not into a
         [Term]'s cited explanation until *that* is forced -- and here both x and y
         are cited via [placeholder_reason] (standing in for "some earlier propagator
         already established this"), which carries no literals of its own
         (lib/core/explanation.ml: a [Model_row] is the row itself, an indivisible
         reference, not a set of literals to enumerate). An empty result
         is therefore the *correct* answer for this specific setup, not a smell --
         asserted directly since D-0013 changed what a legitimate answer looks like
         here (it used to always be nonempty, back when every "other var" reason was
         a literal chain regardless of whether it was declared or derived). *)
      check "conflict: reported" true;
      check "conflict: lits does not raise"
        (ignore (Explanation.For_tests.lits e);
         true);
      let e' = Explanation.force e in
      if verify_combine "conflict" store bounds raw_terms e' ~excluded:None then
        let max_term = 1 - others_min store raw_terms ~excluded:None in
        check "conflict: numeric contradiction (rhs - min contribution < 0)" (max_term < 0)

(* ---------------------------------------------------------- explanation entailment *)

(* Runs the propagator once, then inspects every trail entry it created: force the
   explanation and check, by direct arithmetic over the term list (not string
   comparison), that it really does entail the bound that got pushed - including that
   the row can attain its own rhs at all (docs/DECISIONS.md D-0010) and that every
   chain is the exact declared-bound-relative sequence. *)
let check_entailment_case name coeffs rhs bounds =
  let store = mk_store bounds in
  let raw_terms = List.mapi (fun i a -> (a, var i)) coeffs in
  let prop = Linear.make store raw_terms rhs ~row_id:1 in
  let before = Store.trail_length store in
  match Linear.propagate prop store with
  | Propagator.Conflict _ -> check (Printf.sprintf "%s: expected Fixpoint" name) false
  | Propagator.Fixpoint ->
      let after = Store.trail_length store in
      check (Printf.sprintf "%s: at least one pruning happened" name) (after > before);
      let entries = Store.For_tests.trail_entries store in
      (* [trail_entries] returns *newest first* (see store.ml): the entries this call
         added are exactly the first [after - before] of them. *)
      let new_entries = List.filteri (fun i _ -> i < after - before) entries in
      List.iter
        (fun (e : Store.entry) ->
          let pushed_idx =
            match
              List.find_opt
                (fun i -> Var.equal (var i) e.var)
                (List.mapi (fun i _ -> i) bounds)
            with
            | Some i -> i
            | None -> failwith "entailment test: pushed var not found by index"
          in
          let a, _ = List.nth raw_terms pushed_idx in
          let expl = Explanation.force (Store.explanation store e) in
          let shape_ok =
            verify_combine name store bounds raw_terms expl ~excluded:(Some pushed_idx)
          in
          if shape_ok then
            let max_term = rhs - others_min store raw_terms ~excluded:(Some pushed_idx) in
            let d_now = Store.get store e.var in
            if a > 0 then
              check
                (Printf.sprintf "%s: pushed hi matches floor division" name)
                (Domain.hi d_now = Linear.floordiv max_term a)
            else if a < 0 then
              check
                (Printf.sprintf "%s: pushed lo matches ceil division" name)
                (Domain.lo d_now = Linear.ceildiv max_term a)
            else check (Printf.sprintf "%s: zero coefficient never pushes" name) false)
        new_entries

let test_explanation_entailment () =
  check_entailment_case "positive coeffs push hi" [ 1; 1 ] (-2)
    [ ("x", -3, 3); ("y", -3, 3) ];
  check_entailment_case "negative coeff pushes lo" [ -1; 1 ] (-5)
    [ ("x", -3, 3); ("y", -3, 3) ];
  check_entailment_case "mixed signs, three vars" [ 2; -1; 3 ] (-2)
    [ ("x", -3, 3); ("y", -3, 3); ("z", -3, 3) ]

(* ------------------------------------------ multi-step chains (D-0010 regression) *)

(* Direct check of the shared helper: a bound several steps away from the declared one
   must produce the full contiguous chain, not a single literal, and the raw value
   must never leak into the coefficient. *)
let test_order_reason () =
  let terms, rhs = Order_reason.lower_bound_terms ~coeff:2 ~name:"x" ~decl_lo:0 3 in
  check "Order_reason: lower chain length" (List.length terms = 3);
  check "Order_reason: lower chain values"
    (List.map (fun (_, l) -> decode_bound l) terms = [ 1; 2; 3 ]);
  check "Order_reason: lower chain coefficients"
    (List.for_all (fun (a, _) -> a = 2) terms);
  check "Order_reason: lower chain rhs is coeff * count, not coeff * bound" (rhs = 6);
  check "Order_reason: lower chain literals are Lit.ge"
    (List.for_all (fun (_, l) -> l.Lit.positive) terms);

  let terms2, rhs2 = Order_reason.upper_bound_terms ~coeff:3 ~name:"y" ~decl_hi:5 2 in
  check "Order_reason: upper chain length" (List.length terms2 = 3);
  check "Order_reason: upper chain values"
    (List.map (fun (_, l) -> decode_bound l) terms2 = [ 2; 3; 4 ]);
  check "Order_reason: upper chain rhs is coeff * count" (rhs2 = 9);
  check "Order_reason: upper chain literals are negated (Lit.le)"
    (List.for_all (fun (_, l) -> not l.Lit.positive) terms2);

  check "Order_reason: lower chain at the declared bound is empty"
    (Order_reason.lower_bound_terms ~coeff:1 ~name:"x" ~decl_lo:0 0 = ([], 0));
  check "Order_reason: upper chain at the declared bound is empty"
    (Order_reason.upper_bound_terms ~coeff:1 ~name:"x" ~decl_hi:5 5 = ([], 0))

(* D-0013's two term shapes, each with a coefficient other than 1 (docs/DECISIONS.md
   D-0013: "unit-coefficient tests prove nothing about [division]"; the task behind
   this module makes the same point about the chain literals) and, for the citing
   case, a bound more than one step from declared:

   1. "Cite": x's bound was already tightened by an earlier step (simulated here by
      pushing it with [placeholder_reason] before running this propagator, standing
      in for whatever real derivation established it -- this test only cares that
      *something* is cited, not what). The summand for x must be [Term], scaled by
      [abs coeff], never a [Weaken] chain, however many steps away from declared it
      is.
   2. "Weaken": x is left at its declared bound entirely untouched. The summand must
      be [Weaken], and -- this is the D-0013 shape a unit coefficient cannot
      exercise -- its chain spans x's *whole* declared width (not a prefix relative
      to any current value, there being no "current" to be relative to) at
      coefficient [abs coeff] per literal, polarity determined by the *sign* of
      coeff (see [Order_reason.weaken_declared]'s header). *)
let test_multi_step_chain () =
  let run_case name ~coeffs ~rhs ~bounds ~x_setup =
    let store = mk_store bounds in
    let raw_terms = List.mapi (fun i a -> (a, var i)) coeffs in
    let prop = Linear.make store raw_terms rhs ~row_id:1 in
    (match x_setup store with
    | None -> ()
    | Some (set, bound) -> (
        match set store (var 0) bound placeholder_pruning with
        | Store.Changed -> ()
        | _ -> check (Printf.sprintf "%s: setup prune applied" name) false));
    let before = Store.trail_length store in
    match Linear.propagate prop store with
    | Propagator.Conflict _ -> check (Printf.sprintf "%s: expected Fixpoint" name) false
    | Propagator.Fixpoint -> (
        let after = Store.trail_length store in
        let entries =
          List.filteri
            (fun i _ -> i < after - before)
            (Store.For_tests.trail_entries store)
        in
        match
          List.find_opt (fun (e : Store.entry) -> Var.equal e.var (var 1)) entries
        with
        | None -> check (Printf.sprintf "%s: y was pushed" name) false
        | Some e ->
            let expl = Explanation.force (Store.explanation store e) in
            (* The Weaken cases carry real literals ([Explanation.For_tests.lits] must reach
               them); the cite cases legitimately may not (see test_conflict's own
               note on [Trivial]). *)
            if x_setup store = None then
              check
                (Printf.sprintf "%s: lits reaches into the weaken chain" name)
                (Explanation.For_tests.lits expl <> []);
            if verify_combine name store bounds raw_terms expl ~excluded:(Some 1) then
              let max_term = rhs - others_min store raw_terms ~excluded:(Some 1) in
              let d_now = Store.get store e.var in
              let b, _ = List.nth raw_terms 1 in
              if b > 0 then
                check
                  (Printf.sprintf "%s: y's pushed hi matches floor division" name)
                  (Domain.hi d_now = Linear.floordiv max_term b)
              else
                check
                  (Printf.sprintf "%s: y's pushed lo matches ceil division" name)
                  (Domain.lo d_now = Linear.ceildiv max_term b))
  in
  (* Cite, positive coefficient (2), bound seven steps above declared lo. *)
  run_case "multi-step cite (coeff 2, lower)" ~coeffs:[ 2; 1 ] ~rhs:6
    ~bounds:[ ("x", -5, 5); ("y", -5, 5) ]
    ~x_setup:(fun _ -> Some (Store.set_lo, 2));
  (* Cite, negative coefficient (-3), bound eight steps below declared hi. *)
  run_case "multi-step cite (coeff -3, upper)" ~coeffs:[ -3; 1 ] ~rhs:9
    ~bounds:[ ("x", -5, 5); ("y", -5, 5) ]
    ~x_setup:(fun _ -> Some (Store.set_hi, -3));
  (* Weaken, positive coefficient (3): x is left fully declared ([-5,5], 10 literals);
     the D-0013 shape a coefficient of 1 cannot exercise (D-0010's own regression was
     invisible at coefficient 1 for exactly this reason). *)
  run_case "multi-step weaken (coeff 3, lower)" ~coeffs:[ 3; 1 ] ~rhs:(-15)
    ~bounds:[ ("x", -5, 5); ("y", -5, 5) ]
    ~x_setup:(fun _ -> None);
  (* Weaken, negative coefficient (-2), x fully declared. *)
  run_case "multi-step weaken (coeff -2, upper)" ~coeffs:[ -2; 1 ] ~rhs:(-10)
    ~bounds:[ ("x", -5, 5); ("y", -5, 5) ]
    ~x_setup:(fun _ -> None)

(* ============================================================================
   M1-T8: int_lin_eq, int_le, int_lt, int_eq.

   All four delegate propagation wholesale to [Linear] (int_le, int_lt: directly;
   int_lin_eq, int_eq: via [Lin_eq], two [Linear] instances run to a shared
   fixpoint) -- see the module headers in lib/core/prop/{lin_eq,int_le,int_lt,int_eq}.ml
   for why. So every explanation any of them ever produces is, unmodified, [Linear]'s
   own [Cut (Trivial, Linear (units, units_rhs), 1, 1)] shape, and [verify_linear_shape]
   above already checks that shape against a set of (name, decl_lo, decl_hi) bounds and
   (coeff, var) terms regardless of which direction (le or ge) produced it: the
   coefficient check there only ever compares magnitudes ([abs orig_coeff]), and the
   chain-direction check reads the sign straight off the produced literal, not off the
   caller's [terms] list. So the original (unnegated) terms/bounds can always be handed
   to it, whichever of [Lin_eq]'s two [Linear] children actually pushed the bound. That
   is what makes reusing it here safe rather than a coincidence worth re-deriving. *)

(* D-0011: [Lin_eq.make]/[Int_eq.make] are no longer propagators -- they return a pair
   of ordinary [Linear.t] instances ([le], [ge]) for a caller (the engine) to post
   separately, each against its own model row. There is no library-level "run both to
   a shared fixpoint" any more: that alternation is the engine's job now (see
   lib/core/prop/lin_eq.ml's header for why). The soundness/checking/idempotence tests
   below still need to know what the *pair*, run to fixpoint, computes -- so this test
   file supplies that alternation itself, exactly the way a future engine will, but
   only as test-local glue for driving the black-box checks below. It is deliberately
   NOT reused by the veripb tests further down: those instead run [le]/[ge] as two
   separately-justified instances, which is the property D-0011 exists to protect. *)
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

(* Generic soundness harness, parameterised over [propagate]/[vars]-shaped functions and
   a [satisfies] predicate, so int_lin_eq / int_le / int_lt / int_eq do not each need a
   hand-copied version of [check_soundness_case] above. Only ever asserts I-P1 (never
   remove a supported value) -- exactly right for int_eq, which is bounds- not
   domain-consistent (see lib/core/prop/int_eq.ml's header): a brute-force check phrased
   as "no supported value removed" is silent about values int_eq is allowed to leave
   behind, which is the honest thing for this consistency level to check. *)
let check_generic_soundness name ~make ~propagate ~n ~ranges ~satisfies =
  let bounds = List.mapi (fun i (lo, hi) -> (Printf.sprintf "x%d" i, lo, hi)) ranges in
  let assignments = cartesian ranges in
  let solutions = List.filter satisfies assignments in
  let has_support i v = List.exists (fun sol -> List.nth sol i = v) solutions in
  let store = mk_store bounds in
  let prop = make store in
  match propagate prop store with
  | Propagator.Conflict _ ->
      check (Printf.sprintf "%s: conflict only when truly unsat" name) (solutions = [])
  | Propagator.Fixpoint ->
      let ok = ref true in
      for i = 0 to n - 1 do
        let lo, hi = List.nth ranges i in
        let d = Store.get store (var i) in
        for v = lo to hi do
          if has_support i v && not (Domain.mem d v) then ok := false
        done
      done;
      check (Printf.sprintf "%s: I-P1 no supported value removed" name) !ok

let test_lin_eq_soundness () =
  let case name coeffs rhs ranges =
    check_generic_soundness name
      ~make:(fun store ->
        Lin_eq.make store (List.mapi (fun i a -> (a, var i)) coeffs) rhs ~le_id:1 ~ge_id:2)
      ~propagate:propagate_pair ~n:(List.length coeffs) ~ranges
      ~satisfies:(fun a ->
        List.fold_left2 (fun acc c v -> acc + (c * v)) 0 coeffs a = rhs)
  in
  case "int_lin_eq: 2 vars, positive coeffs" [ 1; 1 ] 2 [ (-3, 3); (-3, 3) ];
  case "int_lin_eq: 2 vars, one negative coeff" [ 1; -1 ] 0 [ (-3, 3); (-3, 3) ];
  case "int_lin_eq: 3 vars, mixed signs" [ 2; -1; 3 ] 4 [ (-3, 3); (-3, 3); (-3, 3) ];
  case "int_lin_eq: 3 vars, one zero coeff" [ 1; 0; -2 ] 1 [ (-2, 2); (-2, 2); (-2, 2) ];
  case "int_lin_eq: all-negative coeffs" [ -2; -3 ] (-5) [ (-3, 3); (-3, 3) ];
  case "int_lin_eq: unsatisfiable target" [ 1; 1; 1 ] (-20) [ (-3, 3); (-3, 3); (-3, 3) ]

let test_compare_soundness () =
  let case name make propagate rel ranges =
    check_generic_soundness name ~make ~propagate ~n:2 ~ranges ~satisfies:(fun a ->
        match a with [ x; y ] -> rel x y | _ -> false)
  in
  case "int_le: overlapping ranges"
    (fun store -> Int_le.make store (var 0) (var 1) ~row_id:1)
    Int_le.propagate ( <= )
    [ (-3, 3); (-3, 3) ];
  case "int_le: disjoint, x strictly above y's range"
    (fun store -> Int_le.make store (var 0) (var 1) ~row_id:1)
    Int_le.propagate ( <= )
    [ (2, 5); (-5, -2) ];
  case "int_lt: overlapping ranges"
    (fun store -> Int_lt.make store (var 0) (var 1) ~row_id:1)
    Int_lt.propagate ( < )
    [ (-3, 3); (-3, 3) ];
  case "int_lt: touching ranges (x may equal y's lo, still < possible)"
    (fun store -> Int_lt.make store (var 0) (var 1) ~row_id:1)
    Int_lt.propagate ( < )
    [ (0, 3); (0, 3) ]

let test_int_eq_soundness () =
  let case name ranges =
    check_generic_soundness name
      ~make:(fun store -> Int_eq.make store (var 0) (var 1) ~le_id:1 ~ge_id:2)
      ~propagate:propagate_pair ~n:2 ~ranges
      ~satisfies:(fun a -> match a with [ x; y ] -> x = y | _ -> false)
  in
  case "int_eq: overlapping ranges" [ (-3, 3); (-1, 5) ];
  case "int_eq: disjoint ranges (unsat)" [ (0, 2); (5, 8) ];
  case "int_eq: nested ranges" [ (-5, 5); (-2, 2) ]

(* ------------------------------------------------- I-P3: checking, all fixed *)

(* With every variable fixed to a single value, a propagator must report Conflict iff
   the assignment violates its constraint -- and nothing else, since there is nothing
   left to prune. [make] runs before [Store.fix] so the propagator's frozen declared
   bounds are the wide ones, exactly as test_conflict above does with [Store.set_lo]. *)
let test_checking () =
  let run_eq bounds coeffs rhs fix_values expect_conflict label =
    let store = mk_store bounds in
    let prop =
      Lin_eq.make store (List.mapi (fun i a -> (a, var i)) coeffs) rhs ~le_id:1 ~ge_id:2
    in
    List.iteri
      (fun i v -> ignore (Store.fix store (var i) v placeholder_pruning))
      fix_values;
    match propagate_pair prop store with
    | Propagator.Conflict _ -> check label expect_conflict
    | Propagator.Fixpoint -> check label (not expect_conflict)
  in
  run_eq
    [ ("x", 0, 3); ("y", 0, 3) ]
    [ 1; 1 ] 3 [ 1; 2 ] false
    "I-P3 int_lin_eq: satisfying fixed assignment is not a conflict";
  run_eq
    [ ("x", 0, 3); ("y", 0, 3) ]
    [ 1; 1 ] 3 [ 1; 3 ] true "I-P3 int_lin_eq: violating fixed assignment is a conflict";
  let run_le make propagate bounds fix_values expect_conflict label =
    let store = mk_store bounds in
    let prop = make store in
    List.iteri
      (fun i v -> ignore (Store.fix store (var i) v placeholder_pruning))
      fix_values;
    match propagate prop store with
    | Propagator.Conflict _ -> check label expect_conflict
    | Propagator.Fixpoint -> check label (not expect_conflict)
  in
  run_le
    (fun store -> Int_le.make store (var 0) (var 1) ~row_id:1)
    Int_le.propagate
    [ ("x", 0, 5); ("y", 0, 5) ]
    [ 2; 2 ] false "I-P3 int_le: x=2,y=2 (x<=y holds) is not a conflict";
  run_le
    (fun store -> Int_le.make store (var 0) (var 1) ~row_id:1)
    Int_le.propagate
    [ ("x", 0, 5); ("y", 0, 5) ]
    [ 3; 2 ] true "I-P3 int_le: x=3,y=2 (x<=y violated) is a conflict";
  run_le
    (fun store -> Int_lt.make store (var 0) (var 1) ~row_id:1)
    Int_lt.propagate
    [ ("x", 0, 5); ("y", 0, 5) ]
    [ 2; 3 ] false "I-P3 int_lt: x=2,y=3 (x<y holds) is not a conflict";
  run_le
    (fun store -> Int_lt.make store (var 0) (var 1) ~row_id:1)
    Int_lt.propagate
    [ ("x", 0, 5); ("y", 0, 5) ]
    [ 2; 2 ] true "I-P3 int_lt: x=2,y=2 (x<y violated) is a conflict";
  run_le
    (fun store -> Int_eq.make store (var 0) (var 1) ~le_id:1 ~ge_id:2)
    propagate_pair
    [ ("x", 0, 5); ("y", 0, 5) ]
    [ 3; 3 ] false "I-P3 int_eq: x=3,y=3 is not a conflict";
  run_le
    (fun store -> Int_eq.make store (var 0) (var 1) ~le_id:1 ~ge_id:2)
    propagate_pair
    [ ("x", 0, 5); ("y", 0, 5) ]
    [ 3; 4 ] true "I-P3 int_eq: x=3,y=4 is a conflict"

(* ------------------------------------------------------- idempotence at the interface *)

let test_new_idempotence () =
  let run_twice name make propagate bounds =
    let store = mk_store bounds in
    let prop = make store in
    (match propagate prop store with
    | Propagator.Conflict _ ->
        check (Printf.sprintf "%s: expected Fixpoint first pass" name) false
    | Propagator.Fixpoint -> check (Printf.sprintf "%s: first pass is Fixpoint" name) true);
    let snap = Store.For_tests.snapshot store in
    (match propagate prop store with
    | Propagator.Conflict _ ->
        check (Printf.sprintf "%s: second propagate must not conflict" name) false
    | Propagator.Fixpoint ->
        check (Printf.sprintf "%s: second propagate reports Fixpoint" name) true);
    check
      (Printf.sprintf "%s: second propagate changed nothing" name)
      (Store.For_tests.same_domains store snap)
  in
  run_twice "int_lin_eq"
    (fun store ->
      Lin_eq.make store [ (2, var 0); (-1, var 1); (3, var 2) ] 4 ~le_id:1 ~ge_id:2)
    propagate_pair
    [ ("x", -3, 3); ("y", -3, 3); ("z", -3, 3) ];
  run_twice "int_le"
    (fun store -> Int_le.make store (var 0) (var 1) ~row_id:1)
    Int_le.propagate
    [ ("x", -3, 3); ("y", -3, 3) ];
  run_twice "int_lt"
    (fun store -> Int_lt.make store (var 0) (var 1) ~row_id:1)
    Int_lt.propagate
    [ ("x", -3, 3); ("y", -3, 3) ];
  run_twice "int_eq"
    (fun store -> Int_eq.make store (var 0) (var 1) ~le_id:1 ~ge_id:2)
    propagate_pair
    [ ("x", -5, 5); ("y", -2, 8) ]

(* ------------------------------------------------- explanation shape, per pruning *)

(* Runs [propagate] once and checks every trail entry it created is a D-0013
   [Combine], verified by [verify_combine] against whichever term the entry's own
   variable is at. *)
let check_all_entries_shape name store bounds terms before =
  let after = Store.trail_length store in
  check (Printf.sprintf "%s: at least one pruning happened" name) (after > before);
  let entries = Store.For_tests.trail_entries store in
  let new_entries = List.filteri (fun i _ -> i < after - before) entries in
  List.iter
    (fun (e : Store.entry) ->
      let pushed_idx =
        match
          List.find_opt
            (fun i -> Var.equal (var i) e.var)
            (List.mapi (fun i _ -> i) bounds)
        with
        | Some i -> i
        | None -> failwith (name ^ ": pushed var not found by index")
      in
      let expl = Explanation.force (Store.explanation store e) in
      ignore
        (verify_combine ~strict:false name store bounds terms expl
           ~excluded:(Some pushed_idx)))
    new_entries

let test_lin_eq_entailment () =
  let bounds = [ ("x", -3, 3); ("y", -3, 3); ("z", -3, 3) ] in
  let terms = [ (2, var 0); (-1, var 1); (3, var 2) ] in
  let store = mk_store bounds in
  let prop = Lin_eq.make store terms 4 ~le_id:1 ~ge_id:2 in
  let before = Store.trail_length store in
  match propagate_pair prop store with
  | Propagator.Conflict _ -> check "int_lin_eq entailment: expected Fixpoint" false
  | Propagator.Fixpoint ->
      check_all_entries_shape "int_lin_eq entailment" store bounds terms before

(* [make] must run before the simulated earlier pruning, not after -- D-0010's own
   rule ("[make] therefore reads each variable's domain out of the store at
   construction time ... this has to happen before anything ... has narrowed it"),
   restated here because getting the order backwards doesn't fail loudly: it just
   quietly captures the *narrowed* domain as "declared", so the citing case this
   test means to exercise silently degenerates into weakening an already-tight
   declared range instead -- which is another D-0010-shaped trap a green suite can
   miss, this time in the test rather than the propagator. *)
let test_compare_entailment () =
  let bounds = [ ("x", -5, 5); ("y", -5, 5) ] in
  let terms = [ (1, var 0); (-1, var 1) ] in
  (let store = mk_store bounds in
   let prop = Int_le.make store (var 0) (var 1) ~row_id:1 in
   ignore (Store.set_lo store (var 0) 2 placeholder_pruning);
   let before = Store.trail_length store in
   match Int_le.propagate prop store with
   | Propagator.Conflict _ -> check "int_le entailment: expected Fixpoint" false
   | Propagator.Fixpoint ->
       check_all_entries_shape "int_le entailment" store bounds terms before);
  let terms_lt = [ (1, var 0); (-1, var 1) ] in
  let store2 = mk_store bounds in
  let prop2 = Int_lt.make store2 (var 0) (var 1) ~row_id:1 in
  ignore (Store.set_lo store2 (var 0) 2 placeholder_pruning);
  let before2 = Store.trail_length store2 in
  match Int_lt.propagate prop2 store2 with
  | Propagator.Conflict _ -> check "int_lt entailment: expected Fixpoint" false
  | Propagator.Fixpoint ->
      check_all_entries_shape "int_lt entailment" store2 bounds terms_lt before2

let test_int_eq_entailment () =
  let bounds = [ ("x", -5, 5); ("y", -5, 5) ] in
  let terms = [ (1, var 0); (-1, var 1) ] in
  let store = mk_store bounds in
  let prop = Int_eq.make store (var 0) (var 1) ~le_id:1 ~ge_id:2 in
  ignore (Store.set_hi store (var 1) 1 placeholder_pruning);
  let before = Store.trail_length store in
  match propagate_pair prop store with
  | Propagator.Conflict _ -> check "int_eq entailment: expected Fixpoint" false
  | Propagator.Fixpoint ->
      check_all_entries_shape "int_eq entailment" store bounds terms before

(* ============================================================================
   End-to-end veripb checks (I-X1), one per propagator, each with a bound fact two
   or more steps from its declared bound -- the case D-0010 shows a green suite can
   miss entirely at one step. Follows test/unit/test_justify.ml's
   [veripb_path]/[run_veripb]/[setup_int_lin_le] shape. *)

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

(* Compared by rule body, not by name: 3.0 introduces every derived constraint with a
   label (`@c17 rup ... ;`) and these expectations are about what the rule says. The
   label is checked where it means something -- by the checker, which rejects a citation
   of a name that was never bound -- rather than duplicated into every text pin here. *)
let has_line text line =
  List.exists
    (fun l -> String.equal line (Writer.For_tests.strip_label l))
    (String.split_on_char '\n' text)

(* A rule pinned by what it SAYS, through the module that wrote it. [Writer.For_tests.rule_body]
   takes the 3.0 label off the front and the terminator off the back, so one expectation
   means the same thing under both proof formats -- the rule the orchestrator's
   2.0-to-3.0 note leaves behind: a test that reads emitted proof text goes through
   [Writer]. *)
let has_rule text body =
  List.exists
    (fun l -> String.equal body (Writer.For_tests.rule_body l))
    (String.split_on_char '\n' text)

(* ---------------------------------------------------------------- M1-T42, measured

   The four builders below justify their pruning with a [pol] (an
   [Explanation.Combine]), and that makes them weak in a way D-0032's remedy does not
   reach. Both halves of this were measured before anything was changed, by deleting
   the facts from the justification each one exercises:

     build_int_lin_eq_multi   pol   fact as .opb row   ACCEPTED -- nothing went red
     build_int_le_multi       pol   fact as .opb row   ACCEPTED -- nothing went red
     build_int_lt_multi       pol   fact as .opb row   ACCEPTED -- nothing went red
     build_int_eq_multi       pol   fact as .opb row   ACCEPTED -- nothing went red
     test_lin_eq_pairing      pol   fact as .opb row   ACCEPTED -- nothing went red

   The reason is NOT D-0032's. A [rup] states a claim and the checker refutes a false
   one; a [pol] states a *derivation*, and veripb recomputes whatever the expression
   yields and accepts any well-formed one. Dropping a summand does not produce a false
   line, it produces a different -- weaker -- constraint, validly derived. So a factless
   control is impossible on a [pol]: there is nothing for the checker to refuse, whether
   or not the facts are model rows.

   Two things follow, and both are done below.

   1. What guards these four is an assertion on the emitted text: the derivation must
      cite the fact's id ([check_pol_cites]). That is a shape pin, and it is said to be
      one -- it is the same guard the int_ne builders already had in their verbatim
      [rup] pins, and it is what actually went red in the measurement above for those.

   2. The artefact that DOES carry a claim for these propagators is D-0018's trace line,
      which is what a real run writes for every pruning. So each of the four gets a
      second scene -- [decision_scene_*] below -- in D-0032's shape: the setup bound is
      established in the store alone, as a decision establishes it, the .opb holds only
      the propagator's own row, and the trace line is emitted and checked. Those scenes
      carry the factless controls, and there the control is real: with the fact in the
      store the claim alone is simply false of the model, and veripb rejects it.

   A finding from building scene 2, reported at the time rather than fixed because it
   was in lib/core: with the setup bound established by a *decision* (explanation
   [Trivial], which is what search.ml pushed), [linear.ml]'s [Snap_cite] cited that
   [Trivial], and [Justify.emit Trivial] answered [ctx.model_id ()] -- so the [Combine]
   emitted `pol <own row> <own row> +`, citing the propagator's own row where the fact
   should be. veripb accepted it, because a [pol] has no claim.

   **Fixed by M1-T50.** A decision's reason is [Explanation.Decision lit], not
   [Trivial]; [snapshot_source] takes a third branch, [Snap_assume], which weakens the
   term out of the row (a decision has no id to cite) while still contributing its
   literal to the trace fact. So the four [decision_scene_*] builders below now push a
   real decision, and the pol they would build no longer names the row twice. The trace
   line remains what scene 2 pins -- that has not changed, and neither has a byte of
   what these scenes emit. The shape itself is observed in test_matrix.ml, as
   [D_weaken_and_assume]. *)
let check_pol_cites base pbp w ~row ~fact =
  let text = read_file pbp in
  let want =
    Printf.sprintf "pol %s %s +" (Writer.For_tests.cite w row)
      (Writer.For_tests.cite w fact)
  in
  let ok = has_rule text want in
  if not ok then Printf.printf "     (actual proof text)\n%s\n" text;
  check (Printf.sprintf "%s: the pol cites the fact's id -- `%s`" base want) ok

let run_veripb ~name ~build =
  match veripb_path () with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- invariant I-X1 was NOT checked. Install it (see \
         docs/PROOF-FORMAT.md) and re-run; do not treat this as a pass.\n"
        name
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_prop_veripb" "" in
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

(* int_lin_eq: x1 + x2 = 4, x1, x2 declared [0,5]. x2 is pinned to exactly 2 by a real
   model constraint (x2 <= 2 *and* x2 >= 2, i.e. x2 = 2 is asserted outright, four
   literals' worth of chain contribution split across upper and lower); the pruning we
   justify is x1's hi tightened by the >= (ge) half of the equality, whose reason cites
   x2's *upper*-bound chain -- x2's current hi (2) is three steps below its declared hi
   (5): x2 <= 2, x2 <= 3, x2 <= 4, strictly more than the one-step case D-0010 shows is
   not enough of a test. *)
let build_int_lin_eq_multi dir =
  let e = Encoding.create () in
  Encoding.declare_int e "x1" ~lo:0 ~hi:5;
  Encoding.declare_int e "x2" ~lo:0 ~hi:5;
  let c_x2_le = Encoding.add_constraint e (Opb.ge [ (1, Lit.le "x2" 2) ] 1) in
  let c_x2_ge = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x2" 2) ] 1) in
  let opb_terms, const = Encoding.linear_terms_int_lin_le e [ (1, "x1"); (1, "x2") ] in
  let geq_id, leq_id = Encoding.add_equality e opb_terms (4 - const) in
  ignore leq_id;
  let opb = Filename.concat dir "linteq_multi.opb" in
  let pbp = Filename.concat dir "linteq_multi.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x1 + x2 = 4; x2 = 2 (established)" ] e oc;
  close_out oc;
  let store =
    Store.create ~names:[| "x1"; "x2" |] ~domains:[| Domain.make 0 5; Domain.make 0 5 |]
  in
  let le, ge =
    Lin_eq.make store
      [ (1, Var.of_int 0); (1, Var.of_int 1) ]
      4 ~le_id:leq_id ~ge_id:geq_id
  in
  (match
     Store.set_hi store (Var.of_int 1) 2
       (Reason.because ~concludes:None Reason.none (Explanation.model_row c_x2_le))
   with
  | Store.Changed -> ()
  | _ -> failwith "build_int_lin_eq_multi: x2 <= 2 setup failed");
  (match
     Store.set_lo store (Var.of_int 1) 2
       (Reason.because ~concludes:None Reason.none (Explanation.model_row c_x2_ge))
   with
  | Store.Changed -> ()
  | _ -> failwith "build_int_lin_eq_multi: x2 >= 2 setup failed");
  (* D-0011: [le] and [ge] are two independently-justified instances, each posted (in
     a real engine) against its own model row -- run them here exactly as the engine
     would run two separately-watched propagators, one after the other. *)
  (match Linear.propagate le store with
  | Propagator.Conflict _ -> failwith "build_int_lin_eq_multi: le pass conflicted"
  | Propagator.Fixpoint -> ());
  let before = Store.trail_length store in
  (match Linear.propagate ge store with
  | Propagator.Conflict _ -> failwith "build_int_lin_eq_multi: ge pass conflicted"
  | Propagator.Fixpoint -> ());
  let after = Store.trail_length store in
  let entries =
    List.filteri (fun i _ -> i < after - before) (Store.For_tests.trail_entries store)
  in
  let entry =
    match
      List.find_opt (fun (en : Store.entry) -> Var.equal en.var (Var.of_int 0)) entries
    with
    | Some en -> en
    | None -> failwith "build_int_lin_eq_multi: x1's bound was never pushed by ge"
  in
  let expl = Explanation.force (Store.explanation store entry) in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let id = Justify.emit ctx expl in
  Writer.delete w id;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x1", 2); ("x2", 2) ]));
  close_out oc;
  check_pol_cites "int_lin_eq multi-step" pbp w ~row:geq_id ~fact:c_x2_le;
  (opb, pbp)

(* int_le: x <= y, x, y declared [0,5]. x >= 3 is established by a real model
   constraint, three steps above x's declared lo of 0 (x >= 1, x >= 2, x >= 3), and
   drives lo(y) up to 3 via int_le's own propagation -- the reason for that push cites
   x's full three-literal chain. *)
let build_int_le_multi dir =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:5;
  Encoding.declare_int e "y" ~lo:0 ~hi:5;
  let c_bound = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 3) ] 1) in
  let model_row = Encoding.add_int_lin_le e [ (1, "x"); (-1, "y") ] 0 in
  let opb = Filename.concat dir "intle_multi.opb" in
  let pbp = Filename.concat dir "intle_multi.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x <= y; x >= 3 (established)" ] e oc;
  close_out oc;
  let store =
    Store.create ~names:[| "x"; "y" |] ~domains:[| Domain.make 0 5; Domain.make 0 5 |]
  in
  let prop = Int_le.make store (Var.of_int 0) (Var.of_int 1) ~row_id:model_row in
  (match
     Store.set_lo store (Var.of_int 0) 3
       (Reason.because ~concludes:None Reason.none (Explanation.model_row c_bound))
   with
  | Store.Changed -> ()
  | _ -> failwith "build_int_le_multi: x >= 3 setup failed");
  let before = Store.trail_length store in
  (match Int_le.propagate prop store with
  | Propagator.Conflict _ -> failwith "build_int_le_multi: propagate conflicted"
  | Propagator.Fixpoint -> ());
  let after = Store.trail_length store in
  let entries =
    List.filteri (fun i _ -> i < after - before) (Store.For_tests.trail_entries store)
  in
  let entry =
    match
      List.find_opt (fun (en : Store.entry) -> Var.equal en.var (Var.of_int 1)) entries
    with
    | Some en -> en
    | None -> failwith "build_int_le_multi: y's bound was never pushed"
  in
  let expl = Explanation.force (Store.explanation store entry) in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let id = Justify.emit ctx expl in
  Writer.delete w id;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x", 3); ("y", 3) ]));
  close_out oc;
  check_pol_cites "int_le multi-step" pbp w ~row:model_row ~fact:c_bound;
  (opb, pbp)

(* int_lt: x < y, x, y declared [0,5]. x >= 3 established (three steps), driving
   lo(y) up to 4 via int_lt -- same chain shape as int_le above, checked separately
   since int_lt is a different rhs (-1) over the same two-term row, not a re-run of
   the same proof. *)
let build_int_lt_multi dir =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:5;
  Encoding.declare_int e "y" ~lo:0 ~hi:5;
  let c_bound = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 3) ] 1) in
  let model_row = Encoding.add_int_lin_le e [ (1, "x"); (-1, "y") ] (-1) in
  let opb = Filename.concat dir "intlt_multi.opb" in
  let pbp = Filename.concat dir "intlt_multi.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x < y; x >= 3 (established)" ] e oc;
  close_out oc;
  let store =
    Store.create ~names:[| "x"; "y" |] ~domains:[| Domain.make 0 5; Domain.make 0 5 |]
  in
  let prop = Int_lt.make store (Var.of_int 0) (Var.of_int 1) ~row_id:model_row in
  (match
     Store.set_lo store (Var.of_int 0) 3
       (Reason.because ~concludes:None Reason.none (Explanation.model_row c_bound))
   with
  | Store.Changed -> ()
  | _ -> failwith "build_int_lt_multi: x >= 3 setup failed");
  let before = Store.trail_length store in
  (match Int_lt.propagate prop store with
  | Propagator.Conflict _ -> failwith "build_int_lt_multi: propagate conflicted"
  | Propagator.Fixpoint -> ());
  let after = Store.trail_length store in
  let entries =
    List.filteri (fun i _ -> i < after - before) (Store.For_tests.trail_entries store)
  in
  let entry =
    match
      List.find_opt (fun (en : Store.entry) -> Var.equal en.var (Var.of_int 1)) entries
    with
    | Some en -> en
    | None -> failwith "build_int_lt_multi: y's bound was never pushed"
  in
  let expl = Explanation.force (Store.explanation store entry) in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let id = Justify.emit ctx expl in
  Writer.delete w id;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x", 3); ("y", 4) ]));
  close_out oc;
  check_pol_cites "int_lt multi-step" pbp w ~row:model_row ~fact:c_bound;
  (opb, pbp)

(* int_eq: x = y, x, y declared [0,5]. y <= 2 is established by a real model
   constraint, three steps below y's declared hi of 5 (y <= 2, y <= 3, y <= 4), which
   int_eq's le half turns into a push of x's hi down to 2, citing y's full
   three-literal upper chain. *)
let build_int_eq_multi dir =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:5;
  Encoding.declare_int e "y" ~lo:0 ~hi:5;
  let c_bound = Encoding.add_constraint e (Opb.ge [ (1, Lit.le "y" 2) ] 1) in
  let opb_terms, const = Encoding.linear_terms_int_lin_le e [ (1, "x"); (-1, "y") ] in
  let geq_id, leq_id = Encoding.add_equality e opb_terms (0 - const) in
  ignore geq_id;
  let opb = Filename.concat dir "inteq_multi.opb" in
  let pbp = Filename.concat dir "inteq_multi.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x = y; y <= 2 (established)" ] e oc;
  close_out oc;
  let store =
    Store.create ~names:[| "x"; "y" |] ~domains:[| Domain.make 0 5; Domain.make 0 5 |]
  in
  let le, _ge =
    Int_eq.make store (Var.of_int 0) (Var.of_int 1) ~le_id:leq_id ~ge_id:geq_id
  in
  (match
     Store.set_hi store (Var.of_int 1) 2
       (Reason.because ~concludes:None Reason.none (Explanation.model_row c_bound))
   with
  | Store.Changed -> ()
  | _ -> failwith "build_int_eq_multi: y <= 2 setup failed");
  let before = Store.trail_length store in
  (* D-0011: only [le] is run -- it alone is the instance whose model row (leq_id) we
     are about to justify against; [ge] is irrelevant to this pruning and posting it
     would just be extra queue churn a real engine schedule would also pay. *)
  (match Linear.propagate le store with
  | Propagator.Conflict _ -> failwith "build_int_eq_multi: le pass conflicted"
  | Propagator.Fixpoint -> ());
  let after = Store.trail_length store in
  let entries =
    List.filteri (fun i _ -> i < after - before) (Store.For_tests.trail_entries store)
  in
  let entry =
    match
      List.find_opt (fun (en : Store.entry) -> Var.equal en.var (Var.of_int 0)) entries
    with
    | Some en -> en
    | None -> failwith "build_int_eq_multi: x's bound was never pushed by le"
  in
  let expl = Explanation.force (Store.explanation store entry) in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let id = Justify.emit ctx expl in
  Writer.delete w id;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x", 2); ("y", 2) ]));
  close_out oc;
  check_pol_cites "int_eq multi-step" pbp w ~row:leq_id ~fact:c_bound;
  (opb, pbp)

(* ------------------------------ M1-T42 scene 2: the claim, and the factless control

   D-0032's shape, for the four integer propagators. The setup bound is established in
   the STORE and nowhere else -- as a decision establishes it, with no .opb row saying
   anything about it -- so the .opb holds exactly the propagator's own row(s). What is
   emitted is D-0018's trace line for the pruning: the claim, disjoined with the
   negation of the facts the propagator actually read. That line is the artefact that
   carries a claim, and it is the one a real run writes; the [pol] above cannot be
   controlled (see [check_pol_cites]'s header).

   With the fact in the store rather than in the model, `claim alone` is simply false of
   the .opb, so each [*_factless] control below is rejected by the checker -- and under
   a scene that posted the fact as a model row it would be ACCEPTED, which is the whole
   of D-0032 in one sentence. *)

let entry_since store before v what =
  let after = Store.trail_length store in
  let entries =
    List.filteri (fun i _ -> i < after - before) (Store.For_tests.trail_entries store)
  in
  match List.find_opt (fun (en : Store.entry) -> Var.equal en.Store.var v) entries with
  | Some en -> en
  | None -> failwith (what ^ ": the bound under test was never pushed")

(* Each scene returns (encoding, the pruning's trail entry, the pruned variable's name,
   the row Justify's ctx falls back to, a solution of the .opb). *)
let decision_scene_int_le () =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:5;
  Encoding.declare_int e "y" ~lo:0 ~hi:5;
  let row = Encoding.add_int_lin_le e [ (1, "x"); (-1, "y") ] 0 in
  let store =
    Store.create ~names:[| "x"; "y" |] ~domains:[| Domain.make 0 5; Domain.make 0 5 |]
  in
  let prop = Int_le.make store (Var.of_int 0) (Var.of_int 1) ~row_id:row in
  (match
     Store.set_lo store (Var.of_int 0) 3
       (Reason.because ~concludes:None Reason.none (Explanation.decision (Lit.ge "x" 3)))
   with
  | Store.Changed -> ()
  | _ -> failwith "decision_scene_int_le: the decision did not move x's bound");
  let before = Store.trail_length store in
  (match Int_le.propagate prop store with
  | Propagator.Conflict _ -> failwith "decision_scene_int_le: propagate conflicted"
  | Propagator.Fixpoint -> ());
  ( e,
    entry_since store before (Var.of_int 1) "decision_scene_int_le",
    "y",
    row,
    [ ("x", 3); ("y", 3) ] )

let decision_scene_int_lt () =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:5;
  Encoding.declare_int e "y" ~lo:0 ~hi:5;
  let row = Encoding.add_int_lin_le e [ (1, "x"); (-1, "y") ] (-1) in
  let store =
    Store.create ~names:[| "x"; "y" |] ~domains:[| Domain.make 0 5; Domain.make 0 5 |]
  in
  let prop = Int_lt.make store (Var.of_int 0) (Var.of_int 1) ~row_id:row in
  (match
     Store.set_lo store (Var.of_int 0) 3
       (Reason.because ~concludes:None Reason.none (Explanation.decision (Lit.ge "x" 3)))
   with
  | Store.Changed -> ()
  | _ -> failwith "decision_scene_int_lt: the decision did not move x's bound");
  let before = Store.trail_length store in
  (match Int_lt.propagate prop store with
  | Propagator.Conflict _ -> failwith "decision_scene_int_lt: propagate conflicted"
  | Propagator.Fixpoint -> ());
  ( e,
    entry_since store before (Var.of_int 1) "decision_scene_int_lt",
    "y",
    row,
    [ ("x", 3); ("y", 4) ] )

let decision_scene_int_eq () =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:5;
  Encoding.declare_int e "y" ~lo:0 ~hi:5;
  let opb_terms, const = Encoding.linear_terms_int_lin_le e [ (1, "x"); (-1, "y") ] in
  let geq_id, leq_id = Encoding.add_equality e opb_terms (0 - const) in
  let store =
    Store.create ~names:[| "x"; "y" |] ~domains:[| Domain.make 0 5; Domain.make 0 5 |]
  in
  let le, _ge =
    Int_eq.make store (Var.of_int 0) (Var.of_int 1) ~le_id:leq_id ~ge_id:geq_id
  in
  (match
     Store.set_hi store (Var.of_int 1) 2
       (Reason.because ~concludes:None Reason.none (Explanation.decision (Lit.le "y" 2)))
   with
  | Store.Changed -> ()
  | _ -> failwith "decision_scene_int_eq: the decision did not move y's bound");
  let before = Store.trail_length store in
  (match Linear.propagate le store with
  | Propagator.Conflict _ -> failwith "decision_scene_int_eq: le pass conflicted"
  | Propagator.Fixpoint -> ());
  ( e,
    entry_since store before (Var.of_int 0) "decision_scene_int_eq",
    "x",
    leq_id,
    [ ("x", 2); ("y", 2) ] )

let decision_scene_int_lin_eq () =
  let e = Encoding.create () in
  Encoding.declare_int e "x1" ~lo:0 ~hi:5;
  Encoding.declare_int e "x2" ~lo:0 ~hi:5;
  let opb_terms, const = Encoding.linear_terms_int_lin_le e [ (1, "x1"); (1, "x2") ] in
  let geq_id, leq_id = Encoding.add_equality e opb_terms (4 - const) in
  let store =
    Store.create ~names:[| "x1"; "x2" |] ~domains:[| Domain.make 0 5; Domain.make 0 5 |]
  in
  let le, ge =
    Lin_eq.make store
      [ (1, Var.of_int 0); (1, Var.of_int 1) ]
      4 ~le_id:leq_id ~ge_id:geq_id
  in
  (* x2 = 2, both bounds, by decision: two store pushes and not one .opb row. *)
  (match
     Store.set_hi store (Var.of_int 1) 2
       (Reason.because ~concludes:None Reason.none (Explanation.decision (Lit.le "x2" 2)))
   with
  | Store.Changed -> ()
  | _ -> failwith "decision_scene_int_lin_eq: x2 <= 2 did not move");
  (match
     Store.set_lo store (Var.of_int 1) 2
       (Reason.because ~concludes:None Reason.none (Explanation.decision (Lit.ge "x2" 2)))
   with
  | Store.Changed -> ()
  | _ -> failwith "decision_scene_int_lin_eq: x2 >= 2 did not move");
  (match Linear.propagate le store with
  | Propagator.Conflict _ -> failwith "decision_scene_int_lin_eq: le pass conflicted"
  | Propagator.Fixpoint -> ());
  let before = Store.trail_length store in
  (match Linear.propagate ge store with
  | Propagator.Conflict _ -> failwith "decision_scene_int_lin_eq: ge pass conflicted"
  | Propagator.Fixpoint -> ());
  ( e,
    entry_since store before (Var.of_int 0) "decision_scene_int_lin_eq",
    "x1",
    geq_id,
    [ ("x1", 2); ("x2", 2) ] )

(* [factless] deletes the facts, leaving the claim on its own -- exactly what a
   justification that forgot to record what it read would emit. *)
let write_trace_case dir ~file ~scene ~factless ~expect_lines =
  let e, (entry : Store.entry), target, row, sol = scene () in
  (* The scenes still report the row their propagator is about; nothing here resolves
     a row from the ctx any more (M1-T31). *)
  ignore row;
  let opb = Filename.concat dir (file ^ ".opb") in
  let pbp = Filename.concat dir (file ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ file ] e oc;
  close_out oc;
  let facts = if factless then [] else Reason.lits entry.Store.reason in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  (match Trace.claims e entry target with
  | [] -> failwith (file ^ ": the pruning under test moved no bound, so it has no claim")
  | claims ->
      List.iter
        (fun claim ->
          let id =
            Trace.emit_line ctx ~origin:(file ^ ": D-0018 trace line") ~claim ~facts
          in
          Writer.delete w id)
        claims);
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e sol));
  close_out oc;
  let text = read_file pbp in
  List.iter
    (fun line ->
      let ok = has_line text line in
      if not ok then Printf.printf "     (actual proof text)\n%s\n" text;
      check (Printf.sprintf "%s: emits `%s`" file line) ok)
    expect_lines;
  (opb, pbp)

let trace_builders =
  [
    ( "int_le",
      decision_scene_int_le,
      "rup +1 y_ge_3 +1 ~x_ge_3 >= 1 ;",
      "rup +1 y_ge_3 >= 1 ;" );
    ( "int_lt",
      decision_scene_int_lt,
      "rup +1 y_ge_4 +1 ~x_ge_3 >= 1 ;",
      "rup +1 y_ge_4 >= 1 ;" );
    ( "int_eq",
      decision_scene_int_eq,
      "rup +1 ~x_ge_3 +1 y_ge_3 >= 1 ;",
      "rup +1 ~x_ge_3 >= 1 ;" );
    ( "int_lin_eq",
      decision_scene_int_lin_eq,
      "rup +1 x1_ge_2 +1 x2_ge_3 >= 1 ;",
      "rup +1 x1_ge_2 >= 1 ;" );
  ]

(* ============================================================================
   D-0011: pairing. [Lin_eq.make]/[Int_eq.make] hand back TWO instances precisely so
   that each one justifies against exactly one model row, with nothing downstream ever
   having to inspect an explanation to guess which row it meant.

   Before M1-T12 this had to be checked by *trying* the wrong pairing and seeing
   whether veripb happened to catch it -- [Explanation.Trivial] carried no row
   identity of its own, so a caller could always cite it against the wrong
   [ctx.model_id] and the mistake was only ever a matter of proof-checker luck (see
   this file's history: it used to run that experiment and print a NOTE either way).

   [Explanation.Model_row] (docs/DECISIONS.md D-0013) removes the hazard structurally
   instead of by discipline: [Linear.make]'s [~row_id] bakes each instance's own row
   into every explanation it ever builds. The check below used to assert that by giving
   [ctx] a [model_id] thunk that failed if ever called and watching the proof verify
   anyway. M1-T31 finished the job and the assertion is now the type's: [Justify.ctx]
   has no [model_id] field, so there is no ambient row for a caller to get wrong, and
   [~row_id] is required rather than optional. What is left to check here is that the
   pairing is right -- that [le] names the `<=` row and [ge] the `>=` one -- which the
   checker still answers, because naming the wrong one of the two is a derivation
   veripb refuses. *)
let test_lin_eq_pairing () =
  let build dir =
    let e = Encoding.create () in
    Encoding.declare_int e "x1" ~lo:0 ~hi:5;
    Encoding.declare_int e "x2" ~lo:0 ~hi:5;
    let c_bound = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x2" 2) ] 1) in
    let opb_terms, const = Encoding.linear_terms_int_lin_le e [ (1, "x1"); (1, "x2") ] in
    let geq_id, leq_id = Encoding.add_equality e opb_terms (4 - const) in
    let opb = Filename.concat dir "linteq_pairing.opb" in
    let oc = open_out opb in
    Encoding.write_opb ~comments:[ "x1 + x2 = 4; x2 >= 2 (established)" ] e oc;
    close_out oc;
    let store =
      Store.create ~names:[| "x1"; "x2" |] ~domains:[| Domain.make 0 5; Domain.make 0 5 |]
    in
    let le, _ge =
      Lin_eq.make store
        [ (1, Var.of_int 0); (1, Var.of_int 1) ]
        4 ~le_id:leq_id ~ge_id:geq_id
    in
    (match
       Store.set_lo store (Var.of_int 1) 2
         (Reason.because ~concludes:None Reason.none (Explanation.model_row c_bound))
     with
    | Store.Changed -> ()
    | _ -> failwith "test_lin_eq_pairing: x2 >= 2 setup failed");
    let before = Store.trail_length store in
    (match Linear.propagate le store with
    | Propagator.Conflict _ -> failwith "test_lin_eq_pairing: le pass conflicted"
    | Propagator.Fixpoint -> ());
    let after = Store.trail_length store in
    let entries =
      List.filteri (fun i _ -> i < after - before) (Store.For_tests.trail_entries store)
    in
    let entry =
      match
        List.find_opt (fun (en : Store.entry) -> Var.equal en.var (Var.of_int 0)) entries
      with
      | Some en -> en
      | None -> failwith "test_lin_eq_pairing: x1's bound was never pushed by le"
    in
    let expl = Explanation.force (Store.explanation store entry) in
    let pbp = Filename.concat dir "linteq_pairing.pbp" in
    let oc = open_out pbp in
    let w = Writer.create ~comments:true ~audit:true oc in
    Encoding.start_proof e w;
    (* [expl]'s base is [Model_row leq_id]. This used to install a [~model_id] thunk
       that failed if consulted; M1-T31 deleted the field, so the property it asserted
       -- that nothing here resolves a row from ambient state -- now holds of the type
       rather than of this scene. *)
    let ctx = Justify.create ~writer:w ~encoding:e in
    let id = Justify.emit ctx expl in
    Writer.delete w id;
    Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e [ ("x1", 2); ("x2", 2) ]));
    close_out oc;
    (opb, pbp)
  in
  run_veripb
    ~name:
      "D-0011 pairing: le's explanation names its own row (Model_row leq_id) and still \
       verifies"
    ~build

(* ============================================================================
   M1-T9: int_ne and int_lin_ne (lib/core/prop/ne.ml), and the disequality rows
   lib/proof/encoding.ml posts for them.

   Three things are being tested here and it is worth keeping them apart, because
   this project has now had five findings that were invisible on the instance chosen
   to test the thing they broke (D-0009, D-0010, D-0012, D-0017, D-0018):

   1. the propagator's own behaviour -- I-P1 soundness by brute force, I-P3 checking,
      I-P2/I-P3 idempotence;
   2. the *text* of what is emitted -- the .opb rows and the [rup] line -- asserted
      verbatim, because the encoding is normative (docs/PROOF-FORMAT.md section 3) and
      a silent change of shape is exactly the class of defect D-0010 was;
   3. whether veripb accepts it (I-X1), including a deliberately wrong [rup] that it
      must *reject*. Without that last one, "veripb accepted our rup" says nothing:
      [rup] is the one rule that searches for its own justification, so a test that
      only ever feeds it true clauses cannot tell a correct explanation from a lucky
      one. This is the local version of M1-T15's point.

   Instance choice, deliberately one step past the smallest thing that works: every
   case below fixes its reason variables to values that are *interior* to their
   declared domains (so both halves of the "x <> v" clause are real literals, not
   dropped constants), prunes a value that is *interior* to the pruned variable's
   domain in at least one case (a genuine hole, not a bound move) and at a *bound* in
   another (where one half of the clause is dropped), and the int_lin_ne case uses
   three variables with coefficients 2, 3 and -1 rather than the +/-1 an int_ne would
   have exercised anyway. A disequality test where both variables are already fixed
   tests nothing at all. *)

let raises name f =
  match f () with exception _ -> check name true | _ -> check name false

(* Like [run_veripb], but the proof MUST be rejected. Used for the negative controls:
   a wrong explanation has to fail, or the positive checks prove nothing. *)
let run_veripb_rejects ~name ~build =
  match veripb_path () with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- invariant I-X1 was NOT checked. Install it (see \
         docs/PROOF-FORMAT.md) and re-run; do not treat this as a pass.\n"
        name
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_prop_veripb_neg" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let opb, pbp = build dir in
      let log = Filename.concat dir "log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
      in
      check (Printf.sprintf "%s (veripb rejects it, as it must)" name) (rc <> 0);
      List.iter (fun f -> try Sys.remove f with _ -> ()) [ opb; pbp; log ];
      try Sys.rmdir dir with _ -> ())

(* ---------------------------------------------- the "x <> v" clause, on its own *)

let test_ne_clause_lits () =
  let s lits = String.concat " " (List.map Lit.to_string lits) in
  let lits v = Encoding.ne_clause_lits ~name:"x" ~decl_lo:0 ~decl_hi:4 v in
  check "ne_clause_lits: an interior value gives both halves"
    (s (lits 2) = "~x_ge_2 x_ge_3");
  check "ne_clause_lits: at the declared lo, ~[x >= lo] is the constant false and drops"
    (s (lits 0) = "x_ge_1");
  check "ne_clause_lits: at the declared hi, [x >= hi+1] is the constant false and drops"
    (s (lits 4) = "~x_ge_4");
  (* A variable the model declares fixed cannot be different from that value: the
     clause is empty, i.e. false, which is the correct answer and not a degenerate
     one -- [Explanation.Clause []] renders as [rup >= 1 ;], a contradiction, and
     veripb accepts that line against a .opb whose ne rows are unsatisfiable. *)
  check "ne_clause_lits: a declared-fixed variable gives the empty (false) clause"
    (Encoding.ne_clause_lits ~name:"k" ~decl_lo:3 ~decl_hi:3 3 = []);
  raises "ne_clause_lits: a value outside the declared domain is an error" (fun () ->
      ignore (Encoding.ne_clause_lits ~name:"x" ~decl_lo:0 ~decl_hi:4 5));
  (* [Encoding.ne_clause] must agree with the explicit-bounds form: they are one
     implementation and the propagator calls the explicit one with bounds it froze at
     [make] time (D-0010), so a divergence would be invisible from the propagator. *)
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:4;
  check "ne_clause: the t-reading wrapper agrees with the explicit-bounds form"
    (Encoding.ne_clause e "x" 2 = lits 2)

(* ------------------------------------------------------- the .opb rows, verbatim *)

let test_ne_rows () =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:1 ~hi:2;
  Encoding.declare_int e "y" ~lo:1 ~hi:2;
  let before = Encoding.For_tests.n_constraints e in
  let id_a, id_b = Encoding.add_int_lin_ne e [ (1, "x"); (-1, "y") ] 0 in
  check "add_int_lin_ne: exactly two ids, consecutive"
    (id_b = id_a + 1 && id_a = before + 1);
  check "add_int_lin_ne: exactly two .opb lines"
    (Encoding.For_tests.n_constraints e - before = 2);
  (* The trap docs/PROOF-FORMAT.md section 2 records: an .opb line with '=' counts as
     TWO constraints for [f], which shifts every later id. These rows are plain '>='
     lines, and this is the assertion that says so rather than hoping. *)
  check "add_int_lin_ne: the f count still equals the id count (no '=' line)"
    (Opb.n_checker_constraints (Encoding.For_tests.constraints e)
    = Encoding.For_tests.n_constraints e);
  let rows = List.map Opb.constr_to_string (Encoding.For_tests.constraints e) in
  check "add_int_lin_ne: row A is the 'sum <= c-1' side, selected by the aux bool"
    (List.nth rows (before + 0) = "+1 ~x_ge_2 +1 y_ge_2 +2 _ne0_ge_1 >= 2 ;");
  check "add_int_lin_ne: row B is the 'sum >= c+1' side"
    (List.nth rows (before + 1) = "+1 x_ge_2 +1 ~y_ge_2 +2 ~_ne0_ge_1 >= 2 ;");
  (* The aux Boolean is order-encoded on [0,1] (D-0007), so it contributes no
     consistency clause of its own -- which is why the two rows above are the only
     two lines this call added. *)
  check "add_int_lin_ne: the aux bool is declared, under a name FlatZinc cannot spell"
    (Encoding.is_declared e "$ne0" && not (Encoding.is_declared e "_ne0"));
  let id_c, _ = Encoding.add_int_lin_ne e [ (1, "x") ] 2 in
  check "add_int_lin_ne: a second disequality mints a second aux bool"
    (Encoding.is_declared e "$ne1" && id_c = id_b + 1)

(* ---------------------------------------------------------- I-P1: soundness *)

let satisfies_ne coeffs rhs assignment =
  List.fold_left2 (fun acc a v -> acc + (a * v)) 0 coeffs assignment <> rhs

(* Brute force, in the same shape as [check_soundness_case] above but over the box
   *after* the pre-fixing, since a disequality infers nothing until all but one of its
   terms is fixed. [pre] is (index, value) pairs fixed before propagation, standing in
   for whatever earlier propagator or decision fixed them.

   Two directions are checked. I-P1 (never remove a supported value) is the one the
   invariant demands. The converse -- with exactly one term left unfixed, every
   *unsupported* value of it is removed -- is the strength claim this algorithm
   actually makes, and it is asserted separately so that a regression that quietly
   stopped pruning would show up as a strength failure rather than as nothing. *)
let check_ne_soundness_case name coeffs rhs ranges pre =
  let n = List.length coeffs in
  let bounds = List.mapi (fun i (lo, hi) -> (Printf.sprintf "x%d" i, lo, hi)) ranges in
  let store = mk_store bounds in
  let prop = Ne.make store (List.mapi (fun i a -> (a, var i)) coeffs) rhs in
  List.iter (fun (i, v) -> ignore (Store.fix store (var i) v placeholder_pruning)) pre;
  let cur =
    List.init n (fun i ->
        let d = Store.get store (var i) in
        (Domain.lo d, Domain.hi d))
  in
  let solutions = List.filter (satisfies_ne coeffs rhs) (cartesian cur) in
  let has_support i v = List.exists (fun sol -> List.nth sol i = v) solutions in
  let nonzero_unfixed =
    List.length
      (List.filteri
         (fun i a -> a <> 0 && not (Domain.is_fixed (Store.get store (var i))))
         coeffs)
  in
  match Ne.propagate prop store with
  | Propagator.Conflict _ ->
      check (Printf.sprintf "%s: conflict only when truly unsat" name) (solutions = [])
  | Propagator.Fixpoint ->
      let sound = ref true and strong = ref true in
      List.iteri
        (fun i (lo, hi) ->
          let d = Store.get store (var i) in
          for v = lo to hi do
            let supported = has_support i v and kept = Domain.mem d v in
            if supported && not kept then sound := false;
            if nonzero_unfixed <= 1 && (not supported) && kept then strong := false
          done)
        cur;
      check (Printf.sprintf "%s: I-P1 no supported value removed" name) !sound;
      check
        (Printf.sprintf "%s: with one term left, every unsupported value is removed" name)
        !strong

let test_ne_soundness () =
  check_ne_soundness_case "int_ne x<>y, y fixed interior" [ 1; -1 ] 0
    [ (0, 4); (0, 4) ]
    [ (1, 2) ];
  check_ne_soundness_case "int_ne x<>y, nothing fixed (must not prune)" [ 1; -1 ] 0
    [ (0, 4); (0, 4) ]
    [];
  check_ne_soundness_case "int_ne x<>y, y fixed at x's declared lo" [ 1; -1 ] 0
    [ (0, 4); (0, 4) ]
    [ (1, 0) ];
  check_ne_soundness_case "int_lin_ne 2a+3b-c<>5, a and b fixed" [ 2; 3; -1 ] 5
    [ (0, 4); (0, 4); (0, 4) ]
    [ (0, 2); (1, 1) ];
  (* The quotient is not an integer: 2a must equal 5 - 3b = 2 ... with b = 0 it is 5,
     odd, so nothing is prunable and the propagator must leave the domain alone. *)
  check_ne_soundness_case "int_lin_ne 2a+3b<>5, non-integral quotient" [ 2; 3 ] 5
    [ (0, 4); (0, 4) ]
    [ (1, 0) ];
  check_ne_soundness_case "int_lin_ne, target outside the reachable range" [ 1; 1 ] 99
    [ (0, 4); (0, 4) ]
    [ (1, 3) ];
  (* A zero coefficient is not part of the constraint: fixing the other two must still
     leave the disequality able to prune the one real unfixed term. *)
  check_ne_soundness_case "int_lin_ne with a zero coefficient" [ 1; 0; -1 ] 0
    [ (0, 4); (0, 4); (0, 4) ]
    [ (0, 2) ];
  check_ne_soundness_case "int_ne, negative domains" [ 1; -1 ] 0
    [ (-3, 3); (-3, 3) ]
    [ (1, -2) ]

(* -------------------------------------------------- I-P3 checking, I-P2 fixpoint *)

let test_ne_checking () =
  let run name coeffs rhs ranges fix_values expect_conflict =
    let bounds = List.mapi (fun i (lo, hi) -> (Printf.sprintf "x%d" i, lo, hi)) ranges in
    let store = mk_store bounds in
    let prop = Ne.make store (List.mapi (fun i a -> (a, var i)) coeffs) rhs in
    List.iteri
      (fun i v -> ignore (Store.fix store (var i) v placeholder_pruning))
      fix_values;
    match Ne.propagate prop store with
    | Propagator.Conflict _ -> check name expect_conflict
    | Propagator.Fixpoint -> check name (not expect_conflict)
  in
  run "I-P3 int_ne: x=2,y=3 (x<>y holds) is not a conflict" [ 1; -1 ] 0
    [ (0, 4); (0, 4) ]
    [ 2; 3 ] false;
  run "I-P3 int_ne: x=2,y=2 (x<>y violated) is a conflict" [ 1; -1 ] 0
    [ (0, 4); (0, 4) ]
    [ 2; 2 ] true;
  run "I-P3 int_lin_ne: 2a+3b-c=5 exactly is a conflict" [ 2; 3; -1 ] 5
    [ (0, 4); (0, 4); (0, 4) ]
    [ 2; 1 - 0; 2 ]
    true;
  run "I-P3 int_lin_ne: one off the forbidden total is not a conflict" [ 2; 3; -1 ] 5
    [ (0, 4); (0, 4); (0, 4) ]
    [ 2; 1; 1 ] false;
  (* A zero coefficient must not be able to make the sum wrong. *)
  run "I-P3 int_lin_ne: a zero coefficient contributes nothing to the check" [ 1; 0; -1 ]
    0
    [ (0, 4); (0, 4); (0, 4) ]
    [ 2; 3; 2 ] true

let test_ne_idempotence () =
  let run name coeffs rhs ranges pre =
    let bounds = List.mapi (fun i (lo, hi) -> (Printf.sprintf "x%d" i, lo, hi)) ranges in
    let store = mk_store bounds in
    let prop = Ne.make store (List.mapi (fun i a -> (a, var i)) coeffs) rhs in
    List.iter (fun (i, v) -> ignore (Store.fix store (var i) v placeholder_pruning)) pre;
    (match Ne.propagate prop store with
    | Propagator.Conflict _ ->
        check (Printf.sprintf "%s: expected Fixpoint first pass" name) false
    | Propagator.Fixpoint -> ());
    let snap = Store.For_tests.snapshot store in
    (match Ne.propagate prop store with
    | Propagator.Conflict _ ->
        check (Printf.sprintf "%s: I-P2 second propagate must not conflict" name) false
    | Propagator.Fixpoint ->
        check (Printf.sprintf "%s: I-P2 second propagate reports Fixpoint" name) true);
    check
      (Printf.sprintf "%s: I-P3 second propagate changed nothing" name)
      (Store.For_tests.same_domains store snap)
  in
  run "int_ne idempotence (interior hole)" [ 1; -1 ] 0 [ (0, 4); (0, 4) ] [ (1, 2) ];
  (* The pruning takes the domain from 2 values to 1, so the second pass sees every
     term fixed and must take the *checking* branch instead -- and must not report a
     conflict there, since the value it removed is exactly the one that would have. *)
  run "int_ne idempotence (pruning fixes the variable)" [ 1; -1 ] 0
    [ (2, 3); (0, 4) ]
    [ (1, 2) ];
  run "int_lin_ne idempotence" [ 2; 3; -1 ] 5
    [ (0, 4); (0, 4); (0, 4) ]
    [ (0, 2); (1, 1) ]

(* ============================================================================
   End-to-end: the emitted text, and veripb (I-X1).

   Each build posts the disequality as real .opb rows, narrows the store the way an
   earlier propagator would have, runs the propagator, renders the explanation it
   produced through [Justify], and hands the pair to veripb. [check_lines] asserts the
   emitted text verbatim first, so a shape change is reported as a shape change rather
   than only as a checker rejection several lines later. *)

(* Shared skeleton: declare [decls], post the disequality's two rows, fix [pre] IN THE
   STORE, propagate, pick out the trail entry for [target] (or the conflict), emit it,
   conclude SAT with [sat].

   M1-T42 / D-0032: [pre] used to be pinned by real `.opb` rows as well as in the store,
   and that was measured to weaken every builder below. With `x = 2` posted as a model
   row, the model itself entails `y <> 2`, so a [rup] claiming `y <> 2` with NO REASON AT
   ALL is still true and veripb accepts it, correctly -- the test was asking "is this
   reason valid?" when the property that matters is "is this reason valid *because of
   the facts it cites*?". Measured before it was changed, by deleting the facts from the
   emitted clause: `ne_hole`, `ne_bound` and `lin_ne` all still passed the checker
   (only their verbatim text pins went red), while `ne_conflict`, whose scene already
   held its facts in the store alone, was REJECTED -- which is what a control looks like
   when it works.

   So the facts are established in the store and nowhere else. That is also the faithful
   arrangement: in a real run a fixed value comes from a decision or from another
   propagator, and neither of those is a model row. [build_ne_factless] and
   [build_lin_ne_factless] are the controls this makes possible, and they are
   meaningless under the old scene. *)
let build_ne_case dir ~file ~decls ~terms ~rhs ~pre ~target ~sat ~expect_lines
    ?(corrupt = fun lits -> lits) () =
  let e = Encoding.create () in
  List.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) decls;
  let decl_name i =
    let n, _, _ = List.nth decls i in
    n
  in
  ignore (Encoding.add_int_lin_ne e (List.map (fun (a, i) -> (a, decl_name i)) terms) rhs);
  let opb = Filename.concat dir (file ^ ".opb") in
  let pbp = Filename.concat dir (file ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ file ] e oc;
  close_out oc;
  let store = mk_store (List.map (fun (n, lo, hi) -> (n, lo, hi)) decls) in
  let prop = Ne.make store (List.map (fun (a, i) -> (a, var i)) terms) rhs in
  List.iter
    (fun (i, v) ->
      match Store.fix store (var i) v placeholder_pruning with
      | Store.Changed | Store.Unchanged -> ()
      | Store.Conflict _ -> failwith (file ^ ": pre-fixing conflicted"))
    pre;
  let before = Store.trail_length store in
  let expl =
    match Ne.propagate prop store with
    | Propagator.Conflict c -> c.Store.c_why
    | Propagator.Fixpoint -> (
        let after = Store.trail_length store in
        let entries =
          List.filteri
            (fun i _ -> i < after - before)
            (Store.For_tests.trail_entries store)
        in
        match
          List.find_opt (fun (en : Store.entry) -> Var.equal en.var (var target)) entries
        with
        | Some en -> Store.explanation store en
        | None -> failwith (file ^ ": nothing was pruned from the target variable"))
  in
  let expl =
    match Explanation.force expl with
    | Explanation.Clause { lits; _ } -> Explanation.clause (corrupt lits)
    | other -> other
  in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let id = Justify.emit ctx expl in
  Writer.delete w id;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e sat));
  close_out oc;
  let text = read_file pbp in
  List.iter
    (fun line ->
      let ok = has_line text line in
      if not ok then Printf.printf "     (actual proof text)\n%s\n" text;
      check (Printf.sprintf "%s: emits `%s`" file line) ok)
    expect_lines;
  (opb, pbp)

(* x, y in [0,4], x <> y, with x pinned to 2 by two real model rows. 2 is interior to
   both declared domains, so the pruning is a genuine hole in y (lo and hi both stay
   put) and every literal of the clause is a real one -- the case a test that pinned x
   to 0 would have silently degenerated. *)
let build_ne_hole dir =
  build_ne_case dir ~file:"ne_hole"
    ~decls:[ ("x", 0, 4); ("y", 0, 4) ]
    ~terms:[ (1, 0); (-1, 1) ]
    ~rhs:0
    ~pre:[ (0, 2) ]
    ~target:1
    ~sat:[ ("x", 2); ("y", 3) ]
    ~expect_lines:
      [
        (* the claim (y <> 2) first, then the negation of its reason (x = 2):
           docs/DECISIONS.md D-0018's trace-line shape, literally *)
        "rup +1 ~y_ge_2 +1 y_ge_3 +1 ~x_ge_2 +1 x_ge_3 >= 1 ;";
      ]
    ()

(* The same model with the wrong value claimed: y <> 1 rather than y <> 2. It is not
   entailed (y = 1 is perfectly possible with x = 2), so veripb must reject it. This
   is what makes the positive case above mean something. *)
let build_ne_hole_wrong dir =
  build_ne_case dir ~file:"ne_hole_wrong"
    ~decls:[ ("x", 0, 4); ("y", 0, 4) ]
    ~terms:[ (1, 0); (-1, 1) ]
    ~rhs:0
    ~pre:[ (0, 2) ]
    ~target:1
    ~sat:[ ("x", 2); ("y", 3) ]
    ~expect_lines:[]
    ~corrupt:(fun _ ->
      Encoding.ne_clause_lits ~name:"y" ~decl_lo:0 ~decl_hi:4 1
      @ Encoding.ne_clause_lits ~name:"x" ~decl_lo:0 ~decl_hi:4 2)
    ()

(* The pruned value sits at the pruned variable's declared lo, so one half of its
   clause is the constant false and drops: the claim is the single literal y_ge_1.
   The reason variable is still pinned interior, so the reason keeps both halves. *)
let build_ne_bound dir =
  build_ne_case dir ~file:"ne_bound"
    ~decls:[ ("x", 0, 4); ("y", 0, 4) ]
    ~terms:[ (1, 0); (-1, 1) ]
    ~rhs:0
    ~pre:[ (0, 0) ]
    ~target:1
    ~sat:[ ("x", 0); ("y", 1) ]
    ~expect_lines:[ "rup +1 y_ge_1 +1 x_ge_1 >= 1 ;" ]
    ()

(* int_lin_ne with three variables and coefficients 2, 3, -1: 2a + 3b - c <> 5, with
   a = 2 and b = 1 established, so c <> 2 -- an interior hole in c, reached through a
   division by a coefficient that is neither 1 nor -1. *)
let build_lin_ne dir =
  build_ne_case dir ~file:"lin_ne"
    ~decls:[ ("a", 0, 4); ("b", 0, 4); ("c", 0, 4) ]
    ~terms:[ (2, 0); (3, 1); (-1, 2) ]
    ~rhs:5
    ~pre:[ (0, 2); (1, 1) ]
    ~target:2
    ~sat:[ ("a", 2); ("b", 1); ("c", 3) ]
    ~expect_lines:
      [ "rup +1 ~c_ge_2 +1 c_ge_3 +1 ~a_ge_2 +1 a_ge_3 +1 ~b_ge_1 +1 b_ge_2 >= 1 ;" ]
    ()

(* A conflict: x and y are both fixed to 2 by earlier propagation that this proof does
   not itself log, so the .opb is satisfiable and the [rup] line is checked on its own
   merits. The clause is the same function of the same data as a pruning's -- see
   ne.ml's header -- which is what this case exists to pin down. *)
let build_ne_conflict dir =
  build_ne_case dir ~file:"ne_conflict"
    ~decls:[ ("x", 0, 4); ("y", 0, 4) ]
    ~terms:[ (1, 0); (-1, 1) ]
    ~rhs:0
    ~pre:[ (0, 2); (1, 2) ]
    ~target:0
    ~sat:[ ("x", 1); ("y", 0) ]
    ~expect_lines:[ "rup +1 ~x_ge_2 +1 x_ge_3 +1 ~y_ge_2 +1 y_ge_3 >= 1 ;" ]
    ()

(* The factless controls, one per disequality propagator. D-0032: without these the
   test cannot distinguish a justification that works from a model that makes any
   justification work.

   Each emits the CLAIM ALONE -- `y <> 2`, unconditionally -- which is exactly what a
   propagator that pruned without recording the facts it read would write. It is false
   of the model (x is free, so y = 2 is perfectly possible), so veripb must reject it.
   Under the old scene, where `x = 2` was pinned by `.opb` rows, both of these are
   ACCEPTED: measured, not predicted. *)
let build_ne_factless dir =
  build_ne_case dir ~file:"ne_factless"
    ~decls:[ ("x", 0, 4); ("y", 0, 4) ]
    ~terms:[ (1, 0); (-1, 1) ]
    ~rhs:0
    ~pre:[ (0, 2) ]
    ~target:1
    ~sat:[ ("x", 2); ("y", 3) ]
    ~expect_lines:[ "rup +1 ~y_ge_2 +1 y_ge_3 >= 1 ;" ]
    ~corrupt:(fun _ -> Encoding.ne_clause_lits ~name:"y" ~decl_lo:0 ~decl_hi:4 2)
    ()

let build_lin_ne_factless dir =
  build_ne_case dir ~file:"lin_ne_factless"
    ~decls:[ ("a", 0, 4); ("b", 0, 4); ("c", 0, 4) ]
    ~terms:[ (2, 0); (3, 1); (-1, 2) ]
    ~rhs:5
    ~pre:[ (0, 2); (1, 1) ]
    ~target:2
    ~sat:[ ("a", 2); ("b", 1); ("c", 3) ]
    ~expect_lines:[ "rup +1 ~c_ge_2 +1 c_ge_3 >= 1 ;" ]
    ~corrupt:(fun _ -> Encoding.ne_clause_lits ~name:"c" ~decl_lo:0 ~decl_hi:4 2)
    ()

(* ---------------------------------------------- the selector Boolean, both ways

   [conclusion SAT] hands veripb the model variables' literals only; the disequality's
   own auxiliary Boolean is left for the checker's unit propagation to fill in from
   whichever of the two rows is tight. That is the one part of this encoding that is
   not obviously local, so it is tested on *both* sides of c and with *two*
   disequalities live at once -- a run that only ever landed below c would leave row
   A's half of the mechanism unexercised, which is precisely the shape of the five
   findings this file's other headers keep citing.

   The rejected case is the point of the exercise: it shows the .opb really does
   forbid x = y, i.e. that the pair of rows is the disequality and not merely
   satisfiable alongside it. *)

let build_selector dir ~file ~sat =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:4;
  Encoding.declare_int e "y" ~lo:0 ~hi:4;
  ignore (Encoding.add_int_lin_ne e [ (1, "x"); (-1, "y") ] 0);
  ignore (Encoding.add_int_lin_ne e [ (1, "x"); (1, "y") ] 4);
  let opb = Filename.concat dir (file ^ ".opb") in
  let pbp = Filename.concat dir (file ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ file ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~audit:true oc in
  Encoding.start_proof e w;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e sat));
  close_out oc;
  (opb, pbp)

let test_ne_selector () =
  run_veripb ~name:"int_ne rows: a solution above c (row A forces the selector)"
    ~build:(fun dir -> build_selector dir ~file:"sel_hi" ~sat:[ ("x", 3); ("y", 0) ]);
  run_veripb ~name:"int_ne rows: a solution below c (row B forces the selector)"
    ~build:(fun dir -> build_selector dir ~file:"sel_lo" ~sat:[ ("x", 0); ("y", 3) ]);
  run_veripb_rejects ~name:"int_ne rows: x = y is not a solution of the .opb"
    ~build:(fun dir -> build_selector dir ~file:"sel_eq" ~sat:[ ("x", 2); ("y", 2) ]);
  run_veripb_rejects ~name:"int_ne rows: x + y = 4 is not a solution of the .opb"
    ~build:(fun dir -> build_selector dir ~file:"sel_sum" ~sat:[ ("x", 1); ("y", 3) ])

(* ============================================================================
   test/models/ne_sat.fzn, end to end.

   The FlatZinc front end still *rejects* int_ne (lib/flatzinc/compile.ml's
   [reject_ne], called at the [Model.Int_ne] arm of [compile]), so the CLI cannot yet
   run this model and test/models/PENDING still lists it. Both of those files belong
   to another session this round. What can be checked from here is everything below
   that line: that the model's own store, encoding, propagators, search, proof and
   veripb all agree once the two constraints are posted the way [Compile] posts them.

   ne_sat.fzn is:

       var 1..2: x;  var 1..2: y;
       constraint int_ne(x, y);
       constraint int_lt(x, y);
       solve satisfy;

   which is worth noting is *not* by itself a test of int_ne: int_lt alone fixes
   x = 1, y = 2, so the disequality never prunes anything. That is exactly the shape
   of instance D-0009/D-0010/D-0017 were invisible on, so the same wiring is run a
   second time below over a model where int_ne is the only thing that can make
   progress. Both are checked by veripb. *)

let pack_ne ~id (p : Ne.t) =
  Propagator.pack ~id (module Ne.Int_ne : Propagator.S with type t = Ne.t) p

let pack_linear ~id (p : Linear.t) =
  Propagator.pack ~id (module Linear : Propagator.S with type t = Linear.t) p

(* [decls] and the two constraints, wired exactly as lib/flatzinc/compile.ml would:
   every variable declared into store and encoding in the same order, each row posted
   to the .opb before any propagator runs, each Linear instance given its own row id
   (D-0011). [check] is the independent re-verification I-S1 demands -- a hand-written
   one, as Search.solve's own header says a caller without a Model.t must supply. *)
let build_search_case dir ~file ~decls ~ne_terms ~ne_rhs ~lt_terms ~lt_rhs ~check_sol =
  let e = Encoding.create () in
  List.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) decls;
  let name_of i =
    let n, _, _ = List.nth decls i in
    n
  in
  ignore
    (Encoding.add_int_lin_ne e (List.map (fun (a, i) -> (a, name_of i)) ne_terms) ne_rhs);
  let lt_row =
    Encoding.add_int_lin_le e (List.map (fun (a, i) -> (a, name_of i)) lt_terms) lt_rhs
  in
  let opb = Filename.concat dir (file ^ ".opb") in
  let pbp = Filename.concat dir (file ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ file ] e oc;
  close_out oc;
  let store = mk_store decls in
  let ne = Ne.make store (List.map (fun (a, i) -> (a, var i)) ne_terms) ne_rhs in
  let lt =
    Linear.make ~row_id:lt_row store (List.map (fun (a, i) -> (a, var i)) lt_terms) lt_rhs
  in
  let engine = Engine.create [ pack_ne ~id:0 ne; pack_linear ~id:1 lt ] in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let outcome = Search.solve ~engine ~store ~ctx ~check:check_sol () in
  close_out oc;
  (outcome, store, opb, pbp)

let sat_values store (asn : Search.assignment) =
  List.map (fun (v, value) -> (Store.name store v, value)) asn

let build_ne_sat dir =
  let decls = [ ("x", 1, 2); ("y", 1, 2) ] in
  let check_sol asn =
    let get i = List.assoc (var i) asn in
    get 0 <> get 1 && get 0 < get 1
  in
  let outcome, store, opb, pbp =
    build_search_case dir ~file:"ne_sat" ~decls
      ~ne_terms:[ (1, 0); (-1, 1) ]
      ~ne_rhs:0
      ~lt_terms:[ (1, 0); (-1, 1) ]
      ~lt_rhs:(-1) ~check_sol
  in
  (match outcome with
  | Search.Sat asn ->
      check "ne_sat: the solver finds x = 1, y = 2"
        (sat_values store asn = [ ("x", 1); ("y", 2) ])
  | Search.Unsat -> check "ne_sat: the solver finds a solution" false);
  (opb, pbp)

(* The same wiring over a model int_lt cannot finish on its own: x, y in [0, 4] with
   x <> y and x < y + 0 ... would still be int_lt's job, so instead the linear row is
   x + y <= 5 and the disequality is 2x - y <> 0. Nothing here is fixed by bounds
   reasoning alone; the search must branch, int_ne must prune inside a branch, and the
   proof must survive it. This is the "one step past" instance: ne_sat above would
   have verified even if int_ne did nothing at all. *)
let build_ne_search dir =
  let decls = [ ("x", 0, 4); ("y", 0, 4) ] in
  let check_sol asn =
    let get i = List.assoc (var i) asn in
    (2 * get 0) - get 1 <> 0 && get 0 + get 1 <= 5
  in
  let outcome, store, opb, pbp =
    build_search_case dir ~file:"ne_search" ~decls
      ~ne_terms:[ (2, 0); (-1, 1) ]
      ~ne_rhs:0
      ~lt_terms:[ (1, 0); (1, 1) ]
      ~lt_rhs:5 ~check_sol
  in
  (match outcome with
  | Search.Sat asn ->
      let values = sat_values store asn in
      check
        (Printf.sprintf "ne_search: the solution %s satisfies both constraints"
           (String.concat " "
              (List.map (fun (n, v) -> Printf.sprintf "%s=%d" n v) values)))
        (check_sol asn)
  | Search.Unsat -> check "ne_search: the solver finds a solution" false);
  (* ... and int_ne is what made that true. Without it the same search takes the same
     first-fail, indomain_min path and lands on x = 0, y = 0, which the independent
     re-check (I-S1) rejects as [Unsound_solution]. Asserting this is the difference
     between "the run verified" and "the run verified *because* the disequality did
     something": every earlier finding in this project (D-0009, D-0010, D-0012,
     D-0017, D-0018) was invisible on an instance where the feature under test never
     had to act. *)
  let without_ne_is_wrong =
    let store = mk_store decls in
    let lt = Linear.make ~row_id:1 store [ (1, var 0); (1, var 1) ] 5 in
    let engine = Engine.create [ pack_linear ~id:0 lt ] in
    let scratch = Filename.concat dir "ne_search_without_ne.pbp" in
    let oc = open_out scratch in
    let w = Writer.create ~audit:false oc in
    let e2 = Encoding.create () in
    List.iter (fun (n, lo, hi) -> Encoding.declare_int e2 n ~lo ~hi) decls;
    ignore (Encoding.add_int_lin_le e2 [ (1, "x"); (1, "y") ] 5);
    Encoding.start_proof e2 w;
    let ctx = Justify.create ~writer:w ~encoding:e2 in
    let r =
      match Search.solve ~engine ~store ~ctx ~check:check_sol () with
      | _ -> false
      | exception Search.Unsound_solution _ -> true
    in
    close_out oc;
    (try Sys.remove scratch with _ -> ());
    r
  in
  check "ne_search: dropping int_ne makes the same search return a wrong answer"
    without_ne_is_wrong;
  (opb, pbp)

(* =============================================== M1-T23: overflow, and the cap

   Three things are checked here, and they are three different claims:

   1. [Checked] computes what the unchecked operators compute wherever the result
      fits, and raises wherever it does not. Without the first half the fix would be
      a behaviour change dressed as a soundness fix.

   2. The .opb row for an overflowing constraint is expanded from the SAME wrapped
      arithmetic the propagator's slack uses. This is the half of the gap that makes
      it a soundness bug rather than a rejected proof, and it is pinned as an
      assertion on the bytes lib/proof/encoding.ml emits -- which this task may not
      change, and did not need to. The pin stays true after the fix, because the fix
      is not in [Encoding]: it is that [Compile] never hands [Encoding] such a row.

   3. The propagators raise instead of wrapping, and [Compile] refuses the model
      before either can happen.

   The instance all three are built around is the one that demonstrated the gap:

       array [1..1] of int: c = [-2305843009213693952];    % -2^61
       var 3..4: x;
       constraint int_lin_le(c, [x], 0);
       constraint int_le(x, 3);

   x = 3 satisfies it (-2^61 * 3 = -6917529027641081856 <= 0), and before M1-T23
   baguette printed =====UNSATISFIABLE===== and emitted a proof veripb accepted.

   ---------------------------------------------------------------------------
   A ceiling on what any test here may DECLARE, and why
   ---------------------------------------------------------------------------

   **No test below declares a domain more than a few values wide.** Overflow is
   driven entirely through large COEFFICIENTS against modest domains, which is where
   the wrapped product actually comes from (`a_i * bound_i`), and through a bound
   fixed at min_int (a width of ZERO). That is a hard rule, not a stylistic one:
   docs/DECISIONS.md **D-0028** measures that a justification is Theta(declared
   width) per other term per pruning -- two variables declared 0..999999 and one row
   produce a 156 MB .opb and a single 29.8 MB `pol` line having pruned nothing -- and
   [Order_reason.weaken_declared] and [lower_bound_terms], which this file calls
   directly, are exactly the functions that build it. A test that declared a domain
   near max_int would not run slowly; it would try to allocate a literal per value
   and exhaust the machine. One such run did, mid-M1-T23, and took 14.9 GB before it
   was killed.

   The ONE place a wide bound appears below is [test_compile_cap]'s
   `var 0..4000000000000000000`, and it is safe for a specific, checked reason:
   lib/flatzinc/compile.ml runs the declared-bound check BEFORE [Store.create] and
   before [Encoding.declare_int], so the model is refused with a diagnostic and
   nothing ever enumerates it. That is the only shape a wide declared domain may have
   in this file -- a rejection, never a propagation. *)

let raises_overflow f =
  try
    ignore (f () : int);
    false
  with Checked.Overflow _ -> true

let raises_overflow_unit f =
  try
    ignore (f ());
    false
  with Checked.Overflow _ -> true

let test_checked_ops () =
  (* Agreement, over a grid where nothing can overflow: a checked operator that
     quietly rounded or mis-signed would be a worse bug than the one being fixed. *)
  let agree_add = ref true and agree_sub = ref true and agree_mul = ref true in
  for a = -40 to 40 do
    for b = -40 to 40 do
      if Checked.add a b <> a + b then agree_add := false;
      if Checked.sub a b <> a - b then agree_sub := false;
      if Checked.mul a b <> a * b then agree_mul := false
    done
  done;
  check "checked: add agrees with (+) wherever the result fits" !agree_add;
  check "checked: sub agrees with (-) wherever the result fits" !agree_sub;
  check "checked: mul agrees with ( * ) wherever the result fits" !agree_mul;
  (* The rounding, against the mathematical definition rather than against the
     implementation it replaced -- floats are exact at this size. This is the trap
     lib/core/prop/linear.ml's old header warns about: [Stdlib.(/)] truncates toward
     zero, which is neither floor nor ceil once a sign is negative. *)
  let agree_floor = ref true and agree_ceil = ref true in
  for a = -40 to 40 do
    for b = -12 to 12 do
      if b <> 0 then (
        let q = float_of_int a /. float_of_int b in
        if Checked.floordiv a b <> int_of_float (Float.floor q) then agree_floor := false;
        if Checked.ceildiv a b <> int_of_float (Float.ceil q) then agree_ceil := false)
    done
  done;
  check "checked: floordiv is the floor of the exact quotient, at every sign" !agree_floor;
  check "checked: ceildiv is the ceiling of the exact quotient, at every sign" !agree_ceil;
  (* ceildiv no longer routes through -(floordiv (-a) b): that negation has no answer
     for a = min_int, which is a second wrap on the path the fix is about. *)
  check "checked: ceildiv min_int 1 is min_int, where -(floordiv (-a) b) would wrap"
    (Checked.ceildiv min_int 1 = min_int);
  (* The boundary. Each of these is a place lib/ used to wrap silently. *)
  check "checked: max_int + 1 raises" (raises_overflow (fun () -> Checked.add max_int 1));
  check "checked: min_int - 1 raises" (raises_overflow (fun () -> Checked.sub min_int 1));
  check "checked: max_int + min_int does NOT raise (it fits, at -1)"
    (Checked.add max_int min_int = -1);
  check "checked: max_int * 2 raises" (raises_overflow (fun () -> Checked.mul max_int 2));
  check "checked: min_int * -1 raises"
    (raises_overflow (fun () -> Checked.mul min_int (-1)));
  check "checked: 2^61 * 4 raises (the demonstrating product)"
    (raises_overflow (fun () -> Checked.mul (-2305843009213693952) 4));
  check "checked: 2^30 * 2^30 does not raise (the fast path's own boundary)"
    (Checked.mul 0x3FFFFFFF 0x3FFFFFFF = 0x3FFFFFFF * 0x3FFFFFFF);
  check "checked: neg min_int raises" (raises_overflow (fun () -> Checked.neg min_int));
  check "checked: abs min_int raises" (raises_overflow (fun () -> Checked.abs min_int));
  check "checked: floordiv min_int (-1) raises"
    (raises_overflow (fun () -> Checked.floordiv min_int (-1)));
  check "checked: rem min_int (-1) answers 0 rather than trusting Stdlib.mod"
    (Checked.rem min_int (-1) = 0);
  check "checked: sum raises on a partial sum that leaves the range"
    (raises_overflow (fun () -> Checked.sum [ max_int; 1; -1 ]));
  (* The cap's own arithmetic, asserted rather than trusted: lib/core/checked.ml's
     header claims everything derived from a row of magnitude M is bounded by 9M + 6,
     so a limit of max_int / 16 has to leave that inside the range. If someone raises
     [limit], this is the check that goes red. *)
  check "checked: 16 * limit fits, so the stated envelope is inside the range"
    (Checked.limit > 0 && Checked.limit <= max_int / 16);
  check "checked: 9 * limit + 6 fits, which is the envelope the header derives"
    (raises_overflow (fun () -> Checked.add (Checked.mul 9 Checked.limit) 6) = false);
  check "checked: row_magnitude is |rhs| + sum |a| * max(|lo|,|hi|)"
    (Checked.row_magnitude [ (3, -5, 2); (-2, 0, 7) ] (-4) = Some (4 + (3 * 5) + (2 * 7)));
  check "checked: row_magnitude reports None rather than a wrapped number"
    (Checked.row_magnitude [ (max_int, 0, 2) ] 0 = None);
  check "checked: row_fits refuses a row it cannot even measure"
    (not (Checked.row_fits [ (max_int, 0, 2) ] 0));
  check "checked: bound_fits refuses min_int, which has no absolute value"
    (not (Checked.bound_fits min_int))

(* The .opb half of the gap. [Encoding] is read-only for this task and is unchanged:
   what is asserted is that it still folds sum_i a_i * lo_i with native arithmetic, so
   a row that reached it with an overflowing constant would come out stating a
   different constraint from the one in the model -- and the propagator, wrapping the
   identical product, would agree with it. That agreement is why veripb could not see
   the bug, and it is why the fix has to be a cap in lib/flatzinc/compile.ml rather
   than a check inside a propagator. *)
let test_opb_row_wraps_identically () =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:3 ~hi:4;
  let row = Encoding.For_tests.expand_int_lin_le e [ (-2305843009213693952, "x") ] 0 in
  let text = Opb.constr_to_string row in
  (* The true row is vacuous: -2^61 * x <= 0 holds for every x >= 0, so with x in 3..4
     every assignment satisfies it. What comes out instead FORCES x_ge_4, because the
     folded constant -2^61 * 3 wrapped to +2^61. *)
  check "opb: the row for an overflowing constraint is itself wrapped"
    (text = "+2305843009213693952 x_ge_4 >= 2305843009213693952 ;");
  check "opb: and the propagator wraps the same product the same way"
    (-2305843009213693952 * 3 = 2305843009213693952)

(* The propagators refuse to wrap. Both are built directly, which is the one caller
   the compile-time cap does not cover -- and is exactly why the runtime policy is to
   raise rather than to decline quietly. *)
let test_propagators_raise_on_overflow () =
  let store = mk_store [ ("x", 3, 4) ] in
  let lin = Linear.make ~row_id:1 store [ (-2305843009213693952, var 0) ] 0 in
  check "linear: a term whose product overflows raises instead of conflicting"
    (raises_overflow_unit (fun () -> Linear.propagate lin store));
  (* Products that each fit, and a sum that does not: the second way a row's slack can
     be wrong, and the one a per-product check alone would miss. *)
  let big = (max_int / 2) + 1 in
  let store2 = mk_store [ ("a", big, big); ("b", big, big); ("c", 0, 1) ] in
  let lin2 = Linear.make ~row_id:1 store2 [ (1, var 0); (1, var 1); (1, var 2) ] 0 in
  check "linear: products that fit but a sum that does not also raises"
    (raises_overflow_unit (fun () -> Linear.propagate lin2 store2));
  (* int_ne's coefficients are 1 and -1, so its only overflowing product is -1 * y
     with y at min_int -- which is also the only input Stdlib.mod is not guaranteed to
     survive further down. *)
  let store3 = mk_store [ ("x", 0, 2); ("y", min_int, min_int) ] in
  let ne = Ne.Int_ne.make store3 (var 0) (var 1) in
  check "int_ne: negating a fixed value at min_int raises instead of wrapping"
    (raises_overflow_unit (fun () -> Ne.propagate ne store3));
  (* int_lin_ne, sum side: every product fits, the running total does not. *)
  let store4 = mk_store [ ("p", big, big); ("q", big, big); ("r", 0, 3) ] in
  let lne = Ne.make store4 [ (1, var 0); (1, var 1); (1, var 2) ] 0 in
  check "int_lin_ne: a fixed-term sum that leaves the range raises"
    (raises_overflow_unit (fun () -> Ne.propagate lne store4))

(* ------------------------------------------------- the cap, at the model's edge *)

let compile_src src = Compile.compile (Flatzinc.Builder.of_string ~file:"test" src)

(* A proof STARTED into /dev/null, as the CLI always starts one. M6-T8 (D-0091): the
   alldiff and element derivations name ids [Encoding.start_proof] mints, and under
   BAGUETTE_DEBUG the D-0026 agreement check FORCES every justification at push time, so a
   propagate-only scene without a proof died on "Alldiff: d_fwd has no constraint id" --
   a harness the debug gate could not run, not a propagator defect (the [need] raising is
   the guard it is meant to be). One channel for the whole binary, never read. *)
let devnull = lazy (open_out "/dev/null")
let sink_proof e = Encoding.start_proof e (Writer.create (Lazy.force devnull))

let with_proof_sink t f =
  sink_proof t.Compile.encoding;
  f t

let contains_sub ~needle haystack =
  let n = String.length needle and h = String.length haystack in
  n = 0
  ||
  let found = ref false in
  for i = 0 to h - n do
    if (not !found) && String.equal (String.sub haystack i n) needle then found := true
  done;
  !found

let expect_capped name ~needles src =
  match compile_src src with
  | exception Flatzinc.Error.Error e ->
      let msg = Flatzinc.Error.to_string e in
      let missing = List.filter (fun n -> not (contains_sub ~needle:n msg)) needles in
      if missing = [] then check name true
      else (
        check name false;
        Printf.printf "       message does not mention %s\n       message: %s\n"
          (String.concat ", " missing) msg)
  | exception exn ->
      check name false;
      Printf.printf "       raised the wrong exception: %s\n" (Printexc.to_string exn)
  | _ ->
      check name false;
      Printf.printf "       compiled successfully -- the model was accepted\n"

let expect_compiles name src =
  match compile_src src with
  | exception exn ->
      check name false;
      Printf.printf "       rejected: %s\n" (Printexc.to_string exn)
  | _ -> check name true

let test_compile_cap () =
  (* The demonstration, as a model. Before M1-T23 this printed
     =====UNSATISFIABLE===== with a proof veripb accepted; x = 3 satisfies it. *)
  expect_capped
    "cap: the model that shipped a wrong answer with a verified proof is refused"
    ~needles:[ "arithmetic limit"; "288230376151711743"; "wraps silently" ]
    "array [1..1] of int: c = [-2305843009213693952];\n\
     var 3..4: x;\n\
     constraint int_lin_le(c, [x], 0);\n\
     constraint int_le(x, 3);\n\
     solve satisfy;\n";
  (* The declaration half of the cap. The row here is small; what is too large is the
     domain itself, and the diagnostic has to name the variable. *)
  expect_capped "cap: a declared bound past the limit is refused at its declaration"
    ~needles:[ "`huge`"; "arithmetic limit"; "288230376151711743" ]
    "var 0..4000000000000000000: huge;\nconstraint int_le(huge, 3);\nsolve satisfy;\n";
  (* A disequality is capped on the same magnitude, even though its .opb rows are the
     pair with the big-M constant -- which is what the factor of 16 is sized for. *)
  expect_capped "cap: a disequality past the limit is refused too"
    ~needles:[ "disequality"; "arithmetic limit" ]
    "array [1..2] of int: c = [2305843009213693952, 1];\n\
     var 0..3: x;\n\
     var 0..3: y;\n\
     constraint int_lin_ne(c, [x, y], 1);\n\
     solve satisfy;\n";
  (* Coefficients so large that the magnitude cannot itself be computed still produce
     a diagnostic rather than an escaping Checked.Overflow. *)
  expect_capped "cap: a magnitude that does not itself fit still produces a diagnostic"
    ~needles:[ "arithmetic limit" ]
    (Printf.sprintf
       "array [1..2] of int: c = [%d, %d];\n\
        var 0..3: x;\n\
        var 0..3: y;\n\
        constraint int_lin_le(c, [x, y], 0);\n\
        solve satisfy;\n"
       max_int max_int);
  (* And the other direction, which is the half that stops the cap from being a way to
     reject anything awkward: a row whose magnitude sits just under the limit compiles,
     and its arithmetic is exact. 4 * 57646075230342348 + 4 = 230584300921369396, which
     is 79.9% of the limit. *)
  expect_compiles "cap: a row just under the limit still compiles"
    "array [1..4] of int: c = [57646075230342348, 57646075230342348, 57646075230342348, \
     57646075230342348];\n\
     var 0..1: a;\n\
     var 0..1: b;\n\
     var 0..1: d;\n\
     var 0..1: e;\n\
     constraint int_lin_le(c, [a, b, d, e], 4);\n\
     solve satisfy;\n"

(* ======================================================== M2-T1 / M2-T2: the Booleans

   The six Boolean builtins arrived on a branch that built, passed 1051 checks and 20
   models, and ran NONE of them: every bool-mentioning check in the suite predated the
   work, and there was no bool_clause / array_bool_or / array_bool_and / bool2int /
   bool_not test or model anywhere in the tree. The suite was green because the new code
   never executed. D-0030 names the rule that violates -- a test is not evidence until
   something has been seen to break it -- so every check below was watched going red
   against a deliberately broken propagator before it was committed.

   The sections mirror the integer ones above:

     1. the propagator's own behaviour: I-P1 by brute force, I-P3 checking, I-P2/I-P3
        idempotence -- and, for bool_clause, the *stronger* claim its header makes.
        [Propagator.Domain] is not a free upgrade over [Bounds]: SPEC 3.2 makes the
        declared level the bound on what an explanation may claim, so a propagator that
        declares DOMAIN and is only checked for "no supported value removed" has its
        declaration tested by nothing at all. [check_clause_consistency] therefore
        checks both directions -- no supported value removed AND no unsupported value
        left behind -- and the second half is what catches a clause that quietly stops
        unit-propagating.

     2. the emitted text: the .opb rows compile.ml posts for each decomposition, and the
        reasons the propagators build, both verbatim.

     3. veripb (I-X1), including negative controls it must REJECT. [rup] is the one rule
        that searches for its own justification, so a test that only ever feeds it true
        clauses cannot tell a correct explanation from a lucky one.

     4. D-0030's own check, on the two UNSAT models: that no single .opb row refutes
        them. That is the defect which made `root_unsat` unable to test the thing it was
        chosen to test, and it is checked here mechanically rather than by reading --
        with a control, because a check for a defect is itself only evidence once it has
        been seen to fire. *)

(* ------------------------------------------------------- bool_clause: brute force *)

(* A clause as (variable index, polarity) pairs, evaluated against an assignment --
   written from the definition of a disjunction and not by calling anything in
   lib/core/prop/, so that it is a second reading rather than the same one twice. *)
let clause_holds lits assignment =
  List.exists
    (fun (i, positive) ->
      let v = List.nth assignment i in
      if positive then v = 1 else v = 0)
    lits

let mk_bool_clause lits store =
  Bool_clause.make store (List.map (fun (i, p) -> (var i, p)) lits)

(* Both halves of DOMAIN consistency (SPEC 3.2), which is what bool_clause declares.
   One [propagate] call reaches this constraint's fixpoint: the only inference a clause
   has is forcing its last open literal, and doing that satisfies the clause, so there
   is never a second round. Asserted rather than assumed -- [test_bool_clause_
   idempotence] re-runs and requires nothing to move. *)
let check_clause_consistency name lits n =
  let ranges = List.init n (fun _ -> (0, 1)) in
  let bounds = List.mapi (fun i (lo, hi) -> (Printf.sprintf "b%d" i, lo, hi)) ranges in
  let assignments = cartesian ranges in
  let solutions = List.filter (clause_holds lits) assignments in
  let has_support i v = List.exists (fun sol -> List.nth sol i = v) solutions in
  let store = mk_store bounds in
  let prop = mk_bool_clause lits store in
  match Bool_clause.propagate prop store with
  | Propagator.Conflict _ ->
      check
        (Printf.sprintf "bool_clause %s: conflict only when truly unsat" name)
        (solutions = [])
  | Propagator.Fixpoint ->
      let sound = ref true and complete = ref true in
      List.iteri
        (fun i _ ->
          let d = Store.get store (var i) in
          for v = 0 to 1 do
            if has_support i v && not (Domain.mem d v) then sound := false;
            (* The DOMAIN half. A value with no support anywhere in the clause's
               solution set must be gone; for a clause that is precisely "the last open
               literal has been forced". *)
            if (not (has_support i v)) && Domain.mem d v then complete := false
          done)
        bounds;
      check (Printf.sprintf "bool_clause %s: I-P1 no supported value removed" name) !sound;
      check
        (Printf.sprintf "bool_clause %s: DOMAIN, no unsupported value left behind" name)
        !complete

let test_bool_clause_consistency () =
  (* Shapes, not repetitions: all-positive, all-negative, mixed, a unit of each
     polarity, a clause with a variable it does not mention (so the harness sees an
     untouched column), the tautology, the duplicate, and the empty clause. *)
  check_clause_consistency "(b0 \\/ b1 \\/ b2)" [ (0, true); (1, true); (2, true) ] 3;
  check_clause_consistency "(~b0 \\/ ~b1 \\/ ~b2)"
    [ (0, false); (1, false); (2, false) ]
    3;
  check_clause_consistency "(b0 \\/ ~b1 \\/ b2)" [ (0, true); (1, false); (2, true) ] 3;
  check_clause_consistency "(~b0 \\/ b1)" [ (0, false); (1, true) ] 2;
  check_clause_consistency "unit (b0)" [ (0, true) ] 1;
  check_clause_consistency "unit (~b0)" [ (0, false) ] 1;
  check_clause_consistency "(b0 \\/ b1) with an unmentioned b2" [ (0, true); (1, true) ] 3;
  (* A variable at both polarities: the clause is a tautology, the propagator must never
     fire, and [Bool_clause.make]'s header says that is achieved by the ordinary path
     rather than by a special case. *)
  check_clause_consistency "tautology (b0 \\/ ~b0)" [ (0, true); (0, false) ] 1;
  (* The same literal twice is merged by [make], so this clause is a unit and forces its
     variable. Without the merge it would read as two open literals and infer nothing --
     sound, but strictly weaker, which is what the DOMAIN half above catches. *)
  check_clause_consistency "duplicate (b0 \\/ b0)" [ (0, true); (0, true) ] 1;
  (* The empty clause is false and is a legal value here: compile.ml reaches it from
     `bool_clause([], [])`. *)
  check_clause_consistency "the empty clause" [] 1

(* ------------------------------------------------------------ bool_clause: I-P3 *)

let test_bool_clause_checking () =
  (* Every variable fixed: Conflict iff the assignment violates the clause, and nothing
     else, there being nothing left to prune. [make] runs before the fixing so the
     propagator's frozen declared bounds are the wide ones (D-0010). *)
  let run name lits n values expect_conflict =
    let bounds = List.init n (fun i -> (Printf.sprintf "b%d" i, 0, 1)) in
    let store = mk_store bounds in
    let prop = mk_bool_clause lits store in
    List.iteri
      (fun i v ->
        match Store.fix store (var i) v placeholder_pruning with
        | Store.Conflict _ -> failwith "test_bool_clause_checking: setup conflicted"
        | _ -> ())
      values;
    let got =
      match Bool_clause.propagate prop store with
      | Propagator.Conflict _ -> true
      | Propagator.Fixpoint -> false
    in
    check (Printf.sprintf "bool_clause I-P3 checking: %s" name) (got = expect_conflict)
  in
  let c3 = [ (0, true); (1, false); (2, true) ] in
  (* (b0 \/ ~b1 \/ b2) is violated by exactly one of the eight assignments. *)
  run "(b0 \\/ ~b1 \\/ b2) at 0,1,0 -- the only violating point" c3 3 [ 0; 1; 0 ] true;
  run "(b0 \\/ ~b1 \\/ b2) at 0,1,1" c3 3 [ 0; 1; 1 ] false;
  run "(b0 \\/ ~b1 \\/ b2) at 1,1,0" c3 3 [ 1; 1; 0 ] false;
  run "(b0 \\/ ~b1 \\/ b2) at 0,0,0" c3 3 [ 0; 0; 0 ] false;
  run "(b0 \\/ ~b1 \\/ b2) at 1,1,1" c3 3 [ 1; 1; 1 ] false;
  run "the empty clause is violated at b0 = 0" [] 1 [ 0 ] true;
  run "the empty clause is violated at b0 = 1" [] 1 [ 1 ] true

(* ------------------------------------------------------ bool_clause: I-P2 / I-P3 *)

let test_bool_clause_idempotence () =
  let run name lits n pre =
    let bounds = List.init n (fun i -> (Printf.sprintf "b%d" i, 0, 1)) in
    let store = mk_store bounds in
    let prop = mk_bool_clause lits store in
    List.iter
      (fun (i, v) ->
        match Store.fix store (var i) v placeholder_pruning with
        | Store.Conflict _ -> failwith "test_bool_clause_idempotence: setup conflicted"
        | _ -> ())
      pre;
    match Bool_clause.propagate prop store with
    | Propagator.Conflict _ ->
        check (Printf.sprintf "bool_clause idempotence: %s (conflict)" name) true
    | Propagator.Fixpoint -> (
        let snap = Store.For_tests.snapshot store in
        match Bool_clause.propagate prop store with
        | Propagator.Conflict _ ->
            check
              (Printf.sprintf
                 "bool_clause idempotence: %s -- the second run conflicted where the \
                  first did not"
                 name)
              false
        | Propagator.Fixpoint ->
            check
              (Printf.sprintf "bool_clause I-P2/I-P3: %s, second run moves nothing" name)
              (Store.For_tests.same_domains store snap))
  in
  let c3 = [ (0, true); (1, false); (2, true) ] in
  run "nothing fixed (two open, no inference)" c3 3 [];
  run "one literal false (still two open)" c3 3 [ (0, 0) ];
  run "two literals false (the unit case)" c3 3 [ (0, 0); (1, 1) ];
  run "already satisfied" c3 3 [ (0, 1) ];
  run "duplicate literal, unit on the first run" [ (0, true); (0, true) ] 1 []

(* ---------------------------------------- bool_clause: the unit push and its reason *)

let expl_lits e =
  match Explanation.force e with
  | Explanation.Clause { lits = ls; _ } ->
      Some (String.concat " " (List.map Lit.to_string ls))
  | _ -> None

let test_bool_clause_unit_push () =
  (* (a \/ ~b \/ c) with a false and b true forces c true, and the reason is the whole
     clause -- which for a clause is both the nogood and the implication, because the
     assignment that falsifies the forced literal is the assignment that conflicts.
     lib/core/prop/bool_clause.ml's header states that identity; this is the check. *)
  let store = mk_store [ ("a", 0, 1); ("b", 0, 1); ("c", 0, 1) ] in
  let prop = mk_bool_clause [ (0, true); (1, false); (2, true) ] store in
  ignore (Store.set_hi store (var 0) 0 placeholder_pruning);
  ignore (Store.set_lo store (var 1) 1 placeholder_pruning);
  let before = Store.trail_length store in
  (match Bool_clause.propagate prop store with
  | Propagator.Conflict _ -> check "bool_clause: the unit push happened" false
  | Propagator.Fixpoint ->
      check "bool_clause: the unit push forced c true"
        (Domain.lo (Store.get store (var 2)) = 1));
  check "bool_clause: the unit push wrote exactly one trail entry"
    (Store.trail_length store - before = 1);
  let entry = List.hd (Store.For_tests.trail_entries store) in
  let expl = Store.explanation store entry in
  check "bool_clause: the reason is the clause itself, in declaration order"
    (expl_lits expl = Some "a_ge_1 ~b_ge_1 c_ge_1");
  check "bool_clause: literals are the order-encoding spelling of D-0007"
    (String.concat " " (List.map Lit.to_string (Bool_clause.literals prop))
    = "a_ge_1 ~b_ge_1 c_ge_1")

let test_bool_clause_conflict_reason () =
  (* Every literal false: the clause is violated and the conflict's reason is the same
     clause. Sharing one [Explanation.t] between prunings and conflicts is deliberate
     (the header says why), so this checks the conflict path reports it too. *)
  let store = mk_store [ ("a", 0, 1); ("b", 0, 1); ("c", 0, 1) ] in
  let prop = mk_bool_clause [ (0, true); (1, false); (2, true) ] store in
  ignore (Store.set_hi store (var 0) 0 placeholder_pruning);
  ignore (Store.set_lo store (var 1) 1 placeholder_pruning);
  ignore (Store.set_hi store (var 2) 0 placeholder_pruning);
  match Bool_clause.propagate prop store with
  | Propagator.Fixpoint -> check "bool_clause: an all-false clause conflicts" false
  | Propagator.Conflict c ->
      let e = c.Store.c_why in
      check "bool_clause: an all-false clause conflicts" true;
      check "bool_clause: the conflict's reason is the clause"
        (expl_lits e = Some "a_ge_1 ~b_ge_1 c_ge_1")

let test_bool_clause_empty_conflict () =
  let store = mk_store [ ("a", 0, 1) ] in
  let prop = mk_bool_clause [] store in
  match Bool_clause.propagate prop store with
  | Propagator.Fixpoint -> check "bool_clause: the empty clause conflicts at once" false
  | Propagator.Conflict c ->
      let e = c.Store.c_why in
      check "bool_clause: the empty clause conflicts at once" true;
      (* [Explanation.clause []] renders as `rup >= 1 ;`, closed the D-0022/I-X7 way. *)
      check "bool_clause: the empty clause's reason is the empty clause"
        (expl_lits e = Some "")

let test_bool_clause_rejects_non_bool () =
  (* The backstop [make] keeps for callers built by hand -- which every unit test is.
     compile.ml rejects a non-Boolean argument with a position long before this. *)
  let store = mk_store [ ("a", 0, 1); ("n", 0, 5) ] in
  raises "bool_clause: make refuses a literal that is not a var bool" (fun () ->
      ignore (mk_bool_clause [ (0, true); (1, true) ] store));
  (* [make] reads the store, so it must be called before anything narrows: a bool that
     has already been fixed no longer looks like [0, 1]. That is the D-0010 requirement
     as a test rather than only as a comment in the header. *)
  let store2 = mk_store [ ("a", 0, 1) ] in
  ignore (Store.set_hi store2 (var 0) 0 placeholder_pruning);
  raises "bool_clause: make refuses a bool that has already been narrowed" (fun () ->
      ignore (mk_bool_clause [ (0, true) ] store2))

(* --------------------------------------------------------------- bool2int: pushes *)

(* The four pushes of lib/core/prop/bool2int.ml, one named check each. This is the
   deliverable of this section: a channelling constraint that prunes one way and not the
   other is the classic silent weakness, and it is silent precisely because a MODEL
   cannot see it -- the search recovers the same answer by branching, so the printed
   output is identical. Only a direct assertion on the push can tell the difference. *)

let bool2int_case ~b_range ~x_range ~pre =
  let blo, bhi = b_range and xlo, xhi = x_range in
  let store = mk_store [ ("b", blo, bhi); ("x", xlo, xhi) ] in
  let prop = Bool2int.make store ~b:(var 0) ~x:(var 1) in
  List.iter
    (fun f ->
      match f store with
      | Store.Conflict _ -> failwith "bool2int_case: setup conflicted"
      | _ -> ())
    pre;
  (Bool2int.propagate prop store, store)

let dom_pair store =
  let d v = Store.get store (var v) in
  ((Domain.lo (d 0), Domain.hi (d 0)), (Domain.lo (d 1), Domain.hi (d 1)))

let test_bool2int_directions () =
  (* b -> x, lower bound. b is true; x, declared wide, must lose everything below 1. *)
  let _, s =
    bool2int_case ~b_range:(0, 1) ~x_range:(0, 5)
      ~pre:[ (fun st -> Store.set_lo st (var 0) 1 placeholder_pruning) ]
  in
  check "bool2int: b -> x raises lo(x) when b is true" (snd (dom_pair s) = (1, 1));
  (* b -> x, upper bound. b is false; x must lose everything above 0. *)
  let _, s =
    bool2int_case ~b_range:(0, 1) ~x_range:(0, 5)
      ~pre:[ (fun st -> Store.set_hi st (var 0) 0 placeholder_pruning) ]
  in
  check "bool2int: b -> x lowers hi(x) when b is false" (snd (dom_pair s) = (0, 0));
  (* b -> x with b untouched: b's DECLARED [0, 1] alone confines a wide x. This is the
     push test/models/bool_channel_sat.fzn depends on -- without it the linear row in
     that model has nothing to bite on and the answer changes. *)
  let _, s = bool2int_case ~b_range:(0, 1) ~x_range:(0, 5) ~pre:[] in
  check "bool2int: b's declared [0,1] alone confines a wide x to [0,1]"
    (snd (dom_pair s) = (0, 1));
  (* x -> b, lower bound. x's lo has been raised by something else (a linear row, in a
     real model) and b must follow. Dropping this direction is unsound in nothing and
     weaker in everything, which is exactly why a model cannot see it. *)
  let _, s =
    bool2int_case ~b_range:(0, 1) ~x_range:(0, 5)
      ~pre:[ (fun st -> Store.set_lo st (var 1) 1 placeholder_pruning) ]
  in
  check "bool2int: x -> b raises lo(b) when x >= 1" (fst (dom_pair s) = (1, 1));
  (* x -> b, upper bound. *)
  let _, s =
    bool2int_case ~b_range:(0, 1) ~x_range:(0, 5)
      ~pre:[ (fun st -> Store.set_hi st (var 1) 0 placeholder_pruning) ]
  in
  check "bool2int: x -> b lowers hi(b) when x <= 0" (fst (dom_pair s) = (0, 0));
  (* One pass reaches the fixpoint, which is the ordering argument in the header: x is
     narrowed to b's bounds first, then b to x's NEW bounds. Here x's lo is above b's,
     so the second step has real work and must still happen in the same call. *)
  let _, s =
    bool2int_case ~b_range:(0, 1) ~x_range:(0, 5)
      ~pre:[ (fun st -> Store.set_lo st (var 1) 1 placeholder_pruning) ]
  in
  check "bool2int: one pass does both directions, not just the first"
    (dom_pair s = ((1, 1), (1, 1)))

let test_bool2int_hole () =
  (* The header's claim about a hole: x = {0, 2} meets hi(x) := 1 and [Domain.set_hi]
     tightens past the hole (I-D2), leaving {0}. Declared consistency is BOUNDS, but the
     hole must not survive as a wrong upper bound of 2. *)
  let store =
    Store.create ~names:[| "b"; "x" |]
      ~domains:[| Domain.make 0 1; Domain_helper.of_list [ 0; 2 ] |]
  in
  let prop = Bool2int.make store ~b:(var 0) ~x:(var 1) in
  match Bool2int.propagate prop store with
  | Propagator.Conflict _ ->
      check "bool2int: a hole in x is tightened past, not into" false
  | Propagator.Fixpoint ->
      let d = Store.get store (var 1) in
      check "bool2int: a hole in x is tightened past, not into"
        (Domain.lo d = 0 && Domain.hi d = 0)

let test_bool2int_soundness () =
  let case name x_range =
    check_generic_soundness name
      ~make:(fun store -> Bool2int.make store ~b:(var 0) ~x:(var 1))
      ~propagate:Bool2int.propagate ~n:2
      ~ranges:[ (0, 1); x_range ]
      ~satisfies:(fun a -> match a with [ b; x ] -> x = b | _ -> false)
  in
  case "bool2int: x declared wider than b" (0, 5);
  case "bool2int: x declared exactly [0,1]" (0, 1);
  case "bool2int: x declared with no overlap (unsat)" (2, 5);
  case "bool2int: x declared entirely negative (unsat)" (-4, -1);
  case "bool2int: x straddling zero" (-3, 3);
  case "bool2int: x declared {0} only" (0, 0);
  case "bool2int: x declared {1} only" (1, 1)

let test_bool2int_checking () =
  let run name xlo xhi bval xval expect_conflict =
    let store = mk_store [ ("b", 0, 1); ("x", xlo, xhi) ] in
    let prop = Bool2int.make store ~b:(var 0) ~x:(var 1) in
    let ok =
      match Store.fix store (var 0) bval placeholder_pruning with
      | Store.Conflict _ -> false
      | _ -> (
          match Store.fix store (var 1) xval placeholder_pruning with
          | Store.Conflict _ -> false
          | _ -> true)
    in
    if not ok then check (Printf.sprintf "bool2int I-P3 checking: %s (setup)" name) false
    else
      let got =
        match Bool2int.propagate prop store with
        | Propagator.Conflict _ -> true
        | Propagator.Fixpoint -> false
      in
      check (Printf.sprintf "bool2int I-P3 checking: %s" name) (got = expect_conflict)
  in
  run "b=0, x=0" 0 5 0 0 false;
  run "b=1, x=1" 0 5 1 1 false;
  run "b=0, x=1" 0 5 0 1 true;
  run "b=1, x=0" 0 5 1 0 true;
  run "b=1, x=3" 0 5 1 3 true;
  run "b=0, x=4" 0 5 0 4 true

let test_bool2int_idempotence () =
  let run name xlo xhi pre =
    let store = mk_store [ ("b", 0, 1); ("x", xlo, xhi) ] in
    let prop = Bool2int.make store ~b:(var 0) ~x:(var 1) in
    List.iter
      (fun f ->
        match f store with
        | Store.Conflict _ -> failwith "test_bool2int_idempotence: setup conflicted"
        | _ -> ())
      pre;
    match Bool2int.propagate prop store with
    | Propagator.Conflict _ ->
        check (Printf.sprintf "bool2int idempotence: %s (conflict)" name) true
    | Propagator.Fixpoint -> (
        let snap = Store.For_tests.snapshot store in
        match Bool2int.propagate prop store with
        | Propagator.Conflict _ ->
            check
              (Printf.sprintf
                 "bool2int idempotence: %s -- the second run conflicted where the first \
                  did not"
                 name)
              false
        | Propagator.Fixpoint ->
            check
              (Printf.sprintf "bool2int I-P2/I-P3: %s, second run moves nothing" name)
              (Store.For_tests.same_domains store snap))
  in
  run "nothing established, x wide" 0 5 [];
  run "b true" 0 5 [ (fun st -> Store.set_lo st (var 0) 1 placeholder_pruning) ];
  run "x >= 1" 0 5 [ (fun st -> Store.set_lo st (var 1) 1 placeholder_pruning) ];
  run "x already [0,1]" 0 1 []

let test_bool2int_conflicts () =
  (* A conflict whose reason is the EMPTY clause, and the header says why that is the
     correct and honest answer rather than a degenerate one: x is declared 2..5, b is a
     var bool, and the model is unsatisfiable from its declared domains alone. Both the
     fact read (b <= 1) and the bound it ran into (x >= 2) are still declared bounds,
     which have no literal -- they are the encoding's constant true (PROOF-FORMAT
     section 3) -- so the clause is empty, renders as `rup >= 1 ;` and is closed the
     D-0022/I-X7 way. Same route as `int_ne(x, x)`. *)
  let r, _ = bool2int_case ~b_range:(0, 1) ~x_range:(2, 5) ~pre:[] in
  (match r with
  | Propagator.Fixpoint -> check "bool2int: a declared-disjoint x conflicts at once" false
  | Propagator.Conflict c ->
      let e = c.Store.c_why in
      check "bool2int: a declared-disjoint x conflicts at once" true;
      check "bool2int: its reason is the empty clause (both bounds still declared)"
        (expl_lits e = Some ""));
  (* And a conflict whose reason is NOT empty: both bounds have been moved, so both have
     literals and both must appear. This is the half that would stay green if
     [ge_fact]/[le_fact] dropped every fact rather than only the declared ones -- the
     empty-clause case above cannot tell those two apart. *)
  let r, _ =
    bool2int_case ~b_range:(0, 1) ~x_range:(0, 5)
      ~pre:
        [
          (fun st -> Store.set_hi st (var 0) 0 placeholder_pruning);
          (fun st -> Store.set_lo st (var 1) 1 placeholder_pruning);
        ]
  in
  match r with
  | Propagator.Fixpoint -> check "bool2int: b false against x >= 1 conflicts" false
  | Propagator.Conflict c ->
      let e = c.Store.c_why in
      check "bool2int: b false against x >= 1 conflicts" true;
      check "bool2int: the conflict names both moved bounds, negated"
        (expl_lits e = Some "b_ge_1 ~x_ge_1")

let test_bool2int_rejects_non_bool () =
  let store = mk_store [ ("n", 0, 5); ("x", 0, 5) ] in
  raises "bool2int: make refuses a first argument that is not a var bool" (fun () ->
      ignore (Bool2int.make store ~b:(var 0) ~x:(var 1)))

(* ------------------------------------------ bool_clause and bool2int, past the checker *)

(* The row lib/flatzinc/compile.ml posts for a clause, by the same arithmetic:
     x_1 \/ ... \/ x_p \/ ~y_1 \/ ... \/ ~y_q  is  -sum_i x_i + sum_j y_j <= q - 1,
   expanded over the order encoding by the one door every other row goes through. The
   verbatim text of what that produces is pinned in [test_bool_rows]; here it is used so
   the rup is checked against the row a real model would actually carry. *)
let add_clause_row e (lits : (string * bool) list) =
  let q = List.length (List.filter (fun (_, p) -> not p) lits) in
  Encoding.add_int_lin_le e
    (List.map (fun (n, p) -> ((if p then -1 else 1), n)) lits)
    (q - 1)

(* [~model_id] is kept in the signature although [Justify.create] no longer takes one
   (M1-T31): the callers pass the row their explanation is about, and it documents the
   scene. It is no longer a fallback -- [expl] names its own row. *)
let write_and_emit dir base e ~expl ~model_id ~sol =
  ignore model_id;
  let opb = Filename.concat dir (base ^ ".opb") in
  let pbp = Filename.concat dir (base ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ base ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let id = Justify.emit ctx expl in
  Writer.delete w id;
  Writer.conclusion w (Writer.Sat (Encoding.assignment_lits e sol));
  close_out oc;
  (opb, pbp)

(* (a \/ ~b \/ c) with a false and b true established by real model rows. The pruning is
   c := true and its reason is the clause; the rup must close in a single unit
   propagation against the clause row. *)
(* The two facts are established in the STORE ONLY -- deliberately NOT as .opb rows,
   and this is load-bearing for every control below it.

   Measured, not reasoned: an earlier version of this scene posted `~a` and `b` as model
   rows, the way build_int_le_multi and friends above do. That makes the .opb force
   c true on its own, so a REASON WITH ITS FACTS DROPPED is still entailed by the model
   and veripb accepts it. A break that deleted the facts from a justification passed the
   whole suite -- 332 checks and 28 models -- until the scene was changed. It is the
   D-0016 hazard (a valid but useless generalisation) and D-0009's (restating a
   constraint is trivially valid) in one place, and it is the tenth instance of this
   project's signature failure mode, caught here rather than shipped.

   With the facts held only in the store, the .opb says nothing about a or b, so the
   clause `a \/ ~b \/ c` is RUP (it is the row) while every weakening or corruption of
   it is not. That is what makes [build_bool_clause_wrong] and
   [build_bool_clause_weakened] real controls rather than decoration. It is also
   faithful: in a real run these bounds come from a decision or from another
   propagator, neither of which is a model row. *)
let bool_clause_scene () =
  let e = Encoding.create () in
  Encoding.declare_bool e "a";
  Encoding.declare_bool e "b";
  Encoding.declare_bool e "c";
  let row = add_clause_row e [ ("a", true); ("b", false); ("c", true) ] in
  let store =
    Store.create ~names:[| "a"; "b"; "c" |]
      ~domains:[| Domain.make 0 1; Domain.make 0 1; Domain.make 0 1 |]
  in
  let prop = mk_bool_clause [ (0, true); (1, false); (2, true) ] store in
  (match Store.set_hi store (var 0) 0 placeholder_pruning with
  | Store.Changed -> ()
  | _ -> failwith "bool_clause_scene: a := false failed");
  (match Store.set_lo store (var 1) 1 placeholder_pruning with
  | Store.Changed -> ()
  | _ -> failwith "bool_clause_scene: b := true failed");
  (e, row, store, prop)

let build_bool_clause_unit dir =
  let e, row, store, prop = bool_clause_scene () in
  (match Bool_clause.propagate prop store with
  | Propagator.Conflict _ -> failwith "build_bool_clause_unit: conflicted"
  | Propagator.Fixpoint -> ());
  let entry = List.hd (Store.For_tests.trail_entries store) in
  let expl = Explanation.force (Store.explanation store entry) in
  write_and_emit dir "boolclause_unit" e ~expl ~model_id:row
    ~sol:[ ("a", 0); ("b", 1); ("c", 1) ]

(* The negative control. Same scene, same facts, but the claim's polarity is flipped:
   the derivation asserts c FALSE. That clause is not entailed -- a = 0, b = 1, c = 1
   satisfies every row in the .opb -- so veripb must reject it. Without this, "veripb
   accepted our rup" says nothing: [rup] searches for its own justification, and a test
   that only ever feeds it true clauses cannot tell a correct explanation from a lucky
   one. *)
let build_bool_clause_wrong dir =
  let e, row, _, _ = bool_clause_scene () in
  let expl =
    Explanation.clause [ Lit.bool_true "a"; Lit.bool_false "b"; Lit.bool_false "c" ]
  in
  write_and_emit dir "boolclause_wrong" e ~expl ~model_id:row
    ~sol:[ ("a", 0); ("b", 1); ("c", 1) ]

(* The second control, and the one that tests the direction the first cannot: a reason
   that is CORRECT AS FAR AS IT GOES but has dropped a literal. `~b \/ c` is a strictly
   stronger claim than the clause -- it asserts c whenever b holds, regardless of a --
   and a = 1, b = 1, c = 0 satisfies the .opb while falsifying it, so veripb must
   reject. A justification that quietly forgets a fact it read is the shape of break
   that a scene whose facts are model rows cannot see; see [bool_clause_scene]. *)
let build_bool_clause_weakened dir =
  let e, row, _, _ = bool_clause_scene () in
  let expl = Explanation.clause [ Lit.bool_false "b"; Lit.bool_true "c" ] in
  write_and_emit dir "boolclause_weakened" e ~expl ~model_id:row
    ~sol:[ ("a", 0); ("b", 1); ("c", 1) ]

(* The conflict route that ends in a REFUTATION rather than in a clause, which is the
   half a nogood over three literals cannot test: `a_ge_1 \/ ~b_ge_1 \/ c_ge_1` is a
   perfectly good derived constraint and is not contradicting, so nothing can be
   concluded from it alone -- the model-level refutations in test/models/bool_reif_unsat
   .fzn and bool_channel_unsat.fzn are where a nogood gets resolved down to the empty
   clause, and they run the whole pipeline. What IS testable here on its own is the
   empty clause: `bool_clause([], [])` conflicts immediately with [Explanation.clause []],
   which renders as `rup >= 1 ;` -- contradicting, and closed the D-0022/I-X7 way against
   an .opb whose only row is the false empty sum. Same route as `int_ne(x, x)` takes in
   test/models/ne_self_unsat.fzn, reached from the Boolean side.

   The three-literal conflict clause is not left unchecked: [Bool_clause] shares ONE
   [Explanation.t] between every pruning and every conflict of an instance (its header
   says why), so the value [build_bool_clause_unit] puts past the checker above is
   physically the same value a conflict of that clause would report. *)
let build_bool_clause_conflict dir =
  let e = Encoding.create () in
  Encoding.declare_bool e "a";
  ignore (add_clause_row e []);
  let store = Store.create ~names:[| "a" |] ~domains:[| Domain.make 0 1 |] in
  let prop = mk_bool_clause [] store in
  let expl =
    match Bool_clause.propagate prop store with
    | Propagator.Conflict c -> Explanation.force c.Store.c_why
    | Propagator.Fixpoint -> failwith "build_bool_clause_conflict: did not conflict"
  in
  let opb = Filename.concat dir "boolclause_empty.opb" in
  let pbp = Filename.concat dir "boolclause_empty.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "bool_clause([], []) -- the false empty sum" ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let id = Justify.emit ctx expl in
  Writer.conclusion w (Writer.Unsat (Some id));
  close_out oc;
  (opb, pbp)

(* bool2int's four pushes, each emitted and checked separately -- the module header
   claims "test/unit/test_prop.ml runs every one of them past the real checker rather
   than taking this paragraph's word for it", and these four runs are what make that
   sentence true. [x] is declared 0..5, so the b -> x upper push moves a bound four
   steps and its claim is `~x_ge_2` rather than the one-step case D-0010 warns is not
   enough of a test. *)
let bool2int_scene ~pre =
  let e = Encoding.create () in
  Encoding.declare_bool e "b";
  Encoding.declare_int e "x" ~lo:0 ~hi:5;
  (* row LE: x - b <= 0, then row GE: b - x <= 0, in the order compile.ml posts them. *)
  let row_le = Encoding.add_int_lin_le e [ (1, "x"); (-1, "b") ] 0 in
  let row_ge = Encoding.add_int_lin_le e [ (-1, "x"); (1, "b") ] 0 in
  let store =
    Store.create ~names:[| "b"; "x" |] ~domains:[| Domain.make 0 1; Domain.make 0 5 |]
  in
  let prop = Bool2int.make store ~b:(var 0) ~x:(var 1) in
  List.iter
    (fun f ->
      match f e store with
      | Store.Changed -> ()
      | _ -> failwith "bool2int_scene: setup did not move a bound")
    pre;
  (e, row_le, row_ge, store, prop)

(* Which push to read off the trail. Two pushes can land on the same variable in one
   call (b true moves both of x's bounds), so naming the variable is not enough -- and
   picking the wrong entry would silently check a different push than the one the test
   is named after. *)
type which_bound = Lo | Hi

let bool2int_push dir base ~pre ~wvar ~wbound ~sol =
  let e, row_le, _, store, prop = bool2int_scene ~pre in
  let before = Store.trail_length store in
  (match Bool2int.propagate prop store with
  | Propagator.Conflict _ -> failwith (base ^ ": conflicted")
  | Propagator.Fixpoint -> ());
  let n_new = Store.trail_length store - before in
  let entries =
    List.filteri (fun i _ -> i < n_new) (Store.For_tests.trail_entries store)
  in
  let moved (en : Store.entry) =
    match wbound with
    | Lo -> Domain.lo en.now > Domain.lo en.old
    | Hi -> Domain.hi en.now < Domain.hi en.old
  in
  let entry =
    match
      List.find_opt
        (fun (en : Store.entry) -> Var.equal en.var (var wvar) && moved en)
        entries
    with
    | Some en -> en
    | None -> failwith (base ^ ": the push under test never happened")
  in
  let expl = Explanation.force (Store.explanation store entry) in
  write_and_emit dir base e ~expl ~model_id:row_le ~sol

(* A setup bound, established in the store and NOT as an .opb row -- for the reason
   spelled out at [bool_clause_scene], which was measured here: with `b_ge_1` posted as
   a model row the .opb entails lo(x) := 1 by itself, so bool2int's reason verifies with
   its facts deleted and the four checks below stop testing the justification. The
   literal argument is kept so each caller still says which fact it is establishing. *)
let store_fact (_l : Lit.t) = ()

let build_bool2int_b_to_x_lo dir =
  bool2int_push dir "bool2int_b_to_x_lo"
    ~pre:
      [
        (fun e st ->
          store_fact (Lit.bool_true "b");
          ignore e;
          Store.set_lo st (var 0) 1 placeholder_pruning);
      ]
    ~wvar:1 ~wbound:Lo
    ~sol:[ ("b", 1); ("x", 1) ]

let build_bool2int_b_to_x_hi dir =
  bool2int_push dir "bool2int_b_to_x_hi"
    ~pre:
      [
        (fun e st ->
          store_fact (Lit.bool_false "b");
          ignore e;
          Store.set_hi st (var 0) 0 placeholder_pruning);
      ]
    ~wvar:1 ~wbound:Hi
    ~sol:[ ("b", 0); ("x", 0) ]

let build_bool2int_x_to_b_lo dir =
  (* x >= 1 established by a real row; the push under test is lo(b) := 1. Its clause is
     `b_ge_1 \/ ~x_ge_1`, which is RUP against row LE (x <= b), not against row GE --
     the checker has to find that for itself, which is the point of emitting it. *)
  bool2int_push dir "bool2int_x_to_b_lo"
    ~pre:
      [
        (fun e st ->
          store_fact (Lit.ge "x" 1);
          ignore e;
          Store.set_lo st (var 1) 1 placeholder_pruning);
      ]
    ~wvar:0 ~wbound:Lo
    ~sol:[ ("b", 1); ("x", 1) ]

let build_bool2int_x_to_b_hi dir =
  bool2int_push dir "bool2int_x_to_b_hi"
    ~pre:
      [
        (fun e st ->
          store_fact (Lit.le "x" 0);
          ignore e;
          Store.set_hi st (var 1) 0 placeholder_pruning);
      ]
    ~wvar:0 ~wbound:Hi
    ~sol:[ ("b", 0); ("x", 0) ]

(* The negative control for the channelling: the b -> x scene with the claim's polarity
   flipped. b is false, so x <= 0 is entailed and x >= 1 is not. *)
let build_bool2int_wrong dir =
  let e, row_le, _, _, _ =
    bool2int_scene
      ~pre:
        [
          (fun e st ->
            store_fact (Lit.bool_false "b");
            ignore e;
            Store.set_hi st (var 0) 0 placeholder_pruning);
        ]
  in
  let expl = Explanation.clause [ Lit.ge "x" 1; Lit.bool_true "b" ] in
  write_and_emit dir "bool2int_wrong" e ~expl ~model_id:row_le ~sol:[ ("b", 0); ("x", 0) ]

(* The control that was missing, and the reason this file's scenes stopped posting their
   setup facts as model rows. b is false, so bool2int pushes hi(x) := 0 with the reason
   `~x_ge_1 \/ b_ge_1` -- the claim, disjoined with the negation of the one fact it
   read. This emits the claim ALONE, which is what a justification that forgot to record
   its facts would emit: "x <= 0", unconditionally, which is simply false of the model
   (b = 1, x = 1 is a solution). veripb must reject it.

   Measured: deleting the facts from [implication] passed all 332 checks and all 28
   models before this control existed, because the four positive push checks above
   carried their facts as .opb rows and a factless claim was therefore still entailed.
   That is the tenth instance of this project's signature failure mode; it is the one
   the task asked to be looked for, and it was in this file rather than in lib/. *)
let build_bool2int_factless dir =
  let e, row_le, _, _, _ =
    bool2int_scene
      ~pre:
        [
          (fun e st ->
            store_fact (Lit.bool_false "b");
            ignore e;
            Store.set_hi st (var 0) 0 placeholder_pruning);
        ]
  in
  let expl = Explanation.clause [ Lit.le "x" 0 ] in
  write_and_emit dir "bool2int_factless" e ~expl ~model_id:row_le
    ~sol:[ ("b", 0); ("x", 0) ]

(* ------------------------------------------- the .opb rows, verbatim, per builtin *)

let compiled_rows src =
  let t = compile_src src in
  List.map Opb.constr_to_string (Encoding.For_tests.constraints t.Compile.encoding)

let test_bool_rows () =
  (* The encoding is normative (docs/PROOF-FORMAT.md section 3) and a silent change of
     row shape is exactly the class of defect D-0010 was, so these are pinned as text.
     Every row below is a clause -- coefficient-1 literals against a right-hand side of
     1 -- which is what makes bool_clause's rup close in a single unit propagation, and
     is also the property the D-0030 check downstream rests on. *)
  let decl = "var bool: a;\nvar bool: b;\nvar bool: c;\n" in
  let rows src = compiled_rows (decl ^ src ^ "solve satisfy;\n") in
  check "bool_clause: the row is the clause, over the order encoding"
    (rows "constraint bool_clause([a, b], [c]);\n"
    = [ "+1 a_ge_1 +1 b_ge_1 +1 ~c_ge_1 >= 1 ;" ]);
  check "bool_clause: an all-negative clause"
    (rows "constraint bool_clause([], [a, b]);\n" = [ "+1 ~a_ge_1 +1 ~b_ge_1 >= 1 ;" ]);
  check "array_bool_or: one forward clause and one backward clause per operand"
    (rows "constraint array_bool_or([a, b], c);\n"
    = [
        "+1 ~c_ge_1 +1 a_ge_1 +1 b_ge_1 >= 1 ;";
        "+1 c_ge_1 +1 ~a_ge_1 >= 1 ;";
        "+1 c_ge_1 +1 ~b_ge_1 >= 1 ;";
      ]);
  check "array_bool_and: one forward clause per operand and one backward clause"
    (rows "constraint array_bool_and([a, b], c);\n"
    = [
        "+1 ~c_ge_1 +1 a_ge_1 >= 1 ;";
        "+1 ~c_ge_1 +1 b_ge_1 >= 1 ;";
        "+1 c_ge_1 +1 ~a_ge_1 +1 ~b_ge_1 >= 1 ;";
      ]);
  check "bool_eq: the two implications"
    (rows "constraint bool_eq(a, b);\n"
    = [ "+1 ~a_ge_1 +1 b_ge_1 >= 1 ;"; "+1 a_ge_1 +1 ~b_ge_1 >= 1 ;" ]);
  check "bool_not: they cannot both be false, and cannot both be true"
    (rows "constraint bool_not(a, b);\n"
    = [ "+1 a_ge_1 +1 b_ge_1 >= 1 ;"; "+1 ~a_ge_1 +1 ~b_ge_1 >= 1 ;" ]);
  (* An empty operand array is the identity of its connective, and compile.ml gets that
     from the ordinary path rather than from an empty-array special case. *)
  check "array_bool_or([], r): the forward clause degenerates to the unit ~r"
    (rows "constraint array_bool_or([], c);\n" = [ "+1 ~c_ge_1 >= 1 ;" ]);
  check "array_bool_and([], r): the backward clause degenerates to the unit r"
    (rows "constraint array_bool_and([], c);\n" = [ "+1 c_ge_1 >= 1 ;" ]);
  (* bool2int against an integer: the two halves of the equality, LE first. Pinned
     because lib/core/prop/bool2int.ml's worked RUP checks assume that order. *)
  (* x is declared 0..2, so its order encoding carries a consistency clause of its own
     (x >= 2 -> x >= 1) and that row comes FIRST. It is pinned here rather than skipped
     because every id in the proof counts from it: a row appearing or disappearing above
     the model rows shifts every later citation, which is PROOF-FORMAT section 2's trap
     in a different costume. `a` needs no such clause -- a var bool has exactly one
     order literal (D-0007), which is why the all-Boolean pins above have none. *)
  check "bool2int: x's consistency clause, then row LE (x - b <= 0), then row GE"
    (compiled_rows
       "var bool: a;\nvar 0..2: x;\nconstraint bool2int(a, x);\nsolve satisfy;\n"
    = [
        "+1 ~x_ge_2 +1 x_ge_1 >= 1 ;";
        "+1 ~x_ge_1 +1 ~x_ge_2 +1 a_ge_1 >= 2 ;";
        "+1 x_ge_1 +1 x_ge_2 +1 ~a_ge_1 >= 1 ;";
      ])

let test_bool_ground_rows () =
  (* Constants fold, and the row stays an EXACT statement of the constraint rather than
     a stronger one: each true constant literal weakens the right-hand side by one. A
     tautology therefore posts a vacuous row and NO propagator -- compile.ml's header
     calls that asymmetry load-bearing, because an instance over the remaining literals
     would assert something the constraint does not say and would prune values that are
     in solutions. *)
  let t =
    compile_src "var bool: a;\nconstraint bool_clause([a, true], []);\nsolve satisfy;\n"
  in
  (* `a \/ true`. The true constant weakens the right-hand side from 0 to... precisely
     to the point where the row says nothing: `+1 a_ge_1 >= 0` is satisfied by every
     assignment. That is the row being an EXACT statement of a tautology rather than a
     stronger one -- the unit `+1 a_ge_1 >= 1` would be wrong, and is what a fold that
     dropped the constant instead of counting it would produce. *)
  check "bool_clause with a true constant: the row is vacuous, not the unit a"
    (List.map Opb.constr_to_string (Encoding.For_tests.constraints t.Compile.encoding)
    = [ "+1 a_ge_1 >= 0 ;" ]);
  check "bool_clause with a true constant: no propagator is posted"
    (Engine.n_instances t.Compile.engine = 0);
  let t =
    compile_src "var bool: a;\nconstraint bool_clause([a, false], []);\nsolve satisfy;\n"
  in
  check "bool_clause with a false constant: the constant simply drops"
    (List.map Opb.constr_to_string (Encoding.For_tests.constraints t.Compile.encoding)
    = [ "+1 a_ge_1 >= 1 ;" ]);
  check "bool_clause with a false constant: the propagator is still posted"
    (Engine.n_instances t.Compile.engine = 1);
  (* `bool_clause([], [])` is the false clause: a legal, unsatisfiable model, posted with
     no special case. The row is the empty sum >= 1. *)
  let t = compile_src "var bool: a;\nconstraint bool_clause([], []);\nsolve satisfy;\n" in
  check "bool_clause([], []): the row is the false empty sum"
    (List.map Opb.constr_to_string (Encoding.For_tests.constraints t.Compile.encoding)
    = [ ">= 1 ;" ]);
  (* A variable at both polarities is a tautology and posts a vacuous row -- but the
     propagator IS posted, because no constant folded away: it simply never fires. *)
  let t =
    compile_src "var bool: a;\nconstraint bool_clause([a], [a]);\nsolve satisfy;\n"
  in
  check "bool_clause(a, ~a): a tautology over one variable posts a vacuous row"
    (List.map Opb.constr_to_string (Encoding.For_tests.constraints t.Compile.encoding)
    = [ ">= 0 ;" ])

let test_bool_type_rejections () =
  (* A `var 0..1` is NOT a `var bool`: FlatZinc types them differently and the difference
     is not cosmetic, since SPEC 2.2 prints a bool as false/true under its declared type
     and the propagators spell every literal as b_ge_1. The diagnostic has to name the
     variable and the way out. *)
  expect_capped "bool_clause: a var 0..1 argument is refused, by name"
    ~needles:[ "bool_clause"; "`n`"; "var bool"; "bool2int" ]
    "var 0..1: n;\nconstraint bool_clause([n], []);\nsolve satisfy;\n";
  expect_capped "array_bool_or: a non-Boolean operand is refused"
    ~needles:[ "array_bool_or"; "`n`"; "var bool" ]
    "var 0..1: n;\nvar bool: r;\nconstraint array_bool_or([n], r);\nsolve satisfy;\n";
  expect_capped "array_bool_and: a non-Boolean reifier is refused"
    ~needles:[ "array_bool_and"; "`n`"; "var bool" ]
    "var bool: a;\nvar 0..1: n;\nconstraint array_bool_and([a], n);\nsolve satisfy;\n";
  expect_capped "bool_eq: a non-Boolean argument is refused"
    ~needles:[ "bool_eq"; "`n`"; "var bool" ]
    "var bool: a;\nvar 0..1: n;\nconstraint bool_eq(a, n);\nsolve satisfy;\n";
  expect_capped "bool_not: a non-Boolean argument is refused"
    ~needles:[ "bool_not"; "`n`"; "var bool" ]
    "var bool: a;\nvar 0..1: n;\nconstraint bool_not(a, n);\nsolve satisfy;\n";
  expect_capped "bool2int: a non-Boolean FIRST argument is refused"
    ~needles:[ "bool2int"; "`n`"; "var bool" ]
    "var 0..1: n;\nvar 0..5: x;\nconstraint bool2int(n, x);\nsolve satisfy;\n";
  expect_capped "bool_clause: a non-Boolean integer constant is refused"
    ~needles:[ "bool_clause"; "Boolean" ]
    "var bool: a;\nconstraint bool_clause([a, 2], []);\nsolve satisfy;\n";
  (* And the other direction, so the type check cannot become a way to refuse anything
     awkward: bool2int's SECOND argument is an ordinary integer and must be accepted,
     wide domain and all. *)
  expect_compiles "bool2int: a wide integer second argument still compiles"
    "var bool: b;\nvar 0..1000: x;\nconstraint bool2int(b, x);\nsolve satisfy;\n"

(* -------------------------------------------- the six builtins actually get posted *)

let test_bool_instances_posted () =
  (* compile.ml ACCEPTING a constraint and compile.ml POSTING it are different things,
     and an ignored constraint still lets a model "solve". The models in test/models/
     answer this by having answers that depend on the Boolean constraint; this asks the
     same question of the instance count, where an off-by-one decomposition shows up
     directly rather than through a search that happens to recover. *)
  let n src = Engine.n_instances (compile_src src).Compile.engine in
  let decl = "var bool: a;\nvar bool: b;\nvar bool: c;\n" in
  check "bool_clause posts one instance"
    (n (decl ^ "constraint bool_clause([a, b], [c]);\nsolve satisfy;\n") = 1);
  check "array_bool_or posts one instance per clause (1 forward + 2 backward)"
    (n (decl ^ "constraint array_bool_or([a, b], c);\nsolve satisfy;\n") = 3);
  check "array_bool_and posts one instance per clause (2 forward + 1 backward)"
    (n (decl ^ "constraint array_bool_and([a, b], c);\nsolve satisfy;\n") = 3);
  check "bool_eq posts two instances, one per implication"
    (n (decl ^ "constraint bool_eq(a, b);\nsolve satisfy;\n") = 2);
  check "bool_not posts two instances"
    (n (decl ^ "constraint bool_not(a, b);\nsolve satisfy;\n") = 2);
  check "bool2int between two variables posts one instance"
    (n "var bool: b;\nvar 0..5: x;\nconstraint bool2int(b, x);\nsolve satisfy;\n" = 1);
  (* When either side is a constant there is nothing to channel and compile.ml routes to
     the ordinary ground equality, which is two Linear instances. Stated as a check so
     that routing cannot change silently. *)
  check "bool2int against a constant integer routes to the ordinary equality"
    (n "var bool: b;\nconstraint bool2int(b, 1);\nsolve satisfy;\n" = 2)

(* ------------------------------- D-0030: no single .opb row refutes the UNSAT models *)

(* The largest value a row's left-hand side can attain. Each pb variable is set once, so
   its contribution is the better of "all its positive occurrences" and "all its negated
   ones" -- which is why this cannot be a plain sum of positive coefficients: a row
   mentioning both x and ~x would be over-counted, and over-counting is the direction
   that would make this check pass when it should fail. *)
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

(* test/models/, located the way test_flatzinc.ml and test_output.ml locate it. Not
   finding it is a FAILURE, never a skip: a check that silently does not run is the
   failure mode this whole section exists for. *)
let rec bool_find_up dir marker depth =
  if depth <= 0 then None
  else if Sys.file_exists (Filename.concat dir marker) then Some dir
  else
    let parent = Filename.dirname dir in
    if String.equal parent dir then None else bool_find_up parent marker (depth - 1)

let bool_models_dir =
  let marker = Filename.concat "test" (Filename.concat "models" "bool_reif_unsat.fzn") in
  match bool_find_up (Sys.getcwd ()) marker 12 with
  | Some d -> Some (Filename.concat d (Filename.concat "test" "models"))
  | None -> (
      match bool_find_up (Filename.dirname Sys.executable_name) marker 12 with
      | Some d -> Some (Filename.concat d (Filename.concat "test" "models"))
      | None -> None)

(* D-0030's finding, as a check. `root_unsat`'s .opb carries
   `+1 ~x_ge_2 +1 ~x_ge_3 >= 3` -- two coefficient-1 literals asked to sum to 3 -- so the
   model is refuted by a single row and a proof containing NO derivation at all verifies
   against it. An UNSAT instance with that property cannot test whether a derivation was
   load-bearing, which is why M1-T38 exists.

   Checked two ways, because the first is arithmetic on our own reading of the row and
   the second asks the checker:

     1. every row's maximum attainable left-hand side reaches its right-hand side;
     2. veripb REJECTS a proof that derives nothing and concludes `UNSAT : @ci`, for
        every model row id i in turn. If any one were accepted, that row alone refutes
        the model and everything above it is decoration. *)
let test_no_single_row_refutes name model =
  match bool_models_dir with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: test/models was not found, so the D-0030 single-row check did NOT run. \
         Do not treat this as a pass.\n"
        name
  | Some dir_models -> (
      let t = compile_src (read_file (Filename.concat dir_models model)) in
      let e = t.Compile.encoding in
      let rows = Encoding.For_tests.constraints e in
      let bad =
        List.filter
          (fun c -> Opb.relation c = Opb.Ge && max_attainable_lhs c < Opb.rhs c)
          rows
      in
      check
        (Printf.sprintf "%s: no .opb row is infeasible on its own (D-0030)" name)
        (bad = []);
      List.iter
        (fun c -> Printf.printf "       infeasible alone: %s\n" (Opb.constr_to_string c))
        bad;
      (* The same claim, put to the checker rather than to our arithmetic. *)
      match veripb_path () with
      | None ->
          incr failures;
          Printf.printf
            "FAIL %s: veripb not found -- the D-0030 single-row check did NOT run. Do \
             not treat this as a pass.\n"
            name
      | Some veripb -> (
          let dir = Filename.temp_file "baguette_d0030" "" in
          Sys.remove dir;
          Sys.mkdir dir 0o700;
          let opb = Filename.concat dir "m.opb" in
          let oc = open_out opb in
          Encoding.write_opb ~comments:[ name ] e oc;
          close_out oc;
          let n = Opb.n_checker_constraints rows in
          let accepted = ref [] in
          for i = 1 to n do
            let pbp = Filename.concat dir "empty.pbp" in
            let oc = open_out pbp in
            (* A proof that derives NOTHING. If the checker accepts it, row i alone is
               contradicting -- exactly root_unsat's defect. *)
            Printf.fprintf oc
              "pseudo-Boolean proof version 3.0\n\
               f %d ;\n\
               output NONE ;\n\
               conclusion UNSAT : @c%d ;\n\
               end pseudo-Boolean proof ;\n"
              n i;
            close_out oc;
            let log = Filename.concat dir "log" in
            let rc =
              Sys.command
                (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
                   (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
            in
            if rc = 0 then accepted := i :: !accepted;
            (try Sys.remove pbp with _ -> ());
            try Sys.remove log with _ -> ()
          done;
          check
            (Printf.sprintf
               "%s: veripb rejects a derivation-free proof against each of the %d model \
                rows (D-0030)"
               name n)
            (!accepted = []);
          if !accepted <> [] then
            Printf.printf
              "       rows accepted as contradicting on their own: %s -- this model is \
               as hollow as root_unsat\n"
              (String.concat ", "
                 (List.map (fun i -> Printf.sprintf "@c%d" i) (List.rev !accepted)));
          (try Sys.remove opb with _ -> ());
          try Sys.rmdir dir with _ -> ()))

(* The control for that check, without which it is not evidence. D-0030 registered
   root_unsat as [Known_slack] rather than weakening it away; this is the local mirror
   of that decision -- the procedure is run against the row that is known to be bad and
   must find it. If the check ever stops being able to see the defect, the two checks
   above would go on passing and mean nothing, which is the failure mode itself. *)
let test_single_row_check_can_fire () =
  (* root_unsat's second row, verbatim from D-0030. *)
  let c = Opb.ge [ (1, Lit.le "x" 1); (1, Lit.le "x" 2) ] 3 in
  check "D-0030 control: the max-attainable check DOES fire on root_unsat's bad row"
    (max_attainable_lhs c < Opb.rhs c);
  let ok = Opb.clause [ Lit.bool_true "a"; Lit.bool_false "b" ] in
  check "D-0030 control: it does not fire on an ordinary clause"
    (max_attainable_lhs ok >= Opb.rhs ok);
  (* The over-counting trap: a row mentioning one variable at both polarities can only
     reach 1, not 2, and a plain sum of positive coefficients would say 2 and call this
     row satisfiable. *)
  let both = Opb.ge [ (1, Lit.bool_true "a"); (1, Lit.bool_false "a") ] 2 in
  check "D-0030 control: a variable at both polarities is counted once, not twice"
    (max_attainable_lhs both = 1 && max_attainable_lhs both < Opb.rhs both)

(* ------------------------------------------------------------------------ main *)

(* ------------------------------------- I-X6 on the JUSTIFICATION half (M2-T8)

   D-0026 discharges I-X6 on the reason half by construction: a [Reason.t] is data and
   [Reason.lits] takes no store, so it cannot read live state even in principle. The
   justification half is still a thunk and still can, and a thunk that decided which trail
   entry witnesses a bound *at force time* rather than at push time would render a later
   bound as the reason for an earlier pruning. That is the defect
   [explain_cross_conflict] shipped until M1-T13, which was harmless only by accident.

   Nothing in the suite could see it. Measured: moving [Linear]'s per-term snapshot
   decision inside the thunk reddened zero checks across every unit binary and all 34
   models, because search forces what it forces immediately. This test is what closes
   that, and the way it closes it is the only way available -- run the same scene twice
   and force at two different moments:

     A: force immediately, while the store still says what the propagator read;
     B: move the cited bound to a DIFFERENT row's entry first, then force.

   A snapshotting thunk gives the same derivation both times. A live-reading one cites
   whatever moved the bound most recently, so B names row 902 where A names 901. The two
   runs are separate stores because [Explanation.force] memoises: forcing once in one
   store would make the second observation unreachable. *)
let test_ix6_justification_snapshot () =
  let scene ~move_after =
    let store = mk_store [ ("x", 0, 5); ("y", 0, 5) ] in
    (* rhs 10, not something tighter: the row must push x while leaving y a range, or the
       second push below lands on a fixed variable and conflicts instead of moving a
       bound -- which would make this a test of nothing. The precondition is asserted
       rather than assumed, and it is what caught that first draft. *)
    let prop = Linear.make store [ (2, var 0); (3, var 1) ] 10 ~row_id:1 in
    (* y >= 1, by "some earlier propagator" whose row is 901. *)
    ignore (Store.set_lo store (var 1) 1 placeholder_pruning);
    let before = Store.trail_length store in
    (match Linear.propagate prop store with
    | Propagator.Conflict _ -> failwith "test_ix6: expected a pruning"
    | Propagator.Fixpoint -> ());
    let e =
      match
        List.find_opt
          (fun (en : Store.entry) -> Var.equal en.Store.var (var 0))
          (List.filteri
             (fun i _ -> i < Store.trail_length store - before)
             (Store.For_tests.trail_entries store))
      with
      | Some e -> e
      | None -> failwith "test_ix6: x was not pushed"
    in
    if move_after then
      (* A DIFFERENT row now holds y's lower bound. Under the O(1) support this is what
         [Store.lo_reasons] would answer from here on, so a thunk that asks again gets
         902 and a thunk that snapshotted keeps 901. *)
      ignore
        (Store.set_lo store (var 1) 2
           (Reason.because ~concludes:None Reason.none (Explanation.model_row 902)));
    (Explanation.to_string (Explanation.force (Store.explanation store e)), store)
  in
  let a, _ = scene ~move_after:false in
  let b, store_b = scene ~move_after:true in
  (* The scene has to actually move the bound, or this test proves nothing. *)
  check "I-X6: the cited bound really was moved by another row before forcing"
    (Domain.lo (Store.get store_b (var 1)) = 2
    &&
    match Store.lo_reasons store_b (var 1) with
    | [ Explanation.Model_row 902 ] -> true
    | _ -> false);
  check "I-X6: the pruning's derivation cites the entry it read AT THE PUSH"
    (a = b && String.length a > 0);
  check "I-X6: and it is row 901's entry, not the row that moved the bound later"
    (let contains needle hay =
       let n = String.length needle and h = String.length hay in
       let rec go i = i + n <= h && (String.sub hay i n = needle || go (i + 1)) in
       go 0
     in
     contains "901" b && not (contains "902" b))

(* ------------------- I-X6 on the CROSS-ROW CONFLICT path (the M2-T8 blind spot)

   [Linear.explain_cross_conflict] is the other [Deferred] this module builds, and it was
   the one nothing checked. I-X6 carried it as an open blind spot: M1-T13 hoisted its
   lookup out of the thunk but left the store in scope one line above, and M2-T8 measured
   that putting the lookup back reddens *zero* checks. Re-measured 2026-09-17 before this
   test was written, and it is worse than "no unit check": 0 unit failures, 34/34 models,
   and all 102 proof artefacts byte-identical. A violation in a function
   [test_matrix.ml] proves is reached, that nothing in the suite can see, is this
   project's signature failure mode.

   The path has exactly one route, established by [test_matrix.ml]'s white-box cross-row
   scene: a row naming the same variable twice, `2d - d <= -4` over `d` in 0..6. Term 0
   pushes `hi(d)` down to 1; term 1 then computes its own push from the `mins` taken
   *before* that, asks for `lo(d) >= 4`, and crosses the upper bound term 0 just
   established. Nothing else reaches it -- two separate instances meeting in a third row
   is reported as that row's own slack, never as a cross-row conflict.

   The scene is run twice and the conflict's derivation forced at two different moments,
   which is the only way available (compare [test_ix6_justification_snapshot]):

     A: force immediately, while the store still says what the propagator read;
     B: let a DIFFERENT row take over `hi(d)` first, then force.

   The two runs are separate stores because [Explanation.force] memoises.

   It fires on a WRONG ANSWER and not on a crash, which is the half that matters: a
   live-reading thunk renders `model_row(902)` where a snapshotting one renders the
   derivation of the entry that actually held the bound at the push. It is a different
   shape from the two tests M2-T8 added -- those catch the per-term snapshot moving into
   [justified_of_snaps]'s thunk, where the pruning's own entry supports the bound and the
   derivation cites itself, so the symptom is a stack overflow rather than an answer. Here
   the interloper is a plain [Model_row] and there is no recursion to run away: both runs
   terminate and one of them is simply wrong.

   Two things this test needs that a first draft got wrong, both left in as comments
   because each one silently turned it green against the break:

     - the render must force RECURSIVELY. [Explanation.to_string] prints an unforced
       citation as "deferred[?]" whichever row it names, so the shallow renderer cannot
       see the difference at all.
     - nothing may force the conflict before the move. [Explanation.force] memoises, so
       an eagerly-placed shape assertion fixes the answer and makes the observation
       unreachable -- which is why the shape check below sits *after* the render. *)

let rec render_deep e =
  match Explanation.force e with
  | Explanation.Combine { divisor; _ } as c_ ->
      let summands = Explanation.summands_list c_ in
      Printf.sprintf "combine(%s)/%d"
        (String.concat " + "
           (List.map
              (function
                | Explanation.Term (c, e) -> Printf.sprintf "%d*%s" c (render_deep e)
                | Explanation.Linear_term r ->
                    Printf.sprintf "term(%+d*%s@%d%s)" r.Explanation.lt_coeff
                      r.Explanation.lt_name r.Explanation.lt_value
                      (match r.Explanation.lt_cited with
                      | [] -> ""
                      | es -> ", cites " ^ String.concat " + " (List.map render_deep es))
                | (Explanation.Weaken _ | Explanation.Defining _ | Explanation.Rows _) as
                  w ->
                    Explanation.summand_to_string w)
              summands))
        divisor
  | Explanation.Cut { e1 = a; e2 = b; c1; c2; _ } ->
      Printf.sprintf "cut(%d*%s + %d*%s)" c1 (render_deep a) c2 (render_deep b)
  | other -> Explanation.to_string other

let string_contains needle hay =
  let n = String.length needle and h = String.length hay in
  let rec go i = i + n <= h && (String.sub hay i n = needle || go (i + 1)) in
  go 0

let test_ix6_cross_conflict_snapshot () =
  let scene ~move_after =
    let store = mk_store [ ("d", 0, 6) ] in
    let prop = Linear.make store [ (2, var 0); (-1, var 0) ] (-4) ~row_id:7001 in
    let c =
      match Linear.propagate prop store with
      | Propagator.Conflict c -> c
      | Propagator.Fixpoint -> failwith "I-X6 cross: the scene did not conflict at all"
    in
    if move_after then
      (* [d] is 0..1 at this point -- term 0 pushed hi to 1 and term 1's push failed, so
         nothing else moved. A different row now holds hi(d), which is the bound the
         conflict ran into. Under the O(1) support that is what [Store.hi_reasons]
         answers from here on, so a thunk that asks again gets 902 where a thunk that
         snapshotted keeps the entry it actually read. *)
      ignore
        (Store.set_hi store (var 0) 0
           (Reason.because ~concludes:None Reason.none (Explanation.model_row 902)));
    let rendered = render_deep c.Store.c_why in
    (* AFTER the render, deliberately: see the last paragraph of the comment above. This
       reads the memo rather than forcing anything. D-0013 step 5's shape WAS the
       two-summand, divisor-1 [Combine]; since M8-bits-encoding-T2 (D-0132 section 2.4)
       it is the row over every term, divisor 1, with the crossed term a [Linear_term]
       that CITES the opposite bound's derivation -- which is how [test_matrix.ml]'s
       [classify_conflict] tells this path from the row's own slack conflict. *)
    let is_cross =
      match Explanation.force c.Store.c_why with
      | Explanation.Combine { divisor = 1; _ } as d -> (
          match Explanation.summands_list d with
          | Explanation.Term (1, Explanation.Model_row _) :: summands ->
              List.exists
                (function
                  | Explanation.Linear_term r -> r.Explanation.lt_cited <> [] | _ -> false)
                summands
          | _ -> false)
      | _ -> false
    in
    (rendered, is_cross, store)
  in
  let a, a_cross, _ = scene ~move_after:false in
  let b, b_cross, store_b = scene ~move_after:true in
  check
    "I-X6 cross: the scene reaches Linear's cross-row conflict path at all (D-0013 step \
     5)"
    (a_cross && b_cross);
  (* Without this the test could pass by the interloper never landing, which is the
     vacuous-control failure the D-0030 checks in this file also guard against. *)
  check "I-X6 cross: and another row really did take the cited bound over before forcing"
    (Domain.hi (Store.get store_b (var 0)) = 0
    && Store.hi_reasons store_b (var 0) = [ Explanation.For_tests.fresh_model_row 902 ]);
  check "I-X6 cross: the conflict's derivation cites the bound it read AT THE PUSH"
    (a = b && String.length a > 0);
  check "I-X6 cross: and not the row that took that bound over afterwards"
    (string_contains "model_row(7001)" b && not (string_contains "902" b))

(* ------------------------- D-0124: the REASON half, materialised later (M7-T27 (a))

   Since D-0124 a [Linear] pruning's reason is a [Reason.Later]: nothing per term is kept
   on the trail, and the facts are rebuilt from a [Store.history] -- the trail cut at the
   pruning's own position -- when they are asked for. That moves I-X6's exposure onto the
   reason half, which D-0026 had discharged by the type ([Reason.t] was a list). So the
   first test does for the reason exactly what [test_ix6_justification_snapshot] does for
   the justification: run the scene twice, move the stated bound by another row in
   between, materialise at two moments, demand the same answer. The second adds the one
   failure the type can no longer rule out and the history's witness check exists for: a
   materialisation after the trail below the pruning has been unwound and re-pushed, which
   a reader that trusted positions alone would answer WRONGLY rather than crash on.

   Scene, both tests: 2x + 3y <= 10 over x in 0..5, y in 0..3, y >= 1 by row 901, so the
   row pushes x <= floor((10 - 3) / 2) = 3 and nothing else (y's own bound from the row is
   3, where it already is -- over 0..5 the row would push y too and the newest entry would
   not be x's). The reason is [y >= 1]; the justification cites 901. *)

let test_d0124_reason_reads_history () =
  let scene ~move_after =
    let store = mk_store [ ("x", 0, 5); ("y", 0, 3) ] in
    let prop = Linear.make store [ (2, var 0); (3, var 1) ] 10 ~row_id:1 in
    ignore (Store.set_lo store (var 1) 1 placeholder_pruning);
    (match Linear.propagate prop store with
    | Propagator.Conflict _ -> failwith "D-0124: expected a pruning"
    | Propagator.Fixpoint -> ());
    let e = Store.trail_entry store (Store.trail_length store - 1) in
    check "D-0124: the newest entry is the row's push of x"
      (Var.equal e.Store.var (var 0));
    check "D-0124: a Linear pruning's reason is stored deferred, not as a list"
      (match e.Store.reason with
      | Reason.Later _ -> true
      | Reason.Facts _ | Reason.Rebuilt _ -> false);
    if move_after then (
      (* Both of y's bounds move AFTER the pruning, by other rows: the lower one, which
         the reason states, to 2 by row 902; the upper one, which it does not state, by
         903. A reason reading the live store would now say y >= 2 and a justification
         reading it would cite 902; one reading the history says y >= 1 and cites 901. *)
      ignore
        (Store.set_lo store (var 1) 2
           (Reason.because ~concludes:None Reason.none (Explanation.model_row 902)));
      ignore
        (Store.set_hi store (var 1) 2
           (Reason.because ~concludes:None Reason.none (Explanation.model_row 903))));
    ( Reason.lits e.Store.reason,
      Reason.to_string e.Store.reason,
      render_deep (Store.explanation store e),
      store )
  in
  let la, sa, ja, _ = scene ~move_after:false in
  let lb, sb, jb, store_b = scene ~move_after:true in
  check "D-0124: the interloper really moved the stated bound before materialising"
    (Domain.lo (Store.get store_b (var 1)) = 2);
  check "D-0124: materialised at the push, the reason is y >= 1 and nothing about x"
    (la = [ Lit.ge "y" 1 ] && sa = "y>=1");
  check "D-0124: materialised after the bound moved, the reason is the same"
    (lb = la && sb = sa);
  check "D-0124: and the justification cites 901, not the rows that moved y afterwards"
    (ja = jb && string_contains "901" jb
    && (not (string_contains "902" jb))
    && not (string_contains "903" jb))

let test_d0124_unwound_history_is_refused () =
  let refused_as_ix6 f =
    match f () with
    | exception Invalid_argument m -> string_contains "I-X6" m
    | exception _ -> false
    | _ -> false
  in
  let store = mk_store [ ("x", 0, 5); ("y", 0, 3) ] in
  let prop = Linear.make store [ (2, var 0); (3, var 1) ] 10 ~row_id:1 in
  Store.new_level store;
  ignore (Store.set_lo store (var 1) 1 placeholder_pruning);
  (match Linear.propagate prop store with
  | Propagator.Conflict _ -> failwith "D-0124: expected a pruning"
  | Propagator.Fixpoint -> ());
  let e = Store.trail_entry store (Store.trail_length store - 1) in
  (* Taken now, because the arena entry it names is wiped by the backtrack below -- the
     thunk itself survives in this binding, which is exactly the situation the check is
     for: a closure that outlived the trail it reads. *)
  let ex = Store.explanation store e in
  check "D-0124: on the trail, the reason materialises"
    (Reason.lits e.Store.reason = [ Lit.ge "y" 1 ]);
  Store.backtrack store;
  check "D-0124: the backtrack really emptied the trail" (Store.trail_length store = 0);
  check "D-0124: unwound below the pruning, the reason refuses to materialise (I-X6)"
    (refused_as_ix6 (fun () -> Reason.facts e.Store.reason));
  (* Re-push a DIFFERENT history at the same positions: y >= 2 by row 902 at position 0,
     where y >= 1 by 901 used to be. A reader trusting positions alone would now answer
     y >= 2 -- a wrong reason, silently -- and this is what the physical witness catches. *)
  Store.new_level store;
  ignore
    (Store.set_lo store (var 1) 2
       (Reason.because ~concludes:None Reason.none (Explanation.model_row 902)));
  check "D-0124: the same positions are occupied again" (Store.trail_length store = 1);
  check "D-0124: re-pushed under it, the reason still refuses rather than answer y >= 2"
    (refused_as_ix6 (fun () -> Reason.facts e.Store.reason));
  (* The CLOSURE is asked, not [Explanation.force]: under BAGUETTE_DEBUG
     [Store.check_agreement] forces the justification AT THE PUSH (its reverse arm reads the
     derivation's top-level weakenings), so [force] answers from the memo -- the derivation
     rendered while the history was live, which is the right one and reads nothing -- and
     this check failed under BAGUETTE_DEBUG=1 only (D-0214 section 5). [reforce] runs the
     closure itself, as [Justify]'s release check does, so the check tests what it names in
     both modes. *)
  check "D-0124: and so does the justification, which reads the same history"
    (refused_as_ix6 (fun () ->
         match ex with Explanation.Deferred th -> Explanation.reforce th | e -> e))

(* A row with no other term has an EMPTY deferred reason, and [Reason.is_empty] must say
   so without materialising: conflict analysis asks it per node (lib/core/analysis.ml's
   [root]), and a wrong [empty] would make a Linear pruning look like a decision. *)
let test_d0124_empty_deferred_reason () =
  let store = mk_store [ ("x", 0, 5) ] in
  let prop = Linear.make store [ (2, var 0) ] 7 ~row_id:1 in
  (match Linear.propagate prop store with
  | Propagator.Conflict _ -> failwith "D-0124 empty: expected a pruning"
  | Propagator.Fixpoint -> ());
  let e = Store.trail_entry store (Store.trail_length store - 1) in
  check "D-0124 empty: x <= 3 was pushed" (Domain.hi (Store.get store (var 0)) = 3);
  check "D-0124 empty: the deferred reason knows it is empty"
    (Reason.is_empty e.Store.reason && Reason.facts e.Store.reason = []);
  (* And a one-term row with a ZERO coefficient beside it: still no other term. *)
  let store = mk_store [ ("x", 0, 5); ("z", 0, 5) ] in
  let prop = Linear.make store [ (2, var 0); (0, var 1) ] 7 ~row_id:1 in
  ignore (Linear.propagate prop store);
  let e = Store.trail_entry store (Store.trail_length store - 1) in
  check "D-0124 empty: a zero-coefficient term is not an other term"
    (Reason.is_empty e.Store.reason && Reason.facts e.Store.reason = [])

(* ------------------------------ D-0026: one pruning, two halves that agree (M2-T8)

   The reference propagator's reason and justification used to be two calls
   ([facts_of_snaps snaps] and [explain_of_snaps _ snaps _]) that happened to be given
   the same list, kept honest by a comment. They are one call now. What can still go
   wrong is what that one function computes, so this checks the three things the comment
   used to promise and no earlier test asserts:

     1. the reason's SCOPE is exactly the row's other terms -- not the pruned variable,
        not a term that is absent from the row;
     2. each fact is the bound relevant to that term's SIGN (D-0013's case split), at the
        value the bound had when the pruning was made;
     3. the two halves agree in the sense [Store.For_tests.agreement_holds] means.

   Scene: 2*x + 3*y - 2*w <= 4 over 0..5, with y's lower bound and w's upper bound each
   already moved by an earlier (placeholder) propagator, so that the row has one derived
   lower bound, one derived upper bound and one term left at its declared bound. That mix
   is what makes (1) and (2) separable: a reason built over the wrong bound direction, or
   over the wrong variable, changes the answer here and nowhere else in this file. *)
let test_d0026_linear_pairing () =
  let store = mk_store [ ("x", 0, 5); ("y", 0, 5); ("w", 0, 5); ("q", 0, 5) ] in
  let prop = Linear.make store [ (2, var 0); (3, var 1); (-2, var 2) ] 4 ~row_id:1 in
  (* y >= 2 and w <= 3, each by "some earlier propagator". [q] is in the store and NOT
     in the row: a reason that leaked the whole store's bounds rather than the row's
     scope would name it. *)
  ignore (Store.set_lo store (var 1) 2 placeholder_pruning);
  ignore (Store.set_hi store (var 2) 3 placeholder_pruning);
  let before = Store.trail_length store in
  (match Linear.propagate prop store with
  | Propagator.Conflict _ ->
      check "D-0026 linear: expected a pruning, not a conflict" false
  | Propagator.Fixpoint -> ());
  let pushed =
    List.filter
      (fun (e : Store.entry) -> Var.equal e.Store.var (var 0))
      (List.filteri
         (fun i _ -> i < Store.trail_length store - before)
         (Store.For_tests.trail_entries store))
  in
  match pushed with
  | [] -> check "D-0026 linear: x was pushed" false
  | e :: _ ->
      (* slack = 4 - (2*0 + 3*2 + (-2)*3) = 4, so max(2x) = 0 + 4 and x <= 2. Asserted
         rather than assumed: this is only a test of the reason if the pruning happened,
         and x's entry is the FIRST push of the pass, so its snapshot still sees y and w
         where the setup left them. *)
      check "D-0026 linear: the pruning under test landed"
        (Domain.hi (Store.get store (var 0)) = 2);
      (* (1) The scope is the other two terms, in term order, and nothing else. *)
      check "D-0026 linear: the reason's scope is exactly the row's OTHER terms"
        (Reason.owners e.Store.reason = [ "y"; "w" ]);
      (* (2) y has a positive coefficient so its LOWER bound is read; w has a negative
         one so its UPPER bound is. Swapping the case split (break 1 in the hand-back)
         gives [y <= 2; w >= 3] here. *)
      check "D-0026 linear: each fact is the bound its term's SIGN reads, at its value"
        (Reason.lits e.Store.reason = [ Lit.ge "y" 2; Lit.le "w" 3 ]);
      (* (3) And the two halves are about the same pruning. *)
      check "D-0026 linear: the reason and the justification agree"
        (Store.For_tests.agreement_holds store
           (Reason.because ~concludes:None (Reason.facts e.Store.reason)
              (Store.explanation store e)))

(* The same row with every other term left at its declared bound: the reason's scope is
   still the other terms -- the propagator DID read them -- but not one of the facts
   materialises, because at a declared bound the order encoding states the constant true.
   This is the pair of properties that used to be one constructor each ([Snap_weaken]
   contributing no literal) and is now one value with two projections; a [lits] that
   forgot to drop would put a nonexistent literal in every trace line, and an [owners]
   that dropped with it would leave M2-T3 unable to see the variable at all. *)
let test_d0026_all_declared () =
  let store = mk_store [ ("x", 0, 5); ("y", 0, 5) ] in
  let prop = Linear.make store [ (2, var 0); (3, var 1) ] 6 ~row_id:1 in
  let before = Store.trail_length store in
  (match Linear.propagate prop store with
  | Propagator.Conflict _ -> check "D-0026 declared: expected a pruning" false
  | Propagator.Fixpoint -> ());
  match
    List.filteri
      (fun i _ -> i < Store.trail_length store - before)
      (Store.For_tests.trail_entries store)
  with
  | [] -> check "D-0026 declared: something was pushed" false
  | e :: _ ->
      check "D-0026 declared: the scope still names the term that was read"
        (Reason.owners e.Store.reason <> []);
      check "D-0026 declared: but no fact materialises, so the tail is empty"
        (Reason.lits e.Store.reason = []);
      check "D-0026 declared: and the halves still agree"
        (Store.For_tests.agreement_holds store
           (Reason.because ~concludes:None (Reason.facts e.Store.reason)
              (Store.explanation store e)))

(* M6-T8 / D-0091: the four BAGUETTE_DEBUG fatals, on the real propagator.

   test/models/element_moved_unsat.fzn's source (the smallest of the four models; the other
   three die at the same call -- [Element.no_position_conflict] out of [filter_index]). Its
   root fixpoint ends in a no-position conflict whose reason is [Reason.none], deliberately
   (element.ml says why: the counting argument is not RUP, so no conflict line may be
   written), and whose derivation cancels c's moved upper bound with a top-level
   [Defining]. The predicate is asserted directly on the conflict, so BAGUETTE_DEBUG is not
   the only thing that can see the answer; and the scene is shown to EXERCISE the arm --
   the Defining is there, and its variable is one the empty reason does not name -- or a
   pass here would say nothing. One level deeper element builds no Defining (D-0064's
   level rule, test_compile.ml's scene B), and the pair agrees there too. *)
let element_moved_src =
  "var 1..2: i;\n\
   var 1..2: j;\n\
   var 0..9: c;\n\
   constraint array_int_element(i, [1, 2], c);\n\
   constraint array_int_element(j, [3, 4], c);\n\
   solve satisfy;\n"

let element_moved_conflict ~deeper =
  let t = compile_src element_moved_src in
  let path = Filename.temp_file "baguette_m6t8" ".pbp" in
  let oc = open_out path in
  Encoding.start_proof t.Compile.encoding (Writer.create oc);
  if deeper then Store.new_level t.Compile.store;
  let r = Engine.propagate t.Compile.engine t.Compile.store in
  let out =
    match r with
    | Engine.Conflict c ->
        (* Forced here, while the writer is open: the derivation names start_proof's ids. *)
        ignore (Explanation.force c.Store.c_why);
        Some (t.Compile.store, c)
    | Engine.Fixpoint -> None
  in
  close_out oc;
  (try Sys.remove path with _ -> ());
  out

let test_d0091_element_root_defining () =
  match element_moved_conflict ~deeper:false with
  | None -> check "D-0091 element: the root scene is a conflict" false
  | Some (store, c) -> (
      check "D-0091 element: the conflict's reason is empty, as element.ml means it"
        (Reason.is_empty c.Store.c_reason);
      check
        "D-0091 element: the derivation's top level cites Defining on c -- the arm IS \
         exercised (the old reverse arm required the reason to name c)"
        (List.mem "c" (Explanation.For_tests.top_weaken_owners c.Store.c_why));
      check "D-0091 element: and the bound it cites is root-held in the store"
        (Store.For_tests.root_holds store (Lit.le "c" 2));
      check "D-0091 element: the reason and the justification AGREE"
        (Store.For_tests.agreement_holds store
           (Reason.because ~concludes:None (Reason.facts c.Store.c_reason) c.Store.c_why));
      match element_moved_conflict ~deeper:true with
      | None -> check "D-0091 element: the level-1 scene is a conflict too" false
      | Some (store1, c1) ->
          check "D-0091 element: one level deeper, no Defining is built"
            (not (List.mem "c" (Explanation.For_tests.top_weaken_owners c1.Store.c_why)));
          check "D-0091 element: and the pair agrees there as well"
            (Store.For_tests.agreement_holds store1
               (Reason.because ~concludes:None
                  (Reason.facts c1.Store.c_reason)
                  c1.Store.c_why)))

(* M20-pernode-T2 / D-0214: an element pruning records a FRAME and builds its reason and its
   derivation when asked. The scene makes the reason carry a hole's PUNCHER's facts: the
   decision k = 2 lets [int_ne(i, k)] punch the interior hole i <> 2, so position 2 (value 5)
   dies and the result's pushes rest on that hole, whose remover the frame's history must
   find. Built twice: materialised straight after the level-1 fixpoint, and after a
   level-2 decision (c >= 7) has moved c's and i's bounds, which a reader of the live store
   would now report. Both halves must read the same; then, unwound below the pruning, the
   reason must refuse (I-X6), as D-0124's [Linear] scene does. *)
let element_lazy_src =
  "var 1..4: i;\n\
   var 1..4: k;\n\
   var 0..9: c;\n\
   constraint array_int_element(i, [2, 5, 7, 9], c);\n\
   constraint int_ne(i, k);\n\
   solve satisfy;\n"

let element_lazy_scene ~move_after =
  let t = compile_src element_lazy_src in
  sink_proof t.Compile.encoding;
  let st = t.Compile.store and eng = t.Compile.engine in
  let v n = Option.get (Store.var_named st n) in
  let dec lit = Reason.because ~concludes:None Reason.none (Explanation.decision lit) in
  let fixpoint () =
    match Engine.propagate eng st with
    | Engine.Fixpoint -> ()
    | Engine.Conflict _ -> failwith "D-0214: the scene has no conflict"
  in
  fixpoint ();
  Store.new_level st;
  ignore (Store.set_hi st (v "k") 2 (dec (Lit.le "k" 2)));
  ignore (Store.set_lo st (v "k") 2 (dec (Lit.ge "k" 2)));
  let from = Store.trail_length st in
  fixpoint ();
  let entries =
    List.filter_map
      (fun i ->
        let e = Store.trail_entry st i in
        match e.Store.reason with
        | Reason.Later _ -> Some e
        | Reason.Facts _ | Reason.Rebuilt _ -> None)
      (List.init (Store.trail_length st - from) (fun i -> from + i))
  in
  let level1 = Store.trail_length st in
  if move_after then (
    Store.new_level st;
    ignore (Store.set_lo st (v "c") 7 (dec (Lit.ge "c" 7)));
    fixpoint ());
  let read =
    List.map
      (fun e -> (Reason.to_string e.Store.reason, render_deep (Store.explanation st e)))
      entries
  in
  (st, entries, read, level1)

let test_d0214_element_reason_on_demand () =
  let st0, entries, read0, _ = element_lazy_scene ~move_after:false in
  let st1, _, read1, level1 = element_lazy_scene ~move_after:true in
  check "D-0214: the element's level-1 prunings store their reasons deferred"
    (entries <> []);
  check "D-0214: i <> 2 was punched under the decision, by int_ne"
    (not (Domain.mem (Store.get st0 (Option.get (Store.var_named st0 "i"))) 2));
  check "D-0214: a reason carries the hole's puncher's facts (k), read from the history"
    (List.exists (fun (r, _) -> string_contains "k" r) read0);
  check "D-0214: the level-2 decision really moved c after the prunings"
    (Domain.lo (Store.get st1 (Option.get (Store.var_named st1 "c"))) >= 7
    && Store.trail_length st1 > level1);
  check "D-0214: reasons and derivations materialised later are the ones read at once"
    (read0 = read1);
  Store.backtrack st0;
  check "D-0214: unwound below the prunings, every deferred reason refuses (I-X6)"
    (List.for_all
       (fun e ->
         match Reason.facts e.Store.reason with
         | exception Invalid_argument m -> string_contains "I-X6" m
         | exception _ -> false
         | _ -> false)
       entries)

(* D-0268 (M18-coverage-T9): element removes its result's unsupported interior values as
   ONE trail entry, with one reason and a derivation per value. At the root the result
   loses 3, 4, 7 and 8 (the array carries 2, 5, 6, 9). Under k = 2 and m = 3 the two
   int_ne punch i <> 2 and i <> 3, so positions 2 and 3 (values 5 and 6) die and the next
   pass removes 5 and 6 together. The derivation of 6 must read 5 as a hole already (the
   frame of a per-value removal did, D-0268's [pending] record) and cite 5's own
   derivation for dead position 2, where 5's must not cite 6's; and each value's
   derivation is the same object every time it is asked. *)
let test_d0268_element_one_entry () =
  let t =
    compile_src
      "var 1..4: i;\n\
       var 1..4: k;\n\
       var 1..4: m;\n\
       var 0..9: c;\n\
       constraint array_int_element(i, [2, 5, 6, 9], c);\n\
       constraint int_ne(i, k);\n\
       constraint int_ne(i, m);\n\
       solve satisfy;\n"
  in
  sink_proof t.Compile.encoding;
  let st = t.Compile.store and eng = t.Compile.engine in
  let v n = Option.get (Store.var_named st n) in
  let dec lit = Reason.because ~concludes:None Reason.none (Explanation.decision lit) in
  let fixpoint () =
    match Engine.propagate eng st with
    | Engine.Fixpoint -> ()
    | Engine.Conflict _ -> failwith "D-0268: the scene has no conflict"
  in
  let holes_of_c from =
    List.filter_map
      (fun i ->
        let e = Store.trail_entry st i in
        if Baguette_core.Var.equal e.Store.var (v "c") then
          match Domain.classify ~old:e.Store.old ~now:e.Store.now with
          | Domain.Holes vs -> Some (e, vs)
          | _ -> None
        else None)
      (List.init (Store.trail_length st - from) (fun i -> from + i))
  in
  fixpoint ();
  check "D-0268: at the root, the result's four unsupported values go in ONE entry"
    (match holes_of_c 0 with [ (_, [ 3; 4; 7; 8 ]) ] -> true | _ -> false);
  Store.new_level st;
  List.iter
    (fun (n, x) ->
      ignore (Store.set_hi st (v n) x (dec (Lit.le n x)));
      ignore (Store.set_lo st (v n) x (dec (Lit.ge n x))))
    [ ("k", 2); ("m", 3) ];
  let from = Store.trail_length st in
  fixpoint ();
  match holes_of_c from with
  | [ (e, [ 5; 6 ]) ] ->
      let r w = render_deep (Store.removal_explanation st e w) in
      check "D-0268: under the decisions, 5 and 6 go in ONE entry" true;
      check "D-0268: each value's derivation is memoised"
        (Store.removal_explanation st e 6 == Store.removal_explanation st e 6);
      check "D-0268: the derivations differ per value" (r 5 <> r 6);
      check "D-0268: 6's derivation cites 5's, as the per-value frame read it"
        (string_contains (r 5) (r 6));
      check "D-0268: 5's derivation does not cite 6's, 6 came after it"
        (not (string_contains (r 6) (r 5)))
  | l ->
      check
        (Printf.sprintf
           "D-0268: under the decisions, 5 and 6 go in ONE entry (got %d entries)"
           (List.length l))
        false

(* D-0268: table removes each run of values no tuple carries as ONE store change, on an
   empty reason. test/models/table_gap_sat.fzn's scene: x over 0..20, the column
   {0, 7, 12, 20}, y <> 1 killing the tuples of 0 and 12. Seventeen values are carried by
   no tuple; they took seventeen entries and now take at most two (one run, or two if the
   dead tuple's 12 comes between them), with 0 and 12 one entry each. *)
let test_d0268_table_runs () =
  let t =
    compile_src
      "var 0..20: x;\n\
       var 1..3: y;\n\
       var bool: s1;\n\
       var bool: s2;\n\
       var bool: s3;\n\
       var bool: s4;\n\
       constraint baguette_table([x, y], [0, 1, 7, 2, 12, 1, 20, 3], [s1, s2, s3, s4]);\n\
       constraint int_ne(y, 1);\n\
       solve satisfy;\n"
  in
  sink_proof t.Compile.encoding;
  let st = t.Compile.store and eng = t.Compile.engine in
  let x = Option.get (Store.var_named st "x") in
  (match Engine.propagate eng st with
  | Engine.Fixpoint -> ()
  | Engine.Conflict _ -> failwith "D-0268: the table scene has no conflict");
  let on_x =
    List.filter
      (fun e -> Baguette_core.Var.equal e.Store.var x)
      (List.init (Store.trail_length st) (Store.trail_entry st))
  in
  let uncarried =
    List.filter (fun v -> not (List.mem v [ 0; 7; 12; 20 ])) (List.init 19 succ)
  in
  let runs =
    List.filter_map
      (fun e ->
        match Domain.classify ~old:e.Store.old ~now:e.Store.now with
        | Domain.Holes vs when List.length vs > 1 -> Some vs
        | _ -> None)
      on_x
  in
  check "D-0268: x ends on {7, 20}" (Domain.to_list (Store.get st x) = [ 7; 20 ]);
  check
    (Printf.sprintf
       "D-0268: the 17 uncarried values go in at most two entries (%d entries on x)"
       (List.length on_x))
    (List.length runs <= 2
    && List.sort compare (List.concat runs) = uncarried
    && List.length on_x <= 4)

(* M11-complexity-T8 / D-0155: [Element.add_facts] replaced a quadratic [List.mem] /
   [@] fold with a hashed accumulator, and the list it returns is the order of a trace
   line's tail, which the proof diff compares byte for byte. So the new function is held to
   the OLD fold as an oracle, element for element, on random lists drawn from a small
   alphabet (so duplicates are frequent): both constructors, a shared name, values and
   declared bounds that collide, and seeds that hold duplicates of their own, which the old
   fold kept and the new one must keep too. *)
let test_d0155_element_add_facts_oracle () =
  let old_add_facts acc fs =
    List.fold_left (fun acc f -> if List.mem f acc then acc else acc @ [ f ]) acc fs
  in
  let rnd = Random.State.make [| 155 |] in
  let fact () =
    let name = if Random.State.bool rnd then "X_INTRODUCED_7_" else "y" in
    let value = Random.State.int rnd 3 and decl = Random.State.int rnd 2 in
    if Random.State.bool rnd then Reason.at_least ~name ~decl value
    else Reason.at_most ~name ~decl value
  in
  let list () = List.init (Random.State.int rnd 12) (fun _ -> fact ()) in
  let agree = ref true and seed_dups = ref 0 in
  for _ = 1 to 2000 do
    let seed = list () and fs = list () in
    if List.length (List.sort_uniq compare seed) < List.length seed then incr seed_dups;
    if Baguette_core.Element.add_facts seed fs <> old_add_facts seed fs then
      agree := false
  done;
  check "D-0155: Element.add_facts equals the old quadratic fold on 2000 random lists"
    !agree;
  check "D-0155: and the draw did exercise seeds holding duplicates" (!seed_dups > 100)

(* ---------------------------------------------------------------------------
   M2-L0 / D-0043, test (c): the conclusion tracks the split lib/core/trace.ml
   already draws.

   D-0043's conclusion is OPTIONAL, and the roadmap asks that the [None] be shown to be
   principled rather than a coverage gap: "assert it tracks [Trace.claims]' existing
   line-or-no-line split". This is that assertion, against the real propagators and the
   real [Trace], on one trail:

     - a DECISION is a level start, which is exactly the entry [Trace.emit] skips, and it
       concludes nothing (D-0037: it is an assumption). Note what is NOT claimed here --
       [Trace.claims] on a decision entry would happily produce a clause; the skip is
       [Trace.emit]'s, on [is_level_start]. The conclusion is the sharper record of the
       two, and that is the point;
     - a PRUNING that moved a bound concludes it, and the conclusion's literal is
       *identical* to the single literal [Trace.claims] writes for the same entry. Two
       independent renderings of "what this pruning established" agreeing on the nose;
     - a REMOVAL at a bound settles that bound and concludes it, again the same literal;
     - a REMOVAL of an interior value concludes nothing, and [Trace.claims] shows why:
       its claim is a TWO-literal disequality clause, which is not a bound fact in any
       direction (reason.ml's header says so; making it [Some] needs a new constructor
       and its own decision record);
     - a CONFLICT has no trail entry at all -- nothing to carry a conclusion on -- and
       [Store.conflict]'s record has no conclusion field for one to sit in. The check
       below is the observable half: the conflicting propagation left the trail alone.
   --------------------------------------------------------------------------- *)
let test_conclusion_partition () =
  (* x + y <= 4 over [0, 5]^2, with y >= 3 decided at its own level. *)
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:5;
  Encoding.declare_int e "y" ~lo:0 ~hi:5;
  let row = Encoding.add_int_lin_le e [ (1, "x"); (1, "y") ] 4 in
  let store = mk_store [ ("x", 0, 5); ("y", 0, 5) ] in
  let prop = Linear.make ~row_id:row store [ (1, var 0); (1, var 1) ] 4 in
  Store.new_level store;
  let d_index = Store.trail_length store in
  (match
     Store.set_lo store (var 1) 3
       (Reason.because ~concludes:None Reason.none (Explanation.decision (Lit.ge "y" 3)))
   with
  | Store.Changed -> ()
  | _ -> failwith "D-0043 (c): the decision did not move y's bound");
  let p_index = Store.trail_length store in
  (match Linear.propagate prop store with
  | Propagator.Conflict _ -> failwith "D-0043 (c): the propagation conflicted"
  | Propagator.Fixpoint -> ());
  check "D-0043 (c): the propagation under test actually pruned"
    (Store.trail_length store > p_index);
  let decision = Store.trail_entry store d_index in
  let pruning = Store.trail_entry store p_index in
  check "D-0043 (c): the decision is the level start -- the entry Trace.emit skips"
    (Store.is_level_start store d_index);
  check "D-0043 (c): and it concludes NOTHING (D-0037: an assumption, not a derivation)"
    (Option.is_none decision.Store.concludes);
  check "D-0043 (c): the pruning is not a level start, so Trace writes its line"
    (not (Store.is_level_start store p_index));
  (* The agreement, stated as one equality: the conclusion's literal IS the claim. *)
  let same_as_claim (entry : Store.entry) name what =
    match (entry.Store.concludes, Trace.claims e entry name) with
    | Some f, [ [ l ] ] ->
        check
          (Printf.sprintf
             "D-0043 (c): %s concludes exactly the literal Trace.claims writes for it"
             what)
          (Reason.lit_of_fact f = Some l)
    | c, claims ->
        incr failures;
        Printf.printf
          "FAIL D-0043 (c): %s -- conclusion %s against %d trace claim(s) of sizes [%s]\n"
          what
          (match c with None -> "-" | Some f -> Reason.fact_to_string f)
          (List.length claims)
          (String.concat ";" (List.map (fun c -> string_of_int (List.length c)) claims))
  in
  same_as_claim pruning "x" "an int_lin_le bound pruning";
  (* A conflict: the same row, both variables pushed past what it allows. No entry is
     pushed, so there is nothing for a conclusion to ride on. *)
  let store2 = mk_store [ ("x", 0, 5); ("y", 0, 5) ] in
  let prop2 = Linear.make ~row_id:row store2 [ (1, var 0); (1, var 1) ] 4 in
  ignore (Store.set_lo store2 (var 0) 3 placeholder_pruning);
  ignore (Store.set_lo store2 (var 1) 3 placeholder_pruning);
  let before = Store.trail_length store2 in
  (match Linear.propagate prop2 store2 with
  | Propagator.Conflict _ ->
      check
        "D-0043 (c): a conflict pushes no trail entry, so it carries no conclusion -- \
         [Store.conflict]'s record has no field for one"
        (Store.trail_length store2 = before)
  | Propagator.Fixpoint -> failwith "D-0043 (c): the conflict scene did not conflict");
  (* int_ne, both shapes. `a <> b` with b fixed: at a's lower bound it settles and
     concludes, in a's interior it punches a hole and concludes nothing. *)
  let ne_scene ~b_value =
    let e = Encoding.create () in
    Encoding.declare_int e "a" ~lo:0 ~hi:4;
    Encoding.declare_int e "b" ~lo:0 ~hi:4;
    let store = mk_store [ ("a", 0, 4); ("b", 0, 4) ] in
    let prop = Ne.make store [ (1, var 0); (-1, var 1) ] 0 in
    ignore (Store.fix store (var 1) b_value placeholder_pruning);
    let before = Store.trail_length store in
    (match Ne.propagate prop store with
    | Propagator.Conflict _ -> failwith "D-0043 (c): the int_ne scene conflicted"
    | Propagator.Fixpoint -> ());
    if Store.trail_length store <= before then
      failwith "D-0043 (c): the int_ne scene removed nothing";
    (e, Store.trail_entry store before)
  in
  let e_bound, at_bound = ne_scene ~b_value:0 in
  let same_as_claim_in e (entry : Store.entry) name what =
    match (entry.Store.concludes, Trace.claims e entry name) with
    | Some f, [ [ l ] ] ->
        check
          (Printf.sprintf
             "D-0043 (c): %s concludes exactly the literal Trace.claims writes for it"
             what)
          (Reason.lit_of_fact f = Some l)
    | _ ->
        incr failures;
        Printf.printf "FAIL D-0043 (c): %s -- conclusion and claim do not line up\n" what
  in
  same_as_claim_in e_bound at_bound "a"
    "an int_ne removal AT a bound (it settles that bound)";
  let e_hole, interior = ne_scene ~b_value:2 in
  check
    "D-0043 (c): an int_ne removal in the INTERIOR concludes nothing -- its claim is a \
     disequality, not a bound"
    (Option.is_none interior.Store.concludes);
  check
    "D-0043 (c): and Trace.claims is why -- the hole's claim is a TWO-literal clause, \
     which no Reason.fact can spell"
    (match Trace.claims e_hole interior "a" with [ [ _; _ ] ] -> true | _ -> false)

(* ------------------------------------------------------------------------------
   M3-T2 / M3-T4: the reification dispatcher, case by case

   White-box, over a hand-built store, because the point of these checks is WHICH of
   the dispatcher's five cases ran -- a model test can only see the answer. The row
   ids are made up and said to be so (the M1-T31 rule): nothing here forces an
   explanation, so no [Model_row] is ever rendered; the model tests in test/models/
   are where the pol and the rup meet veripb.

   Layout throughout: x = var 0, y = var 1, b = var 2.
   ------------------------------------------------------------------------------ *)

let reif_le_of store =
  (* b <-> (x - y <= 0) over x, y in [0, 4]: span is (-4, 4), so K = 4 - 0 = 4 and
     K' = 0 + 1 - (-4) = 5. *)
  Reif_lin_le.make ~fwd_id:9901 ~bwd_id:9902 ~k_fwd:4 ~k_bwd:5 store
    [ (1, var 0); (-1, var 1) ]
    0 ~reifier:(var 2)

let le_store () = mk_store [ ("x", 0, 4); ("y", 0, 4); ("b", 0, 1) ]
let dom store i = Store.get store (var i)

(* Narrow a variable to [lo, hi] as if an earlier propagator had done it, on the
   file's standard placeholder reason. *)
let seed store i lo hi =
  ignore (Store.set_lo store (var i) lo placeholder_pruning);
  ignore (Store.set_hi store (var i) hi placeholder_pruning)

let test_reif_dispatch_cases () =
  (* Case 1, enforce-hold: b true, so the FWD row is the condition and x <= y. *)
  let st = le_store () in
  let p = reif_le_of st in
  seed st 2 1 1;
  seed st 1 0 1;
  (match Reif_lin_le.propagate p st with
  | Propagator.Fixpoint ->
      check "reif dispatch case 1: b true enforces the condition (x <= 1)"
        (Domain.hi (dom st 0) = 1)
  | Propagator.Conflict _ -> check "reif dispatch case 1: unexpected conflict" false);
  (* I-P3 at the interface: a second call on unchanged domains changes nothing. *)
  let snap = Store.For_tests.snapshot st in
  (match Reif_lin_le.propagate p st with
  | Propagator.Fixpoint ->
      check "reif dispatch case 1: idempotent at the interface (I-P3)"
        (Store.For_tests.same_domains st snap)
  | Propagator.Conflict _ -> check "reif dispatch case 1: idempotence conflict" false);

  (* Case 2, enforce-not-hold: b false, so the BWD row is x - y >= 1. *)
  let st = le_store () in
  let p = reif_le_of st in
  seed st 2 0 0;
  seed st 1 3 4;
  (match Reif_lin_le.propagate p st with
  | Propagator.Fixpoint ->
      check "reif dispatch case 2: b false enforces the negation (x >= 4)"
        (Domain.lo (dom st 0) = 4)
  | Propagator.Conflict _ -> check "reif dispatch case 2: unexpected conflict" false);

  (* Case 3, entailment: the domains entail x <= y, so b is pushed TRUE. Nothing in
     the model fixes b; this is BWD's own bound push on the reifier's term. *)
  let st = le_store () in
  let p = reif_le_of st in
  seed st 0 0 1;
  seed st 1 2 4;
  (match Reif_lin_le.propagate p st with
  | Propagator.Fixpoint ->
      check "reif dispatch case 3: an entailed condition fixes the reifier true"
        (Domain.value (dom st 2) = Some 1)
  | Propagator.Conflict _ -> check "reif dispatch case 3: unexpected conflict" false);

  (* Case 4, dis-entailment: the domains refute x <= y, so b is pushed FALSE. *)
  let st = le_store () in
  let p = reif_le_of st in
  seed st 0 3 4;
  seed st 1 0 1;
  (match Reif_lin_le.propagate p st with
  | Propagator.Fixpoint ->
      check "reif dispatch case 4: a refuted condition fixes the reifier false"
        (Domain.value (dom st 2) = Some 0)
  | Propagator.Conflict _ -> check "reif dispatch case 4: unexpected conflict" false);

  (* Case 5: neither decided. NOTHING moves -- and in particular the reified rows must
     not prune a condition variable while the reifier is open, which is the property
     the big-M constants being the smallest that work is there to buy. *)
  let st = le_store () in
  let p = reif_le_of st in
  let snap = Store.For_tests.snapshot st in
  (match Reif_lin_le.propagate p st with
  | Propagator.Fixpoint ->
      check "reif dispatch case 5: an undecided reifier prunes nothing"
        (Store.For_tests.same_domains st snap)
  | Propagator.Conflict _ -> check "reif dispatch case 5: unexpected conflict" false);

  (* Checking (SPEC 3.2): every variable fixed, the equivalence violated, conflict. *)
  let st = le_store () in
  let p = reif_le_of st in
  seed st 0 3 3;
  seed st 1 1 1;
  seed st 2 1 1;
  match Reif_lin_le.propagate p st with
  | Propagator.Conflict _ ->
      check "reif dispatch: checking -- b true with x > y is a conflict" true
  | Propagator.Fixpoint ->
      check "reif dispatch: checking -- b true with x > y is a conflict" false

let eq_store () = mk_store [ ("x", 0, 2); ("y", 0, 2); ("b", 0, 1) ]

let reif_eq_of ?(positive = true) store =
  (* b <-> (x - y = 0) over [0, 2]^2: span (-2, 2), so k_le = 2 and k_ge = 2. *)
  Reif_lin_eq.make ~le_id:9903 ~ge_id:9904 ~k_le:2 ~k_ge:2 ~positive store
    [ (1, var 0); (-1, var 1) ]
    0 ~reifier:(var 2)

let test_reif_eq_cases () =
  (* enforce-hold: b true, so both rows are in force and x = y at bounds. *)
  let st = eq_store () in
  let p = reif_eq_of st in
  seed st 2 1 1;
  seed st 1 1 1;
  (match Reif_lin_eq.propagate p st with
  | Propagator.Fixpoint ->
      check "reif eq: b true enforces x = y"
        (Domain.lo (dom st 0) = 1 && Domain.hi (dom st 0) = 1)
  | Propagator.Conflict _ -> check "reif eq: b true, unexpected conflict" false);

  (* enforce-not-hold: b false and y fixed, so the value pass REMOVES y's value from x.
     This is the piece that makes the declared level VALUE and not BOUNDS. *)
  let st = eq_store () in
  let p = reif_eq_of st in
  seed st 2 0 0;
  seed st 1 1 1;
  (match Reif_lin_eq.propagate p st with
  | Propagator.Fixpoint ->
      check "reif eq: b false removes the forbidden value, punching a hole"
        (not (Domain.mem (dom st 0) 1))
  | Propagator.Conflict _ -> check "reif eq: b false, unexpected conflict" false);

  (* entailment, the direction D-0053 said would need `p /\ q`: every term fixed and
     the sum on the mark, so the reifier is pushed true on a nogood. *)
  let st = eq_store () in
  let p = reif_eq_of st in
  seed st 0 1 1;
  seed st 1 1 1;
  (match Reif_lin_eq.propagate p st with
  | Propagator.Fixpoint ->
      check "reif eq: a fixed, satisfied equality fixes the reifier true"
        (Domain.value (dom st 2) = Some 1)
  | Propagator.Conflict _ -> check "reif eq: entailment, unexpected conflict" false);

  (* dis-entailment from the bounds, which the LE row does on its own. *)
  let st = eq_store () in
  let p = reif_eq_of st in
  seed st 0 2 2;
  seed st 1 0 0;
  (match Reif_lin_eq.propagate p st with
  | Propagator.Fixpoint ->
      check "reif eq: bounds that refute the equality fix the reifier false"
        (Domain.value (dom st 2) = Some 0)
  | Propagator.Conflict _ -> check "reif eq: dis-entailment, unexpected conflict" false);

  (* The polarity flip is the WHOLE of int_ne_reif: same author, same three pieces,
     [~positive:false]. The same fixed, satisfied equality now fixes the reifier
     FALSE, because here the reifier means "x <> y". *)
  let st = eq_store () in
  let p = reif_eq_of ~positive:false st in
  seed st 0 1 1;
  seed st 1 1 1;
  (match Reif_lin_eq.propagate p st with
  | Propagator.Fixpoint ->
      check "reif ne: the inverted literal is fixed false by the same entailment"
        (Domain.value (dom st 2) = Some 0)
  | Propagator.Conflict _ -> check "reif ne: entailment, unexpected conflict" false);

  (* Checking, on the disequality side. *)
  let st = eq_store () in
  let p = reif_eq_of ~positive:false st in
  seed st 0 1 1;
  seed st 1 1 1;
  seed st 2 1 1;
  match Reif_lin_eq.propagate p st with
  | Propagator.Conflict _ ->
      check "reif ne: checking -- b true with x = y is a conflict" true
  | Propagator.Fixpoint ->
      check "reif ne: checking -- b true with x = y is a conflict" false

(* The reason half (D-0026 / I-P5): the nogoods [Reif_lin_eq] builds must NAME the
   reifier. Without that literal the clause claims the disequality unconditionally,
   which is the failure [Ne] shipped between M1-T9 and M1-T17 one level up, and which
   no amount of green model tests would show while the reifier happens to be false. *)
let test_reif_eq_names_its_reifier () =
  let st = eq_store () in
  let p = reif_eq_of st in
  seed st 2 0 0;
  seed st 1 1 1;
  ignore (Reif_lin_eq.propagate p st);
  let named =
    List.exists
      (fun e ->
        let why = Store.explanation st e in
        List.exists
          (fun (l : Lit.t) -> String.equal (Lit.owner l.Lit.v) "b")
          (Explanation.For_tests.lits why))
      (Store.For_tests.trail_entries st)
  in
  check "reif eq: every nogood names the reifier's own literal" named

(* ------------------------------------------------------------------------------
   M3-T2: the equality author's justification, past the checker

   [Reif_lin_eq]'s enforce-not-hold and entailment pieces do NOT justify with a pol
   over a cited row: their explanation is an [Explanation.Clause], a nogood that is rup
   against the guarded A/B pair. Measured, and the reason these lanes exist: NO model in
   test/models/ renders one. Every reified conflict in the suite rests on a clause, so
   [Search] closes it the D-0022 way with `rup >= 1` and the nogood itself is never
   emitted; the trace lines that do appear are built from the REASON half, which
   test/models/reif_eq_branch_unsat.fzn covers. So the justification half is checked
   here, against veripb, or it is not checked at all.

   The scene holds b and y in the STORE ONLY and not as .opb rows -- the discipline
   [bool_clause_scene] above spells out and the reason its controls are controls: with
   the .opb saying nothing about b, a nogood that has dropped b's literal is no longer
   entailed, and veripb can tell.
   ------------------------------------------------------------------------------ *)

let reif_eq_veripb_scene () =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:0 ~hi:2;
  Encoding.declare_int e "y" ~lo:0 ~hi:2;
  Encoding.declare_bool e "b";
  let { Encoding.le_id; ge_id; k_le; k_ge; _ } =
    Encoding.add_int_lin_eq_reif e [ (1, "x"); (-1, "y") ] 0 ~reifier:"b" ~pos:true
  in
  let store =
    Store.create ~names:[| "x"; "y"; "b" |]
      ~domains:[| Domain.make 0 2; Domain.make 0 2; Domain.make 0 1 |]
  in
  let prop =
    Reif_lin_eq.make ~le_id ~ge_id ~k_le ~k_ge ~positive:true store
      [ (1, var 0); (-1, var 1) ]
      0 ~reifier:(var 2)
  in
  (* b := false and y := 1, as a decision and an earlier propagator would leave them. *)
  ignore (Store.set_hi store (var 2) 0 placeholder_pruning);
  ignore (Store.set_lo store (var 1) 1 placeholder_pruning);
  ignore (Store.set_hi store (var 1) 1 placeholder_pruning);
  (e, store, prop)

(* x = 0, y = 1, b = false, and the disequality's own auxiliary at 0: a solution of
   every row the four-row encoding posts, which is what `conclusion SAT` re-checks. *)
let reif_eq_sol = [ ("x", 0); ("y", 1); ("b", 0); ("$ne0", 0) ]

let build_reif_eq_nogood dir =
  let e, store, prop = reif_eq_veripb_scene () in
  (match Reif_lin_eq.propagate prop store with
  | Propagator.Conflict _ -> failwith "build_reif_eq_nogood: conflicted"
  | Propagator.Fixpoint -> ());
  let entry = List.hd (Store.For_tests.trail_entries store) in
  let expl = Explanation.force (Store.explanation store entry) in
  write_and_emit dir "reif_eq_nogood" e ~expl ~model_id:0 ~sol:reif_eq_sol

(* The control that matters, and the break the model suite cannot see: the same nogood
   with the REIFIER'S OWN LITERAL dropped. It claims `x <> y` outright, which is false
   of this model at b = 1, so it is not rup -- and that is the one thing separating a
   reified disequality from an unreified one. *)
let build_reif_eq_nogood_unreified dir =
  let e, _, _ = reif_eq_veripb_scene () in
  let lits v =
    Encoding.ne_clause_lits ~name:"x" ~decl_lo:0 ~decl_hi:2 v
    @ Encoding.ne_clause_lits ~name:"y" ~decl_lo:0 ~decl_hi:2 v
  in
  write_and_emit dir "reif_eq_unreified" e
    ~expl:(Explanation.clause (lits 1))
    ~model_id:0 ~sol:reif_eq_sol

(* A rejection lane asserts the checker's WORDING, at full strength (CLAUDE.md, and
   M2-T14's four lanes that were green because a malformed artefact was refused on the
   grammar). An exit status cannot tell a judgement from a parse error, and the bare
   phrase "reverse unit propagation" would match any other RUP failure anywhere in the
   proof -- so the whole sentence is what is matched. *)
let run_veripb_rejects_saying ~name ~build ~saying =
  match veripb_path () with
  | None ->
      incr failures;
      Printf.printf
        "FAIL %s: veripb not found -- invariant I-X1 was NOT checked. Install it (see \
         docs/PROOF-FORMAT.md) and re-run; do not treat this as a pass.\n"
        name
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_reif_veripb_neg" "" in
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
      let contains hay needle =
        let n = String.length needle and h = String.length hay in
        let rec go i = i + n <= h && (String.sub hay i n = needle || go (i + 1)) in
        n = 0 || go 0
      in
      check
        (name ^ " (rejected, and on the judgement veripb actually made)")
        (rc <> 0 && contains out saying);
      if rc <> 0 && not (contains out saying) then
        Printf.printf "     wanted: %s\n     got: %s\n" saying out;
      List.iter (fun f -> try Sys.remove f with _ -> ()) [ opb; pbp; log ];
      try Sys.rmdir dir with _ -> ())

(* ====================================================================== M4-T4b

   The arithmetic family: int_times, int_div, int_abs (lib/core/prop/arith.ml).

   Four things are checked here and they are deliberately different questions.

   1. THE ROUNDING (docs/SPEC.md 2.1, D-0033). `x div y` truncates toward zero and the
      remainder takes the dividend's sign. Pinned against a reference built from
      non-negative division only, so that "OCaml's / does what we want" is measured
      rather than assumed -- the same discipline test_interval.ml applies to
      [div_floor]/[div_ceil].

   2. THE DECOMPOSITION, by brute force. For every assignment of a small declared box,
      with the auxiliary Booleans set to what their definitions say, EVERY posted row is
      satisfied if and only if the triple is in the relation. That is both halves at
      once: a lost solution would be a row satisfied by no assignment the relation
      allows, and a kept non-solution would be a row set every assignment satisfies. It
      needs no store, no engine and no proof, which is why it can afford to be
      exhaustive.

   3. THE PROPAGATION, against the true hull. Compile a model, run to a root fixpoint,
      and compare the resulting box with the box brute force says is bounds consistent.
      CONTAINMENT is asserted everywhere (a propagator that pruned outside the hull
      would be unsound); EQUALITY only where lib/core/prop/arith.ml's header claims
      exactness, which is int_abs always, int_times with the sign of x settled, and
      int_div with y fixed. Asserting equality where only soundness is claimed is how a
      test starts lying about a propagator.

   4. THE OVERFLOW (I-X8, D-0029). A cushion whose arithmetic leaves the cap RAISES.

   The veripb lanes for the family are the model tests (test/models/arith_*.fzn) plus
   [test_arith_row_break] below, which breaks one row and watches the checker say so. *)

module Arith = Baguette_core.Arith
module Interval = Baguette_core.Interval

(* A reference truncating division built from NON-NEGATIVE division only: magnitudes
   divide, the sign of the quotient is the product of the signs, and the remainder is
   what is left. Nothing here calls [/] on a negative operand, so it cannot inherit the
   very rounding it is checking. *)
let ref_trunc_div x y =
  let m = abs x / abs y in
  if x < 0 <> (y < 0) then -m else m

let ref_trunc_rem x y = x - (y * ref_trunc_div x y)

let test_arith_rounding () =
  let bad_q = ref [] and bad_r = ref [] and bad_id = ref [] in
  for x = -12 to 12 do
    for y = -12 to 12 do
      if y <> 0 then (
        let q = match Arith.trunc_div x y with Some q -> q | None -> max_int in
        let r = match Arith.trunc_rem x y with Some r -> r | None -> max_int in
        if q <> ref_trunc_div x y then bad_q := (x, y) :: !bad_q;
        if r <> ref_trunc_rem x y then bad_r := (x, y) :: !bad_r;
        (* SPEC 2.1: x = y*q + r with |r| < |y|, and r takes the sign of x. *)
        if x <> (y * q) + r || abs r >= abs y || (r <> 0 && r < 0 <> (x < 0)) then
          bad_id := (x, y) :: !bad_id)
    done
  done;
  check "arith D-0033: div truncates toward zero over every sign combination" (!bad_q = []);
  check "arith D-0033: the remainder takes the dividend's sign" (!bad_r = []);
  check "arith D-0033: x = y*q + r with |r| < |y| holds everywhere" (!bad_id = []);
  (* The four cases the decision record spells out by name. *)
  check "arith D-0033: -7 div 2 = -3, not -4" (Arith.trunc_div (-7) 2 = Some (-3));
  check "arith D-0033: -7 mod 2 = -1, not 1" (Arith.trunc_rem (-7) 2 = Some (-1));
  check "arith D-0033: 7 div -2 = -3" (Arith.trunc_div 7 (-2) = Some (-3));
  check "arith D-0033: -7 div -2 = 3" (Arith.trunc_div (-7) (-2) = Some 3);
  check "arith D-0033: 7 mod -2 = 1 (the dividend's sign, not the divisor's)"
    (Arith.trunc_rem 7 (-2) = Some 1);
  (* Division by zero is relational, not an error: no answer, and no exception. *)
  check "arith D-0033: div by zero has no quotient" (Arith.trunc_div 3 0 = None);
  check "arith D-0033: div by zero has no remainder" (Arith.trunc_rem 3 0 = None);
  check "arith D-0033: (x, 0, q) is in no division relation"
    (not (Arith.is_in_relation ~family:Arith.Div ~args:[ 3; 0; 0 ]));
  check "arith D-0033: 1 div 2 = 0 is a solution (Interval.quotient_filter says empty)"
    (Arith.is_in_relation ~family:Arith.Div ~args:[ 1; 2; 0 ]
    &&
    match Interval.quotient_filter ~y:(Interval.make 2 2) ~z:(Interval.make 1 1) with
    | Interval.Bounds b -> Interval.is_empty b
    | _ -> false)

(* ------------------------------------------------- 2. the rows, by brute force *)

(* One scene: the declared box, the auxiliary layout, and the rows. Variable ids are
   0 = x, 1 = y (or z for int_abs), 2 = z/q, then the auxiliaries in the order
   lib/flatzinc/builder.ml creates them: the sign Boolean first, then the ladder from
   the smallest value up. *)
type scene = {
  s_bound : int array array; (* per variable, [| lo; hi |] *)
  s_sign : Arith.sign;
  s_ge : (int * int) list;
  s_rows : Arith.row list;
}

let sat_row (assign : int array) (r : Arith.row) =
  List.fold_left (fun acc (c, i) -> acc + (c * assign.(i))) 0 r.Arith.r_terms
  <= r.Arith.r_rhs

let build_scene ~xlo ~xhi ~ylo ~yhi ~zlo ~zhi ~family =
  (* int_abs has no case variable, so no ladder: its second slot is z, not y. *)
  let n_ladder = if family = Arith.Abs then 0 else max 0 (yhi - ylo) in
  let straddles = xlo < 0 && xhi >= 0 in
  let sign_idx = if straddles then Some 3 else None in
  let first_ladder = if straddles then 4 else 3 in
  let ge = List.init n_ladder (fun k -> (ylo + 1 + k, first_ladder + k)) in
  let nvars = first_ladder + n_ladder in
  let bnd = Array.make nvars [| 0; 1 |] in
  bnd.(0) <- [| xlo; xhi |];
  bnd.(1) <- [| ylo; yhi |];
  bnd.(2) <- [| zlo; zhi |];
  let bound i = (bnd.(i).(0), bnd.(i).(1)) in
  let sign =
    match sign_idx with
    | Some b -> Arith.Bit b
    | None -> if xlo >= 0 then Arith.Nonneg else Arith.Neg
  in
  let x = Arith.aff_var 0 and y = Arith.Case_var 1 and z = Arith.aff_var 2 in
  let rows =
    match family with
    | Arith.Times -> Arith.times_rows ~bound ~x ~y ~z ~sign ~ge
    | Arith.Div -> Arith.div_rows ~bound ~x ~y ~q:z ~sign ~ge
    | Arith.Abs -> Arith.abs_rows ~bound ~x ~z:(Arith.aff_var 1) ~sign
  in
  { s_bound = bnd; s_sign = sign; s_ge = ge; s_rows = rows }

(* Every assignment of the box, with the auxiliaries set to what their definitions say
   -- which is what the reified rows lib/flatzinc/compile.ml posts alongside force. *)
let enumerate_scene sc ~family ~judge =
  let n = Array.length sc.s_bound in
  let a = Array.make n 0 in
  let xlo, xhi = (sc.s_bound.(0).(0), sc.s_bound.(0).(1)) in
  let ylo, yhi = (sc.s_bound.(1).(0), sc.s_bound.(1).(1)) in
  let zlo, zhi = (sc.s_bound.(2).(0), sc.s_bound.(2).(1)) in
  let mismatch = ref [] in
  let one () =
    (match sc.s_sign with
    | Arith.Bit b -> a.(b) <- (if a.(0) >= 0 then 1 else 0)
    | _ -> ());
    List.iter (fun (v, b) -> a.(b) <- (if a.(1) >= v then 1 else 0)) sc.s_ge;
    let rows_ok = List.for_all (sat_row a) sc.s_rows in
    let in_rel =
      match family with
      | Arith.Abs -> Arith.is_in_relation ~family ~args:[ a.(0); a.(1) ]
      | _ -> Arith.is_in_relation ~family ~args:[ a.(0); a.(1); a.(2) ]
    in
    if rows_ok <> in_rel then mismatch := (a.(0), a.(1), a.(2)) :: !mismatch
  in
  for x = xlo to xhi do
    a.(0) <- x;
    for y = ylo to yhi do
      a.(1) <- y;
      if family = Arith.Abs then one ()
      else
        for z = zlo to zhi do
          a.(2) <- z;
          one ()
        done
    done
  done;
  judge !mismatch

let report name mismatch =
  check name (mismatch = []);
  match mismatch with
  | [] -> ()
  | l ->
      List.iteri
        (fun i (x, y, z) ->
          if i < 4 then
            Printf.printf "       rows and relation disagree at %d %d %d\n" x y z)
        l

let test_arith_rows_brute_force () =
  (* int_times. Three boxes: non-negative, strictly negative, and straddling zero --
     the last is the one with a sign Boolean, and it is where a mistaken guard
     polarity hides. *)
  List.iter
    (fun (xlo, xhi, ylo, yhi, tag) ->
      let sc = build_scene ~xlo ~xhi ~ylo ~yhi ~zlo:(-20) ~zhi:20 ~family:Arith.Times in
      enumerate_scene sc ~family:Arith.Times
        ~judge:
          (report (Printf.sprintf "arith int_times rows: relation iff rows, over %s" tag)))
    [
      (0, 4, 0, 4, "x,y in 0..4");
      (-4, -1, 1, 4, "x in -4..-1, y in 1..4");
      (-3, 3, -3, 3, "x,y in -3..3 (both straddle zero)");
      (-3, 3, 0, 0, "y fixed at 0");
      (2, 2, -3, 3, "x fixed at 2");
    ];
  (* int_div. The zero divisor is inside every box on purpose: SPEC 2.1 says it is
     unsupported, not an error, and the brute force is what says that the rows agree. *)
  List.iter
    (fun (xlo, xhi, ylo, yhi, tag) ->
      let sc = build_scene ~xlo ~xhi ~ylo ~yhi ~zlo:(-9) ~zhi:9 ~family:Arith.Div in
      enumerate_scene sc ~family:Arith.Div
        ~judge:
          (report (Printf.sprintf "arith int_div rows: relation iff rows, over %s" tag)))
    [
      (0, 7, 0, 3, "x in 0..7, y in 0..3 (divisor may be zero)");
      (-7, -1, 1, 3, "x in -7..-1, y in 1..3");
      (-7, 7, -3, 3, "x,y straddle zero, divisor may be zero");
      (-7, 7, 1, 1, "divisor fixed at 1");
      (-7, 7, -2, -2, "divisor fixed at -2");
    ];
  (* int_abs: the second variable is z, so the box is (x, z). *)
  List.iter
    (fun (xlo, xhi, zlo, zhi, tag) ->
      let sc = build_scene ~xlo ~xhi ~ylo:zlo ~yhi:zhi ~zlo:0 ~zhi:0 ~family:Arith.Abs in
      enumerate_scene sc ~family:Arith.Abs
        ~judge:
          (report (Printf.sprintf "arith int_abs rows: relation iff rows, over %s" tag)))
    [
      (-5, 5, 0, 6, "x in -5..5, z in 0..6");
      (-5, 5, 0, 3, "z too narrow to hold every |x|");
      (1, 5, -2, 6, "x strictly positive");
      (-5, -1, -2, 6, "x strictly negative");
    ]

(* ------------------------------------------------- 4. the cushion and the cap *)

let test_arith_overflow () =
  let limit = Checked.limit in
  (* A declared box just inside the cap, and a multiplier that takes the cushion past
     it. I-X8 / D-0029: this must RAISE, never wrap to a smaller cushion -- a wrapped
     cushion is a row that is not vacuous where it must be, i.e. a row that prunes
     values the model allows, with the .opb agreeing because it was folded from the
     same wrapped arithmetic. *)
  let huge = max_int / 2 in
  let bound i =
    if i = 0 then (0, huge)
    else if i = 1 then (1, 3)
    else if i = 2 then (0, 10)
    else (0, 1)
  in
  let raised =
    try
      ignore
        (Arith.times_rows ~bound ~x:(Arith.aff_var 0) ~y:(Arith.Case_var 1)
           ~z:(Arith.aff_var 2) ~sign:Arith.Nonneg
           ~ge:[ (2, 3); (3, 4) ]
          : Arith.row list);
      false
    with Checked.Overflow _ -> true
  in
  ignore limit;
  check "arith I-X8: a cushion that leaves the cap raises rather than wrapping" raised;
  (* And the relation itself is total there: a product too large to compute is a
     product too large to equal anything the declared box holds, so it answers false
     rather than escaping. *)
  check "arith: is_in_relation is total at the cap"
    (not (Arith.is_in_relation ~family:Arith.Times ~args:[ max_int; max_int; 0 ]))

(* ------------------------------------------------- 3. propagation vs the true hull *)

(* The box left after one root fixpoint, for the named variables, or [None] if the
   model is refuted outright. Goes through [Compile], so it exercises the whole path
   the CLI takes: builder, auxiliary creation, row posting and instance packing -- and,
   since M6-T8, a started proof ([with_proof_sink]). *)
let arith_root_box src names =
  with_proof_sink (compile_src src) @@ fun t ->
  let store = t.Compile.store in
  match Engine.propagate t.Compile.engine store with
  | Engine.Conflict _ -> None
  | Engine.Fixpoint ->
      Some
        (List.map
           (fun n ->
             match Store.var_named store n with
             | None -> (min_int, max_int)
             | Some v ->
                 let d = Store.get store v in
                 (Domain.lo d, Domain.hi d))
           names)

(* The tightest box containing every solution in the declared box -- which, for a single
   constraint, is exactly the bounds-consistent fixpoint. [None] when there is none. *)
let arith_hull ~family ~xb ~yb ~zb =
  let acc = ref None in
  let note x y z =
    match !acc with
    | None -> acc := Some ((x, x), (y, y), (z, z))
    | Some ((a, b), (c, d), (e, f)) ->
        acc := Some ((min a x, max b x), (min c y, max d y), (min e z, max f z))
  in
  let xlo, xhi = xb and ylo, yhi = yb and zlo, zhi = zb in
  for x = xlo to xhi do
    for y = ylo to yhi do
      for z = zlo to zhi do
        let ok =
          match family with
          | Arith.Abs -> Arith.is_in_relation ~family ~args:[ x; y ]
          | _ -> Arith.is_in_relation ~family ~args:[ x; y; z ]
        in
        if ok then note x y z
      done
    done
  done;
  !acc

let contains (a, b) (c, d) = a <= c && d <= b

let test_arith_propagation () =
  let scene ~name ~src ~names ~family ~xb ~yb ~zb ~exact =
    let got = arith_root_box src names in
    let want = arith_hull ~family ~xb ~yb ~zb in
    match (got, want) with
    | None, None -> check (name ^ ": refuted, and the relation has no solution here") true
    | None, Some _ ->
        check (name ^ ": refuted a model that HAS a solution -- unsound") false
    | Some _, None ->
        (* Not a defect: the family is not claimed to detect emptiness at the root. *)
        check (name ^ ": survived a root fixpoint although the relation is empty") true
    | Some got, Some (hx, hy, hz) ->
        let want = [ hx; hy; hz ] in
        let want = match family with Arith.Abs -> [ hx; hy ] | _ -> want in
        let pairs = List.combine got want in
        check
          (name ^ ": every bound contains the true hull (soundness)")
          (List.for_all (fun (g, w) -> contains g w) pairs);
        if exact then (
          check
            (name ^ ": the box IS the hull (exactness is claimed here)")
            (List.for_all (fun (g, w) -> g = w) pairs);
          List.iter2
            (fun (a, b) (c, d) ->
              if (a, b) <> (c, d) then
                Printf.printf "       got %d..%d, hull %d..%d\n" a b c d)
            got want)
  in
  (* int_abs: exact, always. *)
  scene ~name:"arith int_abs propagation, x straddling zero"
    ~src:"var -5..5: x;\nvar 0..7: z;\nconstraint int_abs(x, z);\nsolve satisfy;\n"
    ~names:[ "x"; "z" ] ~family:Arith.Abs ~xb:(-5, 5) ~yb:(0, 7) ~zb:(0, 0) ~exact:true;
  scene ~name:"arith int_abs propagation, x strictly positive"
    ~src:"var 2..5: x;\nvar 0..9: z;\nconstraint int_abs(x, z);\nsolve satisfy;\n"
    ~names:[ "x"; "z" ] ~family:Arith.Abs ~xb:(2, 5) ~yb:(0, 9) ~zb:(0, 0) ~exact:true;
  scene ~name:"arith int_abs propagation, z forces x away from zero"
    ~src:"var -5..5: x;\nvar 3..4: z;\nconstraint int_abs(x, z);\nsolve satisfy;\n"
    ~names:[ "x"; "z" ] ~family:Arith.Abs ~xb:(-5, 5) ~yb:(3, 4) ~zb:(0, 0) ~exact:true;
  (* int_times: exact once the sign of x is settled; containment otherwise. *)
  scene ~name:"arith int_times propagation, x non-negative"
    ~src:
      "var 0..4: x;\n\
       var 2..3: y;\n\
       var 0..20: z;\n\
       constraint int_times(x, y, z);\n\
       solve satisfy;\n"
    ~names:[ "x"; "y"; "z" ] ~family:Arith.Times ~xb:(0, 4) ~yb:(2, 3) ~zb:(0, 20)
    ~exact:true;
  scene ~name:"arith int_times propagation, x strictly negative"
    ~src:
      "var -4..-1: x;\n\
       var 1..3: y;\n\
       var -20..0: z;\n\
       constraint int_times(x, y, z);\n\
       solve satisfy;\n"
    ~names:[ "x"; "y"; "z" ] ~family:Arith.Times ~xb:(-4, -1) ~yb:(1, 3) ~zb:(-20, 0)
    ~exact:true;
  scene ~name:"arith int_times propagation, x straddles zero"
    ~src:
      "var -3..3: x;\n\
       var 1..2: y;\n\
       var -9..9: z;\n\
       constraint int_times(x, y, z);\n\
       solve satisfy;\n"
    ~names:[ "x"; "y"; "z" ] ~family:Arith.Times ~xb:(-3, 3) ~yb:(1, 2) ~zb:(-9, 9)
    ~exact:false;
  (* int_div: exact once y is fixed; containment otherwise. *)
  scene ~name:"arith int_div propagation, divisor fixed"
    ~src:
      "var 0..7: x;\n\
       var 2..2: y;\n\
       var -9..9: q;\n\
       constraint int_div(x, y, q);\n\
       solve satisfy;\n"
    ~names:[ "x"; "y"; "q" ] ~family:Arith.Div ~xb:(0, 7) ~yb:(2, 2) ~zb:(-9, 9)
    ~exact:true;
  scene ~name:"arith int_div propagation, negative divisor fixed"
    ~src:
      "var -7..7: x;\n\
       var -2..-2: y;\n\
       var -9..9: q;\n\
       constraint int_div(x, y, q);\n\
       solve satisfy;\n"
    ~names:[ "x"; "y"; "q" ] ~family:Arith.Div ~xb:(-7, 7) ~yb:(-2, -2) ~zb:(-9, 9)
    ~exact:false;
  (* Fixing the divisor is NOT enough on its own -- see lib/core/prop/arith.ml's
     "What each one achieves", where this scene is the measurement behind the claim.
     With the sign of the dividend settled too, it is exact. *)
  scene ~name:"arith int_div propagation, negative divisor and dividend sign both fixed"
    ~src:
      "var -7..-1: x;\n\
       var -2..-2: y;\n\
       var -9..9: q;\n\
       constraint int_div(x, y, q);\n\
       solve satisfy;\n"
    ~names:[ "x"; "y"; "q" ] ~family:Arith.Div ~xb:(-7, -1) ~yb:(-2, -2) ~zb:(-9, 9)
    ~exact:true;
  scene ~name:"arith int_div propagation, divisor may be zero"
    ~src:
      "var 1..7: x;\n\
       var 0..3: y;\n\
       var -9..9: q;\n\
       constraint int_div(x, y, q);\n\
       solve satisfy;\n"
    ~names:[ "x"; "y"; "q" ] ~family:Arith.Div ~xb:(1, 7) ~yb:(0, 3) ~zb:(-9, 9)
    ~exact:false

(* ------------------------------------ D-0033's hardest test, put to the checker

   The decision record asks for more than "the right rounding produces an accepted
   proof": it asks to watch the WRONG rounding produce a REJECTED one. The model is
   `-7 div 2`, whose answer is -3 under truncation toward zero and -4 under flooring,
   and the two claims below differ by exactly that one step.

   Both proofs are checked against the SAME .opb -- the real one, built by the real
   front end from the real model -- so what is being measured is whether the posted
   rows say the truncating thing, not whether a hand-written row does. The rejection
   is asserted on the checker's full sentence: an exit status cannot tell a judgement
   from a parse error, and "reverse unit propagation" alone would match any other RUP
   failure in any proof.

   Note what this test can and cannot see. It cannot see a mistake made in BOTH the
   rows and the propagator at once, because they are built from one [Arith.row] list
   and there is no second statement of the rounding to disagree with the first --
   which is the design's answer to D-0029's asymmetry, not an accident. That case is
   the brute-force lane's, and [Model.check_assignment]'s. *)
let arith_div_rounding_src =
  "var -7..-7: x;\n\
   var 2..2: y;\n\
   var -5..5: q;\n\
   constraint int_div(x, y, q);\n\
   solve satisfy;\n"

let build_arith_rounding ~claim dir =
  let t = compile_src arith_div_rounding_src in
  let e = t.Compile.encoding in
  let opb = Filename.concat dir "round.opb" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "-7 div 2 (D-0033)" ] e oc;
  close_out oc;
  let n = Opb.n_checker_constraints (Encoding.For_tests.constraints e) in
  let pbp = Filename.concat dir "round.pbp" in
  let oc = open_out pbp in
  Printf.fprintf oc
    "pseudo-Boolean proof version 3.0\n\
     f %d ;\n\
     rup +1 %s >= 1 ;\n\
     output NONE ;\n\
     conclusion NONE ;\n\
     end pseudo-Boolean proof ;\n"
    n claim;
  close_out oc;
  (opb, pbp)

(* ------------------------------------ the pol has to be load-bearing

   A refutation that rests on a clause is closed the D-0022 way with `rup >= 1`, and
   then every `pol` in the file is decorative: veripb accepts a `pol` whatever it
   derives, because a `pol` is a derivation and derivations are sound by construction.
   **A control that emits a wrong `pol` and stops is therefore useless** -- the first
   version of this test did exactly that and passed with the coefficient broken. What
   makes a `pol` load-bearing is a later line that needs it to say something, and the
   strongest such line is `conclusion UNSAT : @cid`, which demands that @cid be
   contradictory.

   So the scene makes the WRONG propagator CONFLICT where the honest row does not. The
   .opb keeps `z - 2x >= 0`, the int_times row at v = 2; the [Linear] instance citing
   it is built over `z - 3x >= 0`. With x >= 2 and z <= 5 the honest row is satisfied
   (z >= 4) and the broken one is not (z >= 6), so the broken instance reports a
   conflict, its D-0013 derivation over the honest row derives something that is NOT
   contradictory, and the checker says so. With the honest coefficient the same code
   path prunes instead of conflicting, which is the positive half. *)
let build_arith_pol_break ~coeff dir =
  let e = Encoding.create () in
  Encoding.declare_int e "x" ~lo:1 ~hi:3;
  Encoding.declare_int e "z" ~lo:0 ~hi:5;
  (* The honest int_times row at v = 2: z - 2x >= 0, i.e. -z + 2x <= 0. *)
  let row_id = Encoding.add_int_lin_le e [ (-1, "z"); (2, "x") ] 0 in
  let x_ge_2 = Encoding.add_constraint e (Opb.ge [ (1, Lit.ge "x" 2) ] 1) in
  let opb = Filename.concat dir "polbreak.opb" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "z - 2x >= 0, the int_times row at v = 2" ] e oc;
  close_out oc;
  let store =
    Store.create ~names:[| "x"; "z" |] ~domains:[| Domain.make 1 3; Domain.make 0 5 |]
  in
  (match
     Store.set_lo store (Var.of_int 0) 2
       (Reason.because ~concludes:None Reason.none (Explanation.model_row x_ge_2))
   with
  | Store.Changed -> ()
  | _ -> failwith "build_arith_pol_break: x >= 2 setup failed");
  let lin = Linear.make ~row_id store [ (-1, Var.of_int 1); (coeff, Var.of_int 0) ] 0 in
  let pbp = Filename.concat dir "polbreak.pbp" in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  (match Linear.propagate lin store with
  | Propagator.Conflict c ->
      (* The broken instance. Its refutation is emitted and CLAIMED, which is the only
         way the checker is asked what the pol actually derived. *)
      let id = Justify.emit ctx (Explanation.force c.Store.c_why) in
      Writer.conclusion w (Writer.Unsat (Some id))
  | Propagator.Fixpoint ->
      (* The honest instance. It prunes lo(z) to 4; the pruning's own derivation is
         emitted and the proof concludes nothing, which is what an accepted control
         needs to be. *)
      let entry =
        match
          List.find_opt
            (fun (en : Store.entry) -> Var.equal en.Store.var (Var.of_int 1))
            (Store.For_tests.trail_entries store)
        with
        | Some en -> en
        | None -> failwith "build_arith_pol_break: z's bound was never pushed"
      in
      let id = Justify.emit ctx (Explanation.force (Store.explanation store entry)) in
      Writer.delete w id;
      Writer.For_tests.rule w "output NONE";
      Writer.For_tests.rule w "conclusion NONE";
      Writer.For_tests.rule w "end pseudo-Boolean proof");
  close_out oc;
  (opb, pbp)

(* ------------------------------------ the refutation really does cite an arith row *)

let test_arith_cites_its_own_row () =
  match bool_models_dir with
  | None ->
      incr failures;
      Printf.printf
        "FAIL arith citation: test/models was not found, so the citation check did NOT \
         run. Do not treat this as a pass.\n"
  | Some dir_models ->
      List.iter
        (fun (model, needle) ->
          let src = read_file (Filename.concat dir_models model) in
          let t = compile_src src in
          let e = t.Compile.encoding in
          match Engine.propagate t.Compile.engine t.Compile.store with
          | Engine.Fixpoint ->
              check
                (Printf.sprintf
                   "%s: refuted at the root (its refutation is what is being read)" model)
                false
          | Engine.Conflict c -> (
              let dir = Filename.temp_file "baguette_arith_cite" "" in
              Sys.remove dir;
              Sys.mkdir dir 0o700;
              let pbp = Filename.concat dir "c.pbp" in
              let oc = open_out pbp in
              let w = Writer.create ~comments:false ~audit:false oc in
              Encoding.start_proof e w;
              let ctx = Justify.create ~writer:w ~encoding:e in
              let id = Justify.emit ctx (Explanation.force c.Store.c_why) in
              Writer.conclusion w (Writer.Unsat (Some id));
              close_out oc;
              let text = read_file pbp in
              (* The id the final `pol` is rooted in, as the proof text spells it, and
                 the .opb row it names. Read out rather than hard-coded: an id is a
                 position in a file this task changes, and a test pinned to one says
                 nothing the day the encoding posts a row more. What is asserted is
                 that the row is an ARITH row -- it mentions both of the constraint's
                 own variables, which no ladder row and no int_le row does. *)
              let roots =
                let acc = ref [] in
                let n = String.length text in
                for j = 0 to n - 7 do
                  if String.sub text j 6 = "pol @c" then (
                    let k = ref (j + 6) in
                    while !k < n && text.[!k] >= '0' && text.[!k] <= '9' do
                      incr k
                    done;
                    if !k > j + 6 then
                      acc := int_of_string (String.sub text (j + 6) (!k - j - 6)) :: !acc)
                done;
                !acc
              in
              let rows = Encoding.For_tests.constraints e in
              let row_text n =
                if n >= 1 && n <= List.length rows then
                  Opb.constr_to_string (List.nth rows (n - 1))
                else ""
              in
              let is_arith n =
                List.for_all (fun nd -> contains_sub ~needle:nd (row_text n)) needle
              in
              check
                (Printf.sprintf
                   "%s: the refutation chain is rooted in an arith row, not a \
                    clause-backed `rup >= 1`"
                   model)
                (List.exists is_arith roots
                && not (contains_sub ~needle:"rup >= 1 ;" text));
              if not (List.exists is_arith roots) then
                Printf.printf "     roots: %s\n     proof:\n%s\n"
                  (String.concat " " (List.map string_of_int roots))
                  text;
              (try Sys.remove pbp with _ -> ());
              try Sys.rmdir dir with _ -> ()))
        [
          ("arith_times_unsat.fzn", [ "x_ge_"; "z_ge_" ]);
          ("arith_abs_unsat.fzn", [ "x_ge_"; "z_ge_" ]);
          ("arith_div_zero_unsat.fzn", [ "x_ge_"; "X_INTRODUCED_arith" ]);
        ]

(* ---------------------------- the oracle and the solver's predicate must agree

   lib/flatzinc/model.ml's [check_assignment] deliberately does NOT call
   [Arith.is_in_relation]: it restates the relation over its own exact arithmetic,
   because an oracle that shares its subject's product is not independent (the [Exact]
   note in that file, and D-0029). The roadmap row asked for one shared predicate and
   this is the answer to it -- the anti-drift guarantee is kept by MEASUREMENT instead.

   Every assignment of a small declared box, with the auxiliary Booleans at the values
   their definitions force, judged by both. They must agree everywhere. Judged with the
   auxiliaries WRONG as well, where the oracle must say no and the relation still says
   yes: that half is what proves [check_assignment] is really checking them, and it is
   the half a solution printed from a broken decomposition would otherwise slip past. *)
let test_arith_oracle_agrees () =
  let one ~name ~src ~family ~n_main =
    let m = Flatzinc.Builder.of_string ~file:"test" src in
    let nv = Model.nvars m in
    let dom i =
      match (Model.var m i).Model.v_dom with
      | Model.Dbool -> (0, 1)
      | Model.Drange (l, u) -> (l, u)
      | Model.Dset _ -> (0, 0)
    in
    (* The auxiliaries, read back off the constraint the builder produced -- so the
       test cannot disagree with the builder about which Booleans exist. *)
    let aux =
      match (List.hd m.Model.constraints).Model.k with
      | Model.Int_times (_, _, _, a) | Model.Int_div (_, _, _, a) -> a
      | Model.Int_abs (_, _, a) -> a
      | _ -> failwith "test_arith_oracle_agrees: not an arithmetic constraint"
    in
    let values = Array.make nv 0 in
    let disagree = ref 0 and aux_unchecked = ref 0 in
    let rec go i =
      if i >= n_main then (
        (match aux.Model.x_sign with
        | None -> ()
        | Some b -> values.(b) <- (if values.(0) >= 0 then 1 else 0));
        List.iter
          (fun (v, b) -> values.(b) <- (if values.(1) >= v then 1 else 0))
          aux.Model.y_ge;
        let args = Array.to_list (Array.sub values 0 n_main) in
        let rel = Arith.is_in_relation ~family ~args in
        if Model.check_assignment m values <> rel then incr disagree;
        (* Now flip one auxiliary, if there is one. The relation is unchanged and the
           oracle must refuse the assignment. *)
        let flip =
          match aux.Model.x_sign with
          | Some b -> Some b
          | None -> ( match aux.Model.y_ge with (_, b) :: _ -> Some b | [] -> None)
        in
        match flip with
        | None -> ()
        | Some b ->
            values.(b) <- 1 - values.(b);
            if rel && Model.check_assignment m values then incr aux_unchecked;
            values.(b) <- 1 - values.(b))
      else
        let lo, hi = dom i in
        for v = lo to hi do
          values.(i) <- v;
          go (i + 1)
        done
    in
    go 0;
    check
      (name ^ ": check_assignment and Arith.is_in_relation agree everywhere")
      (!disagree = 0);
    check
      (name ^ ": check_assignment really checks the auxiliary definitions")
      (!aux_unchecked = 0)
  in
  one ~name:"arith oracle int_times"
    ~src:
      "var -3..3: x;\n\
       var -2..2: y;\n\
       var -6..6: z;\n\
       constraint int_times(x, y, z);\n\
       solve satisfy;\n"
    ~family:Arith.Times ~n_main:3;
  one ~name:"arith oracle int_div"
    ~src:
      "var -5..5: x;\n\
       var -2..2: y;\n\
       var -5..5: q;\n\
       constraint int_div(x, y, q);\n\
       solve satisfy;\n"
    ~family:Arith.Div ~n_main:3;
  one ~name:"arith oracle int_abs"
    ~src:"var -4..4: x;\nvar 0..4: z;\nconstraint int_abs(x, z);\nsolve satisfy;\n"
    ~family:Arith.Abs ~n_main:2

(* M4-T4b found an I-X2 leak in Search.solve's NSat arm and pinned it here as a check
   that ASSERTED THE BUG, with instructions to delete rather than re-bless it once fixed.
   FIXED 2026-09-21 by the orchestrator: the SAT arm now sweeps Writer.live_ids after
   retire_trace, for the same reason the NFail arm already did -- no [w] retires a level-0
   id, so a nested level-0 D-0013 explanation left its intermediate [pol] ids behind. The
   pin went red on the fix, exactly as its message said it would, and is deleted per its
   own instruction. The behaviour it guarded is now covered by every SAT model's audit.

   Its second finding stands and is NOT fixed: scripts/check_determinism.sh runs every
   model and does not honour test/models/PENDING, so a model that exits non-zero turns
   that gate red however it is listed. That is why the reproducer could not live in
   test/models/ in the first place. *)

(* =========================================================== M4-T1: all_different ====

   Four questions, and they are different ones.

   (a) THE FILTERING, against brute force. For a pure `all_different_int` scope the
       bounds-consistent fixpoint IS the tightest box containing every pairwise-distinct
       assignment of the declared box, so the oracle can be written out and EQUALITY
       asserted -- not containment. lib/core/prop/alldiff.ml declares [Bounds], and this
       is what that declaration means. Containment alone would pass on a propagator that
       pruned nothing.

   (c) THE CITATION, established rather than assumed (D-0057, D-0060). With a refutation
       resting on a clause, [Search.rests_on_a_clause] closes the root the D-0022 way and
       every `pol` in the file becomes decorative. So one model's `conclusion UNSAT` is
       asserted to cite a `pol` -- the Hall derivation itself -- and the other's to cite
       the `rup >= 1`, which is the case alldiff.ml's [moved_bound_cancels] documents.
       Both halves are asserted, because "it cites the derivation" is only informative
       next to a case where it does not.

   (b) THE BREAK. A Hall derivation over a set that is not tight derives a VALID but
       vacuous row, and citing it as the contradiction is exactly the mistake a wrong
       Hall set would make. The checker's judgement on it is asserted at full strength.

   The scenes are hand-wired, as [build_search_case] above is, so that the derivation can
   be built with a deliberately wrong argument -- something no .fzn can ask for. *)

module Alldiff = Baguette_core.Alldiff

let starts_with_str pre s =
  String.length s >= String.length pre && String.sub s 0 (String.length pre) = pre

(* The tightest box over the declared box that every pairwise-distinct assignment fits
   in, i.e. the bounds-consistent fixpoint of a pure all_different. [None] when the scope
   has no distinct assignment at all. *)
let alldiff_hull (boxes : (int * int) list) =
  let n = List.length boxes in
  let arr = Array.of_list boxes in
  let cur = Array.make n 0 in
  let acc = Array.make n None in
  let note () =
    Array.iteri
      (fun i v ->
        acc.(i) <-
          (match acc.(i) with
          | None -> Some (v, v)
          | Some (lo, hi) -> Some (min lo v, max hi v)))
      cur
  in
  let distinct () =
    let ok = ref true in
    for i = 0 to n - 1 do
      for j = i + 1 to n - 1 do
        if cur.(i) = cur.(j) then ok := false
      done
    done;
    !ok
  in
  let rec go i =
    if i = n then (if distinct () then note ())
    else
      let lo, hi = arr.(i) in
      for v = lo to hi do
        cur.(i) <- v;
        go (i + 1)
      done
  in
  go 0;
  if Array.exists Option.is_none acc then None
  else Some (Array.to_list (Array.map Option.get acc))

let alldiff_src boxes =
  let decls =
    List.mapi (fun i (lo, hi) -> Printf.sprintf "var %d..%d: v%d;" lo hi i) boxes
  in
  let names = List.mapi (fun i _ -> Printf.sprintf "v%d" i) boxes in
  String.concat "\n" decls
  ^ Printf.sprintf "\nconstraint all_different_int([%s]);\nsolve satisfy;\n"
      (String.concat ", " names)

let test_alldiff_filtering () =
  let bad_sound = ref [] and bad_exact = ref [] and bad_refute = ref [] in
  let scene boxes =
    let names = List.mapi (fun i _ -> Printf.sprintf "v%d" i) boxes in
    let got = arith_root_box (alldiff_src boxes) names in
    match (got, alldiff_hull boxes) with
    | None, None -> ()
    | None, Some _ -> bad_refute := boxes :: !bad_refute
    | Some _, None ->
        (* Detecting emptiness at the root IS claimed: |H| > k over the whole scope is
           the pigeonhole, and bounds consistency finds it. *)
        bad_refute := boxes :: !bad_refute
    | Some got, Some want ->
        if not (List.for_all2 contains got want) then bad_sound := boxes :: !bad_sound
        else if got <> want then bad_exact := boxes :: !bad_exact
  in
  (* Every scope of two or three variables over sub-intervals of 1..4, plus a handful of
     four-variable ones. Exhaustive at n <= 3 rather than sampled: the whole scene space
     is a few thousand root fixpoints over domains four values wide, which is well inside
     the width rule, and a sampled oracle is one that can miss the case it exists for. *)
  let intervals =
    List.concat_map (fun lo -> List.init (5 - lo) (fun k -> (lo, lo + k))) [ 1; 2; 3; 4 ]
  in
  List.iter (fun a -> List.iter (fun b -> scene [ a; b ]) intervals) intervals;
  List.iter
    (fun a ->
      List.iter (fun b -> List.iter (fun c -> scene [ a; b; c ]) intervals) intervals)
    intervals;
  List.iter
    (fun boxes -> scene boxes)
    [
      [ (1, 2); (1, 2); (1, 4); (1, 4) ];
      [ (1, 2); (1, 2); (1, 2); (1, 4) ];
      [ (1, 4); (2, 3); (2, 3); (1, 4) ];
      [ (1, 3); (1, 3); (1, 3); (1, 4) ];
      [ (3, 4); (3, 4); (1, 4); (1, 4) ];
    ];
  let show what l =
    if l <> [] then
      Printf.printf "     %s: %s\n" what
        (String.concat "; "
           (List.map
              (fun b ->
                String.concat ","
                  (List.map (fun (lo, hi) -> Printf.sprintf "%d..%d" lo hi) b))
              (List.filteri (fun i _ -> i < 4) l)))
  in
  show "unsound scopes" !bad_sound;
  show "not bounds consistent" !bad_exact;
  show "disagreed about emptiness" !bad_refute;
  check "alldiff (a): every root box CONTAINS the true hull (soundness)" (!bad_sound = []);
  check "alldiff (a): the root box IS the hull -- bounds consistency, as declared"
    (!bad_exact = []);
  check "alldiff (a): refutes exactly the scopes with no distinct assignment"
    (!bad_refute = [])

(* ------------------------------------------- global_cardinality, M7-T24 (D-0099) *)

(* gcc had no brute-force sweep here, which I-P1 asks of every propagator; M7-T24 adds
   one together with the two single-value rules it is mostly about.  Every scope of two
   or three variables over sub-intervals of 1..3, cover [2] or [1, 2], constant counts
   (the cases a routed one-value count produces, D-0097) and one count VARIABLE.  At the
   root fixpoint every solution must survive VALUE BY VALUE -- the new rule (a) punches
   interior holes, so a box comparison would not see an unsound hole -- and a refutation
   must mean there is no solution.  Then the two rules are asserted to FIRE: a sweep that
   only checks soundness passes for a propagator that does nothing. *)
let gcc_root_domains src names =
  with_proof_sink (compile_src src) @@ fun t ->
  let store = t.Compile.store in
  match Engine.propagate t.Compile.engine store with
  | Engine.Conflict _ -> None
  | Engine.Fixpoint ->
      Some
        (List.map
           (fun n ->
             match Store.var_named store n with
             | None -> invalid_arg ("gcc sweep: no variable " ^ n)
             | Some v -> Store.get store v)
           names)

let gcc_src ~boxes ~cover ~counts =
  let decls =
    List.mapi (fun i (lo, hi) -> Printf.sprintf "var %d..%d: v%d;" lo hi i) boxes
  in
  let names = List.mapi (fun i _ -> Printf.sprintf "v%d" i) boxes in
  let ints l = String.concat "," (List.map string_of_int l) in
  String.concat "\n" decls
  ^ Printf.sprintf
      "\nconstraint fzn_global_cardinality([%s],[%s],[%s]);\nsolve satisfy;\n"
      (String.concat "," names) (ints cover) counts

(* Every assignment of the box satisfying the cardinalities, [counts] given as the
   allowed interval per cover value. *)
let gcc_solutions ~boxes ~cover ~allowed =
  let arr = Array.of_list boxes and n = List.length boxes in
  let cur = Array.make n 0 and sols = ref [] in
  let rec go i =
    if i = n then (
      let ok =
        List.for_all2
          (fun v (lo, hi) ->
            let k = Array.fold_left (fun a x -> if x = v then a + 1 else a) 0 cur in
            lo <= k && k <= hi)
          cover allowed
      in
      if ok then sols := Array.copy cur :: !sols)
    else
      let lo, hi = arr.(i) in
      for v = lo to hi do
        cur.(i) <- v;
        go (i + 1)
      done
  in
  go 0;
  !sols

let test_gcc_sweep () =
  let bad_sound = ref [] and bad_refute = ref [] and scenes = ref 0 in
  let scene ~boxes ~cover ~counts ~allowed =
    incr scenes;
    let names = List.mapi (fun i _ -> Printf.sprintf "v%d" i) boxes in
    let src = gcc_src ~boxes ~cover ~counts in
    let sols = gcc_solutions ~boxes ~cover ~allowed in
    match gcc_root_domains src names with
    | None -> if sols <> [] then bad_refute := src :: !bad_refute
    | Some doms ->
        if
          not
            (List.for_all
               (fun sol ->
                 List.for_all2 (fun d v -> Domain.mem d v) doms (Array.to_list sol))
               sols)
        then bad_sound := src :: !bad_sound
  in
  let intervals =
    List.concat_map (fun lo -> List.init (4 - lo) (fun k -> (lo, lo + k))) [ 1; 2; 3 ]
  in
  let scopes =
    List.concat_map (fun a -> List.map (fun b -> [ a; b ]) intervals) intervals
    @ List.concat_map
        (fun a ->
          List.concat_map (fun b -> List.map (fun c -> [ a; b; c ]) intervals) intervals)
        intervals
  in
  List.iter
    (fun boxes ->
      for k = 0 to 3 do
        scene ~boxes ~cover:[ 2 ] ~counts:(string_of_int k) ~allowed:[ (k, k) ]
      done;
      List.iter
        (fun (k1, k2) ->
          scene ~boxes ~cover:[ 1; 2 ]
            ~counts:(Printf.sprintf "%d,%d" k1 k2)
            ~allowed:[ (k1, k1); (k2, k2) ])
        [ (0, 1); (1, 1); (1, 0); (0, 2); (2, 1) ])
    scopes;
  (* One count variable: the forced rule reads its LOWER bound, the saturation rule its
     upper one. *)
  List.iter
    (fun (boxes, (clo, chi)) ->
      let n = List.length boxes in
      let names = List.mapi (fun i _ -> Printf.sprintf "v%d" i) boxes in
      let decls =
        List.mapi (fun i (lo, hi) -> Printf.sprintf "var %d..%d: v%d;" lo hi i) boxes
      in
      let src =
        String.concat "\n" decls
        ^ Printf.sprintf
            "\n\
             var %d..%d: c;\n\
             constraint fzn_global_cardinality([%s],[2],[c]);\n\
             solve satisfy;\n"
            clo chi (String.concat "," names)
      in
      incr scenes;
      let sols = gcc_solutions ~boxes ~cover:[ 2 ] ~allowed:[ (clo, chi) ] in
      ignore n;
      match gcc_root_domains src names with
      | None -> if sols <> [] then bad_refute := src :: !bad_refute
      | Some doms ->
          if
            not
              (List.for_all
                 (fun sol ->
                   List.for_all2 (fun d v -> Domain.mem d v) doms (Array.to_list sol))
                 sols)
          then bad_sound := src :: !bad_sound)
    (List.concat_map
       (fun boxes -> List.map (fun c -> (boxes, c)) [ (0, 1); (1, 2); (2, 3); (0, 3) ])
       scopes);
  let show what l =
    if l <> [] then
      Printf.printf "     %s (%d), first: %s\n" what (List.length l)
        (String.escaped (List.hd l))
  in
  show "unsound root domains" !bad_sound;
  show "refuted a satisfiable scope" !bad_refute;
  check
    (Printf.sprintf
       "gcc (M7-T24): every solution survives the root fixpoint VALUE BY VALUE (I-P1), \
        %d scenes"
       !scenes)
    (!bad_sound = []);
  check "gcc (M7-T24): a root refutation means the scope has no solution"
    (!bad_refute = []);
  (* The two rules FIRE. (a): v0 is fixed to 2 and the count is 1, so 2 leaves v1 and
     v2 as an interior hole. (b): v0 cannot take 2 and two 2s are demanded, so both
     candidates are fixed. *)
  (match
     gcc_root_domains
       (gcc_src ~boxes:[ (2, 2); (1, 3); (1, 3) ] ~cover:[ 2 ] ~counts:"1")
       [ "v0"; "v1"; "v2" ]
   with
  | Some [ _; d1; d2 ] ->
      check "gcc rule (a): a saturated value is an interior HOLE in every other variable"
        ((not (Domain.mem d1 2))
        && Domain.mem d1 1 && Domain.mem d1 3
        && (not (Domain.mem d2 2))
        && Domain.mem d2 1 && Domain.mem d2 3)
  | _ -> check "gcc rule (a): the saturation scene reached a fixpoint" false);
  match
    gcc_root_domains
      (gcc_src ~boxes:[ (3, 3); (1, 3); (1, 3) ] ~cover:[ 2 ] ~counts:"2")
      [ "v0"; "v1"; "v2" ]
  with
  | Some [ _; d1; d2 ] ->
      check "gcc rule (b): a forced value FIXES its candidates"
        (Domain.lo d1 = 2 && Domain.hi d1 = 2 && Domain.lo d2 = 2 && Domain.hi d2 = 2)
  | _ -> check "gcc rule (b): the forced scene reached a fixpoint" false

(* ------------------------------------------------ the citation, and the wrong set *)

(* The 3-in-2 pigeonhole, wired by hand so the derivation can be asked for with a Hall
   set that is not the one the propagator would choose. Returns the pieces the two lanes
   below need; nothing is solved, because what is under test is the DERIVATION, not the
   search that would find it. *)
let alldiff_scene dir ~file ~boxes =
  let e = Encoding.create () in
  let names = List.mapi (fun i _ -> Printf.sprintf "v%d" i) boxes in
  List.iter2 (fun n (lo, hi) -> Encoding.declare_int e n ~lo ~hi) names boxes;
  List.iter (Encoding.request_direct e) names;
  let rows = Encoding.add_all_different e names in
  let opb = Filename.concat dir (file ^ ".opb") in
  let pbp = Filename.concat dir (file ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ file ] e oc;
  close_out oc;
  let store = mk_store (List.map2 (fun n (lo, hi) -> (n, lo, hi)) names boxes) in
  let p = Alldiff.make store e ~rows (List.mapi (fun i _ -> var i) boxes) in
  let snaps = Array.to_list (Array.map (Alldiff.snap_of store) p.Alldiff.terms) in
  let oc = open_out pbp in
  (* audit:false: this scene mints ids and concludes without a [Search.solve] to sweep
     them, so I-X2's owner is absent by construction. The invariant is under test in
     every model run and in test_proof.ml; asserting it here would be asserting it
     against a harness. *)
  let w = Writer.create ~comments:true ~audit:false oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  (p, snaps, ctx, w, oc, opb, pbp)

(* [halls] is the Hall set the derivation is TOLD to use. The control passes the real
   one; the break passes a set too small for the interval, which is what a wrong Hall
   argument looks like from the inside. *)
let build_alldiff_hall ~take_halls dir =
  let boxes = [ (1, 2); (1, 2); (1, 2) ] in
  let p, snaps, ctx, w, oc, opb, pbp = alldiff_scene dir ~file:"alldiff_hall" ~boxes in
  let halls = take_halls snaps in
  let y = List.nth snaps 2 in
  let e = Alldiff.prune_expl p ~a:1 ~b:2 ~halls ~y ~lower:true in
  let cid = Justify.emit ctx e in
  Writer.conclusion w (Writer.Unsat (Some cid));
  close_out oc;
  (opb, pbp)

(* (c) OBLIGATION 3, on the solver's own output rather than on a hand-built scene: which
   line does `conclusion UNSAT` name, and what kind of line is it?

   The two models are the pair alldiff.ml's header describes. In the first, no Hall
   variable's bound has moved, so the derivation cancels to [0 >= 1] and IS the
   contradiction -- the conclusion cites the `pol`. In the second the bounds moved, the
   derivation has to cancel them with lines the claim index already holds, that makes it
   rest on a clause, and [Search.rests_on_a_clause] closes the root with `rup >= 1`.

   The scope is compiled with the PAIRWISE rows ([Encoding.Pairs]), the form these
   obligations were written against and the one `--e2e` and BAGUETTE_ALLDIFF_ROWS=pairs keep:
   (a) reads the Hall pol's own citations back, and under the per-value rows (the default
   since D-0385) a tight set's at-least-one lines and their root cancellations are ONE base
   line shared by its prunings (D-0274), so the final pol cites that line rather than each
   moved bound's unit. The per-value form's derivation has its own lanes (test_mutation's
   alldiff-amo and alldiff-amo-need). *)
let alldiff_conclusion_kind dir ~file src =
  let m = Flatzinc.Builder.of_string ~file src in
  let t =
    Encoding.For_tests.with_default
      (fun c -> { c with Encoding.alldiff_rows = Encoding.Pairs })
      (fun () -> Compile.compile m)
  in
  let opb = Filename.concat dir (file ^ ".opb") in
  let pbp = Filename.concat dir (file ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ file ] t.Compile.encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof t.Compile.encoding w;
  let ctx = Justify.create ~writer:w ~encoding:t.Compile.encoding in
  let check_sol (a : Search.assignment) =
    let values = Array.make (Model.nvars m) 0 in
    List.iter (fun (v, value) -> values.(Var.to_int v) <- value) a;
    Model.check_assignment m values
  in
  let outcome =
    Search.solve ~engine:t.Compile.engine ~store:t.Compile.store ~ctx ~check:check_sol ()
  in
  close_out oc;
  let text = read_file pbp in
  let ls = String.split_on_char '\n' text in
  let cited =
    List.fold_left
      (fun acc l ->
        match String.index_opt l ':' with
        | Some i when contains_sub ~needle:"conclusion UNSAT" l ->
            Some (String.trim (String.sub l (i + 1) (String.length l - i - 1)))
        | _ -> acc)
      None ls
  in
  (* The label the conclusion names, stripped of its trailing ` ;`, then the line that
     minted it. *)
  let label =
    match cited with
    | None -> None
    | Some s -> (
        match String.index_opt s ' ' with
        | Some i -> Some (String.sub s 0 i)
        | None -> Some s)
  in
  let minting =
    match label with
    | None -> None
    | Some lab -> List.find_opt (fun l -> starts_with_str (lab ^ " ") (String.trim l)) ls
  in
  (outcome, opb, pbp, minting, text, label)

(* The ids a `pol` line cites, in order, read out of its reverse-Polish expression. The
   3.0 label is stripped first: `@c96 pol ...` names the line's OWN id, which it does not
   cite. *)
let pol_cited body =
  String.split_on_char ' ' (Writer.For_tests.strip_label (String.trim body))
  |> List.filter_map (fun t ->
         let n = String.length t in
         if n > 2 && String.sub t 0 2 = "@c" then
           int_of_string_opt (String.sub t 2 (n - 2))
         else None)

(* The last `pol` line before the one labelled [label]. Since M8-bits-encoding-T5
   (D-0131) `conclusion UNSAT` cites the empty clause `rup >= 1`, the root close every
   branch already used, and the derivation it rests on -- the Hall pol, written ahead
   of the close because alldiff is [Needs_derivation] (I-X10) -- is the `pol` just
   before it. *)
let last_pol_before ls label =
  match label with
  | None -> None
  | Some lab ->
      let rec go acc = function
        | [] -> acc
        | l :: rest ->
            let t = String.trim l in
            if starts_with_str (lab ^ " ") t then acc
            else go (if contains_sub ~needle:" pol " (" " ^ t) then Some l else acc) rest
      in
      go None ls

let rup_wording =
  "The constraint is not implied by reverse unit propagation (RUP) from core and derived \
   database."

(* The one-literal `rup` a cited id was minted by, or [None] if that id was minted by
   something else. This is how obligation (a) is ESTABLISHED rather than asserted: the
   conclusion names a line, that line is a `pol`, and every id the `pol` cites is looked
   up in the file to see what put it there. *)
let unit_rup_of ls id =
  let want = Printf.sprintf "@c%d rup +1 " id in
  List.find_map
    (fun l ->
      let l = String.trim l in
      if starts_with_str want l && contains_sub ~needle:" >= 1 ;" l then
        Some
          (String.trim
             (String.sub l (String.length want)
                (String.length l - String.length want - String.length " >= 1 ;")))
      else None)
    ls

let test_alldiff_conclusion () =
  let dir = Filename.temp_file "baguette_alldiff_concl" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let clean =
    "var 1..2: x;\n\
     var 1..2: y;\n\
     var 1..2: z;\n\
     constraint all_different_int([x, y, z]);\n\
     solve satisfy;\n"
  in
  let moved =
    "var 1..4: a;\n\
     var 1..4: b;\n\
     var 1..4: c;\n\
     var 1..4: d;\n\
     constraint int_lin_le([-1,-1],[a,b],-7);\n\
     constraint int_lin_le([-1,-1],[c,d],-7);\n\
     constraint all_different_int([a, b, c, d]);\n\
     solve satisfy;\n"
  in
  let outcome, _, _, minting, text_clean, label_clean =
    alldiff_conclusion_kind dir ~file:"concl_clean" clean
  in
  check "alldiff (c): the clean pigeonhole is UNSAT" (outcome = Search.Unsat);
  (* D-0131: the conclusion cites the empty clause, and the Hall derivation is the pol
     written ahead of it -- the counting argument the empty clause rests on. *)
  (match minting with
  | None -> check "alldiff (c): the conclusion names a line this proof minted" false
  | Some line ->
      check "alldiff (c): the conclusion names a line this proof minted" true;
      check
        "alldiff (c): `conclusion UNSAT` cites the empty clause `rup >= 1` (D-0131's \
         root close) and the Hall DERIVATION -- a pol -- is on the page ahead of it"
        (String.trim (Writer.For_tests.strip_label (String.trim line)) = "rup >= 1 ;"
        && last_pol_before (String.split_on_char '\n' text_clean) label_clean <> None));
  (* ---------------------------------------------------- M4-T7, obligation (a) ----

     Until M4-T7 this lane asserted the OPPOSITE: with the bounds moved the derivation
     cancelled them with [Explanation.clause], [Search.rests_on_a_clause] routed the
     conflict the D-0022 way, and `conclusion UNSAT` cited `rup >= 1` -- so the Hall
     `pol` was decorative for exactly the conflict the whole counting argument was
     built for (D-0061). [Explanation.Defining] cites the same lines through the same
     claim index and mints the same bytes; what it changes is that the derivation is no
     longer a derivation resting on a clause, so the conflict closes on its own
     arithmetic.

     "Cites the pol" is not enough on its own -- a pol derives whatever it derives -- so
     the ids are read back out of the file and looked up. *)
  let outcome, opb, pbp, minting, text, label =
    alldiff_conclusion_kind dir ~file:"concl_moved" moved
  in
  check "alldiff (c): the moved-bounds pigeonhole is UNSAT" (outcome = Search.Unsat);
  let ls = String.split_on_char '\n' text in
  let hall = last_pol_before ls label in
  (match (minting, hall) with
  | None, _ -> check "alldiff (a): the moved-bounds conclusion names a line" false
  | Some _, None ->
      check "alldiff (a): a Hall pol precedes the close for the empty clause to rest on"
        false
  | Some close, Some line ->
      check
        "alldiff (a): with the bounds moved the close is the empty clause and the Hall \
         POL precedes it -- the D-0061 stand-in (a close with no derivation under it) is \
         gone"
        (String.trim (Writer.For_tests.strip_label (String.trim close)) = "rup >= 1 ;");
      (* Read the cited ids back out and look each one up. The bound facts this
         derivation cancels are a, b and c's lower bounds, every one of them moved to 3
         by the two int_lin_le rows, and each is cited through a UNIT line -- which is
         the property [Search.rests_on_a_clause] now reads off [Defining]. *)
      let cited = pol_cited (String.trim line) in
      let units = List.filter_map (fun id -> unit_rup_of ls id) cited in
      let sorted = List.sort_uniq String.compare units in
      if sorted <> [ "a_ge_3"; "b_ge_3"; "c_ge_3" ] then
        Printf.printf "     cited units: %s\n" (String.concat " " sorted);
      check
        "alldiff (a): and the ids it cites really are the lines establishing the moved \
         bounds -- a_ge_3, b_ge_3, c_ge_3, each a one-literal rup"
        (sorted = [ "a_ge_3"; "b_ge_3"; "c_ge_3" ]);
      check
        "alldiff (a): the Hall pol carries the conflict: it is the derivation the empty \
         clause rests on, one propagation before it"
        (contains_sub ~needle:" pol " (" " ^ String.trim line)));
  (* (b) The derivation is accepted, and the close RESTS on it. The break is performed on
     the solver's own artefact: the Hall pol is replaced by a tautology with its label
     kept, so every later citation parses and the checker has to judge the empty clause
     without the counting argument under it. Measured on 3.0.2 (D-0131): refused, at the
     RUP wording.

     What this lane no longer asserts, and why. Until D-0131 it swapped the LAST defining
     id the pol cites for the FIRST (the row cancelled against the wrong variable's
     bound) and asserted `conclusion UNSAT`'s refusal, "is not contradicting, as
     specified by the hint" -- a SYNTACTIC check of the cited constraint. Under the root
     close the same swap is ACCEPTED (measured): the mis-cancelled row still falsifies
     under the units the trace put on the page, and reverse unit propagation judges the
     proof as a whole rather than one line's arithmetic. That is not a weakness found; it
     is what RUP is. A wrong Defining id is caught where the unit it names is NOT on the
     page, which is the under-a-decision case alldiff.ml's [established_at_root] guards,
     and the arithmetic of a [Defining] is still exact, which (a) above reads off the file.
     The checker's judgement is named at full strength -- an exit status cannot tell it
     from a parse error. *)
  (match (veripb_path (), hall) with
  | None, _ ->
      incr failures;
      Printf.printf
        "FAIL alldiff (b): veripb not found -- the derivation was NOT checked.\n"
  | Some veripb, Some line ->
      let run tag pbp =
        let log = Filename.concat dir ("log" ^ tag) in
        let rc =
          Sys.command
            (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
               (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
        in
        let ic = open_in_bin log in
        let out = really_input_string ic (in_channel_length ic) in
        close_in ic;
        (rc, out)
      in
      let rc, out = run "ok" pbp in
      if rc <> 0 then Printf.printf "     checker said: %s\n" (String.trim out);
      check "alldiff (b): 3.0.2 accepts the derivation the close rests on" (rc = 0);
      let cited = pol_cited (String.trim line) in
      let last = List.nth cited (List.length cited - 1) in
      check "alldiff (b) premise: the last id the Hall pol cites IS a defining unit line"
        (unit_rup_of ls last <> None);
      let lab =
        match String.index_opt (String.trim line) ' ' with
        | Some i -> String.sub (String.trim line) 0 i
        | None -> String.trim line
      in
      let broken = Filename.concat dir "concl_moved_broken.pbp" in
      let oc = open_out broken in
      List.iteri
        (fun i l ->
          let l =
            if starts_with_str (lab ^ " ") (String.trim l) then
              lab ^ " rup +1 a_ge_2 +1 ~a_ge_2 >= 1 ;"
            else l
          in
          if i > 0 then output_char oc '\n';
          output_string oc l)
        ls;
      close_out oc;
      let rc, out = run "bad" broken in
      let contains needle hay =
        let n = String.length needle and h = String.length hay in
        let rec go i = i + n <= h && (String.sub hay i n = needle || go (i + 1)) in
        n = 0 || go 0
      in
      check "alldiff (b) BREAK: with the Hall pol blanked, the proof is rejected" (rc <> 0);
      check
        "alldiff (b) BREAK: and the rejection is that JUDGEMENT -- the empty clause is \
         no longer implied by reverse unit propagation -- not a parse error"
        (contains rup_wording out);
      if not (contains rup_wording out) then
        Printf.printf "     checker said: %s\n" (String.trim out)
  | _ -> check "alldiff (b): a Hall pol precedes the close, to break" false);
  Sys.readdir dir
  |> Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ());
  try Sys.rmdir dir with _ -> ()

(* ---------------------------------------------------- M4-T7, obligation (c) ----

   The stand-in ([Explanation.clause]) was sound only at level 0 and lib/core/prop/
   alldiff.ml switched the whole cancellation off under a decision, because a bound a
   DECISION established is not a consequence of the model and a unit line for it would be
   false. A bound the ROOT FIXPOINT established is a consequence of the model, and its
   line stays true and citable however deep the search has gone -- so the test is now per
   bound, and it is the level the bound was established at.

   These two scenes differ in exactly that and in nothing else: the same three variables,
   the same two bounds moved to the same values, the same Hall interval, the same pruning
   -- once with the bounds set before the decision level is opened and once after. *)
let alldiff_level_scene ~root_bounds =
  let dir = Filename.temp_file "baguette_alldiff_level" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let boxes = [ (1, 4); (1, 4); (1, 4) ] in
  let names = [ "v0"; "v1"; "v2" ] in
  let e = Encoding.create () in
  List.iter2 (fun n (lo, hi) -> Encoding.declare_int e n ~lo ~hi) names boxes;
  List.iter (Encoding.request_direct e) names;
  let rows = Encoding.add_all_different e names in
  let store = mk_store (List.map2 (fun n (lo, hi) -> (n, lo, hi)) names boxes) in
  let p = Alldiff.make store e ~rows [ var 0; var 1; var 2 ] in
  let move () =
    ignore (Store.set_hi store (var 0) 2 placeholder_pruning);
    ignore (Store.set_hi store (var 1) 2 placeholder_pruning)
  in
  if root_bounds then (
    move ();
    Store.new_level store)
  else (
    Store.new_level store;
    move ());
  let snaps = Array.to_list (Array.map (Alldiff.snap_of store) p.Alldiff.terms) in
  let halls = [ List.nth snaps 0; List.nth snaps 1 ] in
  let y = List.nth snaps 2 in
  (* Forcing reads the direct encoding's ids, so the proof has to have been started; the
     lines themselves are never looked at by this lane. *)
  let pbp = Filename.concat dir "level.pbp" in
  let oc = open_out pbp in
  let w = Writer.create ~comments:false ~audit:false oc in
  Encoding.start_proof e w;
  let expl = Explanation.force (Alldiff.prune_expl p ~a:1 ~b:2 ~halls ~y ~lower:true) in
  close_out oc;
  Sys.readdir dir
  |> Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ());
  (try Sys.rmdir dir with _ -> ());
  let n_defining =
    match expl with
    | Explanation.Combine { divisor = _; _ } as c_ ->
        let summands = Explanation.summands_list c_ in
        List.length
          (List.filter (function Explanation.Defining _ -> true | _ -> false) summands)
    | _ -> -1
  in
  (Store.level store, n_defining)

let test_alldiff_above_level_zero () =
  let lvl, n = alldiff_level_scene ~root_bounds:true in
  check "alldiff M4-T7 (c): the root-bounds scene really is asking above level 0" (lvl = 1);
  check
    "alldiff M4-T7 (c): a Hall bound the ROOT established is cancelled by its defining \
     id even under a decision -- one Defining per moved Hall bound"
    (n = 2);
  let lvl, n = alldiff_level_scene ~root_bounds:false in
  check "alldiff M4-T7 (c): the decision-bounds scene is at the same level" (lvl = 1);
  check
    "alldiff M4-T7 (c) CONTROL: a bound the DECISION established is not cited -- a unit \
     line for it would be false, and the row keeps its literal instead"
    (n = 0)

(* The same claim end to end, on the solver's own artefact rather than on a scene: a
   model whose root fixpoint moves a bound and whose every Hall inference then happens
   under a decision. The level-0 unit line must be CITED by a `pol` written at a deeper
   level -- read back out of the file, not assumed -- and the proof must still verify. *)
let test_alldiff_cites_root_bound_under_decision () =
  let dir = Filename.temp_file "baguette_alldiff_deep" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let src =
    "var 1..4: a;\n\
     var 1..4: b;\n\
     var 1..4: c;\n\
     var 1..4: d;\n\
     constraint int_le(a, 2);\n\
     constraint int_lin_le([1,1,1,1],[a,b,c,d],9);\n\
     constraint all_different_int([a, b, c, d]);\n\
     solve satisfy;\n"
  in
  let outcome, opb, pbp, _, text, _ = alldiff_conclusion_kind dir ~file:"deep" src in
  check "alldiff M4-T7 (c): the branching model is UNSAT" (outcome = Search.Unsat);
  let ls = String.split_on_char '\n' text in
  (* Walk the file once, tracking the level marker, and record for every minted id the
     level it was written at, plus the literal of every one-literal `rup`. *)
  let level_of = Hashtbl.create 64 and unit_lit = Hashtbl.create 64 in
  let lvl = ref 0 in
  List.iter
    (fun l ->
      let t = String.trim l in
      match String.split_on_char ' ' t with
      | [ "%"; "level"; n ] -> (
          match int_of_string_opt n with Some n -> lvl := n | None -> ())
      | _ -> (
          if starts_with_str "@c" t then
            match String.index_opt t ' ' with
            | None -> ()
            | Some i -> (
                match int_of_string_opt (String.sub t 2 (i - 2)) with
                | None -> ()
                | Some id -> (
                    Hashtbl.replace level_of id !lvl;
                    match unit_rup_of ls id with
                    | Some lit -> Hashtbl.replace unit_lit id lit
                    | None -> ()))))
    ls;
  (* A `pol` at level >= 1 that cites an id minted at level 0 by a one-literal `rup`.
     Before M4-T7 there was no such citation to find: the cancellation was switched off
     wholesale under a decision. *)
  let hits = ref [] in
  let lvl = ref 0 in
  List.iter
    (fun l ->
      let t = String.trim l in
      match String.split_on_char ' ' t with
      | [ "%"; "level"; n ] -> (
          match int_of_string_opt n with Some n -> lvl := n | None -> ())
      | _ ->
          if !lvl >= 1 && contains_sub ~needle:"pol " t && starts_with_str "@c" t then
            List.iter
              (fun id ->
                match (Hashtbl.find_opt level_of id, Hashtbl.find_opt unit_lit id) with
                | Some 0, Some lit -> hits := (!lvl, lit) :: !hits
                | _ -> ())
              (pol_cited t))
    ls;
  if !hits = [] then
    Printf.printf "     no pol under a decision cites a level-0 unit line\n"
  else
    Printf.printf "     %d citation(s), e.g. level %d cites `%s`\n" (List.length !hits)
      (fst (List.hd !hits))
      (snd (List.hd !hits));
  check
    "alldiff M4-T7 (c): a Hall pol written UNDER A DECISION cites the level-0 unit line \
     that establishes a root-moved bound -- read back out of the .pbp"
    (!hits <> []);
  check
    "alldiff M4-T7 (c): and the bound it cites is the one the root fixpoint set (a <= 2)"
    (List.exists (fun (_, lit) -> lit = "~a_ge_3") !hits);
  (match veripb_path () with
  | None ->
      incr failures;
      Printf.printf
        "FAIL alldiff M4-T7 (c): veripb not found -- the proof was NOT checked.\n"
  | Some veripb ->
      let log = Filename.concat dir "log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
      in
      if rc <> 0 then (
        let ic = open_in_bin log in
        let out = really_input_string ic (in_channel_length ic) in
        close_in ic;
        Printf.printf "     checker said: %s\n" (String.trim out));
      check
        "alldiff M4-T7 (c): and 3.0.2 accepts the proof with those deeper citations in it"
        (rc = 0));
  Sys.readdir dir
  |> Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ());
  try Sys.rmdir dir with _ -> ()

(* ============================================================= M4-T2: Regin ==========

   Stage 2 of the same propagator, and the four questions M4-T1's lane asks, re-asked at
   the level this row declares.

   (a) THE FILTERING, against brute force, at DOMAIN and therefore value by value rather
       than bound by bound. The oracle is the set of values that extend to a pairwise-
       distinct assignment of the other variables' CURRENT domains, and EQUALITY is
       asserted: a propagator that pruned only bounds would pass a containment test, and
       that propagator is exactly what this row replaced.

   (b) THE TAG, by performing the break in the suite. [Bounds_only] is this propagator
       with stage 2 removed and the [Domain] declaration left in place -- the flip M4-T1
       used to demonstrate its own tag, in the direction M4-T2 turns it -- and the M2-T10
       oracle must report it. A tag nothing can make fail is a tag that says nothing.

   (c)/(d) THE CITATION on the solver's own artefact: a model no bounds-consistent
       all_different can refute, whose `conclusion UNSAT` names the Regin pol, with every
       id that pol cites looked up in the .pbp rather than assumed, and a WRONG id in it
       rejected by 3.0.2 in the checker's own words.

   (e) THE STAGING: above the cutoff the cheap pass returns without an idempotence claim,
       so a single [propagate] leaves the matching work undone and the next one does it. *)

(* Every value of every named variable at the root fixpoint, rather than just the two
   bounds -- which is the whole difference between what M4-T1 could be asked and what
   this row can. *)
let arith_root_domains src names =
  with_proof_sink (compile_src src) @@ fun t ->
  let store = t.Compile.store in
  match Engine.propagate t.Compile.engine store with
  | Engine.Conflict _ -> None
  | Engine.Fixpoint ->
      Some
        (List.map
           (fun n ->
             match Store.var_named store n with
             | None -> []
             | Some v -> Domain.to_list (Store.get store v))
           names)

(* The domain-consistent fixpoint of a pure all_different over [boxes] minus [holes]:
   per variable, the values that appear in at least one pairwise-distinct assignment.
   [None] when there is no distinct assignment at all. *)
let alldiff_support (doms : int list list) =
  let arr = Array.of_list doms in
  let n = Array.length arr in
  let cur = Array.make n 0 in
  let acc = Array.make n [] in
  let distinct k =
    let ok = ref true in
    for i = 0 to k - 1 do
      if cur.(i) = cur.(k) then ok := false
    done;
    !ok
  in
  let any = ref false in
  let rec go i =
    if i = n then (
      any := true;
      Array.iteri
        (fun k v -> if not (List.mem v acc.(k)) then acc.(k) <- v :: acc.(k))
        cur)
    else
      List.iter
        (fun v ->
          cur.(i) <- v;
          if distinct i then go (i + 1))
        arr.(i)
  in
  go 0;
  if not !any then None else Some (Array.to_list (Array.map (List.sort compare) acc))

(* [boxes] declares the variables; [holes] is (index, value) pairs punched by an
   `int_ne`, which is the only way a .fzn in this subset can ask for a domain with a gap
   (SPEC 2.1 has no set domains, and compile.ml's [reject_set_domain] says so). Holes are
   what makes the scope interesting here: they are what a value set that is not an
   interval looks like from the inside, and they are what stage 2 itself creates. *)
let regin_src boxes holes =
  let decls =
    List.mapi (fun i (lo, hi) -> Printf.sprintf "var %d..%d: v%d;" lo hi i) boxes
  in
  let nes =
    List.map (fun (i, v) -> Printf.sprintf "constraint int_ne(v%d, %d);" i v) holes
  in
  let names = List.mapi (fun i _ -> Printf.sprintf "v%d" i) boxes in
  String.concat "\n" (decls @ nes)
  ^ Printf.sprintf "\nconstraint all_different_int([%s]);\nsolve satisfy;\n"
      (String.concat ", " names)

let test_regin_filtering () =
  let bad_sound = ref [] and bad_exact = ref [] and bad_refute = ref [] in
  let scene boxes holes =
    let names = List.mapi (fun i _ -> Printf.sprintf "v%d" i) boxes in
    let declared =
      List.mapi
        (fun i (lo, hi) ->
          List.filter
            (fun v -> not (List.mem (i, v) holes))
            (List.init (hi - lo + 1) (fun k -> lo + k)))
        boxes
    in
    let label =
      String.concat ","
        (List.map
           (fun d -> "{" ^ String.concat " " (List.map string_of_int d) ^ "}")
           declared)
    in
    match
      (arith_root_domains (regin_src boxes holes) names, alldiff_support declared)
    with
    | None, None -> ()
    | None, Some _ | Some _, None -> bad_refute := label :: !bad_refute
    | Some got, Some want ->
        if
          not (List.for_all2 (fun g w -> List.for_all (fun v -> List.mem v g) w) got want)
        then bad_sound := label :: !bad_sound
        else if got <> want then bad_exact := label :: !bad_exact
  in
  (* Exhaustive over every two- and three-variable scope of sub-intervals of 1..4, then
     the same three-variable scopes with one hole punched in each variable in turn. Four
     values wide and at most three variables is well inside the memory rule's single-
     digit domains, and it is the whole space rather than a sample. *)
  let intervals =
    List.concat_map (fun lo -> List.init (5 - lo) (fun k -> (lo, lo + k))) [ 1; 2; 3; 4 ]
  in
  List.iter (fun a -> List.iter (fun b -> scene [ a; b ] []) intervals) intervals;
  List.iter
    (fun a ->
      List.iter (fun b -> List.iter (fun c -> scene [ a; b; c ] []) intervals) intervals)
    intervals;
  let wide = [ (1, 4); (1, 4); (1, 4) ] in
  for i = 0 to 2 do
    for v = 2 to 3 do
      scene wide [ (i, v) ];
      scene wide [ (i, v); ((i + 1) mod 3, v) ]
    done
  done;
  List.iter
    (fun (boxes, holes) -> scene boxes holes)
    [
      (* The canonical case bounds consistency cannot see: two variables saturate the
         INTERIOR of a third's range, so the pruning is a pair of holes and no bound
         moves at all. *)
      ([ (2, 3); (2, 3); (1, 4) ], []);
      ([ (2, 3); (2, 3); (1, 4); (1, 4) ], []);
      (* A tight set whose value set is NOT an interval, which is the shape an interval
         Hall argument cannot even state. *)
      ([ (1, 4); (1, 4); (1, 4) ], [ (0, 2); (0, 3); (1, 2); (1, 3) ]);
      ([ (1, 4); (1, 4); (1, 4); (1, 4) ], [ (0, 2); (0, 3); (1, 2); (1, 3) ]);
      (* The pigeonhole over a non-interval value set: three variables, two values. *)
      ([ (1, 4); (1, 4); (1, 4) ], [ (0, 2); (0, 3); (1, 2); (1, 3); (2, 2); (2, 3) ]);
    ];
  let show what l =
    if l <> [] then
      Printf.printf "     %s: %s\n" what
        (String.concat "; " (List.filteri (fun i _ -> i < 4) l))
  in
  show "unsound scopes" !bad_sound;
  show "not domain consistent" !bad_exact;
  show "disagreed about emptiness" !bad_refute;
  check "regin (a): every root domain CONTAINS every supported value (soundness)"
    (!bad_sound = []);
  check
    "regin (a): the root domain IS the support set -- DOMAIN consistency, as declared, \
     value by value"
    (!bad_exact = []);
  check "regin (a): refutes exactly the scopes with no distinct assignment"
    (!bad_refute = [])

(* ------------------------------------------------------------------ (b) THE TAG *)

(* This propagator with stage 2 removed and the [Domain] declaration left standing. It is
   the only thing in the suite that can make the M2-T10 oracle's verdict on
   `all_different_int` false, and it exists so that "the oracle is clean at domain" is a
   statement with a control. *)
module Bounds_only : Propagator.S with type t = Alldiff.t = struct
  type t = Alldiff.t

  let name = "all_different_int"
  let consistency = Propagator.Domain
  let vars = Alldiff.vars

  let propagate p store =
    try
      ignore (Alldiff.stage_bounds p store ~moved:false : bool);
      Propagator.Fixpoint
    with Alldiff.Found c -> Propagator.Conflict c
end

let regin_oracle_scene ~staged =
  let boxes = [ (2, 3); (2, 3); (1, 4) ] in
  let names = [ "v0"; "v1"; "v2" ] in
  let e = Encoding.create () in
  List.iter2 (fun n (lo, hi) -> Encoding.declare_int e n ~lo ~hi) names boxes;
  List.iter (Encoding.request_direct e) names;
  let rows = Encoding.add_all_different e names in
  let store = mk_store (List.map2 (fun n (lo, hi) -> (n, lo, hi)) names boxes) in
  let p = Alldiff.make store e ~rows [ var 0; var 1; var 2 ] in
  let inst =
    if staged then
      Propagator.pack ~id:0 (module Alldiff : Propagator.S with type t = Alldiff.t) p
    else Propagator.pack ~id:0 (module Bounds_only) p
  in
  let engine = Engine.create [ inst ] in
  sink_proof e (* M6-T8, D-0091: see [sink_proof] *);
  match Engine.propagate engine store with
  | Engine.Conflict _ -> ([], [])
  | Engine.Fixpoint ->
      (Engine.check_consistency engine store, Domain.to_list (Store.get store (var 2)))

let test_regin_consistency_oracle () =
  let vios, dom = regin_oracle_scene ~staged:true in
  check
    "regin (b): stage 2 leaves v2 over {1, 4} -- the interior of the Hall interval is \
     gone"
    (dom = [ 1; 4 ]);
  if vios <> [] then
    Printf.printf "     %s\n"
      (String.concat "\n     " (List.map Oracle.violation_to_string vios));
  check
    "regin (b): the M2-T10 oracle checks all_different_int AT DOMAIN and finds no \
     violation"
    (vios = []);
  let vios, dom = regin_oracle_scene ~staged:false in
  check "regin (b) BREAK premise: with stage 2 removed v2 keeps its interior values"
    (dom = [ 1; 2; 3; 4 ]);
  check
    "regin (b) BREAK: and the oracle FIRES on it -- `declares domain but is WEAKER than \
     that`, which is what makes the tag a claim rather than a label"
    (List.exists
       (fun v ->
         contains_sub ~needle:"declares domain but is WEAKER than that"
           (Oracle.violation_to_string v))
       vios)

(* --------------------------------------------------------------- (e) THE STAGING *)

(* A scope where stage 1 has something to say on the first call AND stage 2 still has
   something to say after it. With the cutoff driven to 0 the first [propagate] must
   return having done only the cheap pass -- that is the "no idempotence claim" -- and
   the second must finish the job. With the shipped cutoff both happen in one call, which
   is why no model in this suite takes the staged branch. *)
let regin_staging_scene ~cutoff =
  let boxes = [ (2, 3); (2, 3); (2, 5); (1, 6) ] in
  let names = [ "v0"; "v1"; "v2"; "v3" ] in
  let e = Encoding.create () in
  List.iter2 (fun n (lo, hi) -> Encoding.declare_int e n ~lo ~hi) names boxes;
  List.iter (Encoding.request_direct e) names;
  let rows = Encoding.add_all_different e names in
  let store = mk_store (List.map2 (fun n (lo, hi) -> (n, lo, hi)) names boxes) in
  let p = Alldiff.make ~cutoff store e ~rows [ var 0; var 1; var 2; var 3 ] in
  sink_proof e (* M6-T8, D-0091: see [sink_proof] *);
  let step () =
    let r = Alldiff.propagate p store in
    ( (match r with Propagator.Fixpoint -> true | Propagator.Conflict _ -> false),
      Domain.to_list (Store.get store (var 3)) )
  in
  let ok1, d1 = step () in
  let ok2, d2 = step () in
  (ok1 && ok2, d1, d2)

let test_regin_staging () =
  let ok, d1, d2 = regin_staging_scene ~cutoff:0 in
  check "regin (e): neither call conflicts" ok;
  check
    "regin (e): over the cutoff the first call returns after the CHEAP pass and makes no \
     idempotence claim -- v3 still holds every value"
    (d1 = [ 1; 2; 3; 4; 5; 6 ]);
  check
    "regin (e): and the next call, with the cheap pass now saying nothing, runs the \
     matching and takes the Hall interval's INTERIOR out of v3 -- a pruning with no \
     bound move in it at all"
    (d2 = [ 1; 4; 5; 6 ]);
  let ok, d1, d2 = regin_staging_scene ~cutoff:Alldiff.default_cutoff in
  check "regin (e) CONTROL: neither call conflicts at the shipped cutoff" ok;
  check
    "regin (e) CONTROL: at or below the cutoff both stages run in ONE call, which is the \
     branch every model in this suite takes"
    (d1 = [ 1; 4; 5; 6 ] && d2 = [ 1; 4; 5; 6 ])

(* --------------------------------------------------- (f) THE GATE (D-0215) *)

(* The Regin stage keeps a matching across passes and skips a pass that cannot prune
   ([Alldiff.cannot_prune]). Two copies of one random scene, one instance gated and one
   not, receive the same decisions, removals and backtracks; after each, both propagate
   and must agree on the outcome, on every domain and on every trail entry (variable,
   domain after, reason literals). Before each propagate, at stage 1's fixpoint, the
   gate's verdict is held against what the scratch stage then does on the ungated copy:
   "cannot prune" iff it lands nothing and does not fail, i.e. the gate is EXACT, not just
   safe. The backtracks are what exercise a kept matching made stale by the store. *)
let regin_gate_random_scene rnd stats =
  let n = 2 + Random.State.int rnd 5 in
  let boxes =
    List.init n (fun _ ->
        let lo = Random.State.int rnd 4 in
        (lo, lo + 1 + Random.State.int rnd 4))
  in
  let names = List.init n (Printf.sprintf "v%d") in
  let copy gate =
    let e = Encoding.create () in
    List.iter2 (fun n (lo, hi) -> Encoding.declare_int e n ~lo ~hi) names boxes;
    List.iter (Encoding.request_direct e) names;
    let rows = Encoding.add_all_different e names in
    let store = mk_store (List.map2 (fun n (lo, hi) -> (n, lo, hi)) names boxes) in
    let p = Alldiff.make ~gate store e ~rows (List.init n var) in
    sink_proof e;
    (store, p)
  in
  let sa, pa = copy true and sb, pb = copy false in
  let g = match pa.Alldiff.gate with Some g -> g | None -> failwith "D-0215: no gate" in
  let agree () =
    Store.trail_length sa = Store.trail_length sb
    && List.for_all
         (fun i -> Domain.equal (Store.get sa (var i)) (Store.get sb (var i)))
         (List.init n Fun.id)
    && List.for_all
         (fun k ->
           let ea = Store.trail_entry sa k and eb = Store.trail_entry sb k in
           ea.Store.var = eb.Store.var
           && Domain.equal ea.Store.now eb.Store.now
           && Reason.lits ea.Store.reason = Reason.lits eb.Store.reason)
         (List.init (Store.trail_length sa) Fun.id)
  in
  let ok = ref true and live = ref true and steps = ref 0 in
  while !live && !steps < 14 do
    incr steps;
    (match Random.State.int rnd 4 with
    | 0 ->
        Store.new_level sa;
        Store.new_level sb
    | 1 when Store.level sa > 0 ->
        Store.backtrack sa;
        Store.backtrack sb
    | _ ->
        let i = Random.State.int rnd n in
        let d = Store.get sa (var i) in
        if Domain.size d > 1 then (
          let vs = Array.of_list (Domain.to_list d) in
          let v = vs.(Random.State.int rnd (Array.length vs)) in
          ignore (Store.remove sa (var i) v placeholder_pruning : Store.outcome);
          ignore (Store.remove sb (var i) v placeholder_pruning : Store.outcome)));
    let bounds p s =
      match Alldiff.stage_bounds p s ~moved:false with
      | _ -> true
      | exception Alldiff.Found _ -> false
    in
    let ok_a = bounds pa sa in
    let ok_b = bounds pb sb in
    if ok_a <> ok_b then ok := false;
    if not (ok_a && ok_b) then
      if
        (* Both copies run the same stage 1 on the same store, so a conflict here is
           common to both; unwind it the way search would. *)
        Store.level sa = 0
      then live := false
      else (
        Store.backtrack sa;
        Store.backtrack sb)
    else
      let verdict = Alldiff.cannot_prune g pa sa in
      let before = Store.trail_length sb in
      let rb = Alldiff.propagate pb sb in
      let ra = Alldiff.propagate pa sa in
      let scratch_quiet =
        (match rb with Propagator.Fixpoint -> true | Propagator.Conflict _ -> false)
        && Store.trail_length sb = before
      in
      if verdict then incr (fst stats) else incr (snd stats);
      if verdict <> scratch_quiet then ok := false;
      match (ra, rb) with
      | Propagator.Fixpoint, Propagator.Fixpoint -> if not (agree ()) then ok := false
      | Propagator.Conflict _, Propagator.Conflict _ ->
          if not (agree ()) then ok := false;
          if Store.level sa = 0 then live := false
          else (
            Store.backtrack sa;
            Store.backtrack sb)
      | _ -> ok := false
  done;
  !ok && agree ()

(* --------------------------------------- (g) THE QUIET-BOUNDS SKIP (D-0235) *)

(* Stage 1 skips a pass whose bound vector is one a scan once found quiet ([Alldiff.pass]),
   and its scans snapshot lazily. Two copies of one random scene, one with the skip and
   one without ([?quiet:false]), receive the same decisions, bound moves, removals and
   backtracks; both propagate after each and must agree on the outcome, every domain and
   every trail entry (variable, domain after, reason literals). Bound moves are what make
   stage 1 push, so they are drawn as often as removals; the backtracks are what bring a
   bound vector back to one the skip has seen. *)
let quiet_random_scene rnd =
  let n = 2 + Random.State.int rnd 6 in
  let boxes =
    List.init n (fun _ ->
        let lo = Random.State.int rnd 4 in
        (lo, lo + 1 + Random.State.int rnd 5))
  in
  let names = List.init n (Printf.sprintf "v%d") in
  let copy quiet =
    let e = Encoding.create () in
    List.iter2 (fun n (lo, hi) -> Encoding.declare_int e n ~lo ~hi) names boxes;
    List.iter (Encoding.request_direct e) names;
    let rows = Encoding.add_all_different e names in
    let store = mk_store (List.map2 (fun n (lo, hi) -> (n, lo, hi)) names boxes) in
    let p = Alldiff.make ~quiet store e ~rows (List.init n var) in
    sink_proof e;
    (store, p)
  in
  let sa, pa = copy true and sb, pb = copy false in
  let agree () =
    Store.trail_length sa = Store.trail_length sb
    && List.for_all
         (fun i -> Domain.equal (Store.get sa (var i)) (Store.get sb (var i)))
         (List.init n Fun.id)
    && List.for_all
         (fun k ->
           let ea = Store.trail_entry sa k and eb = Store.trail_entry sb k in
           ea.Store.var = eb.Store.var
           && Domain.equal ea.Store.now eb.Store.now
           && Reason.lits ea.Store.reason = Reason.lits eb.Store.reason)
         (List.init (Store.trail_length sa) Fun.id)
  in
  let both f =
    ignore (f sa : Store.outcome);
    ignore (f sb : Store.outcome)
  in
  let ok = ref true and live = ref true and steps = ref 0 in
  while !live && !steps < 16 do
    incr steps;
    (match Random.State.int rnd 5 with
    | 0 ->
        Store.new_level sa;
        Store.new_level sb
    | 1 when Store.level sa > 0 ->
        Store.backtrack sa;
        Store.backtrack sb
    | k ->
        let i = Random.State.int rnd n in
        let d = Store.get sa (var i) in
        if Domain.size d > 1 then
          let vs = Array.of_list (Domain.to_list d) in
          let v = vs.(Random.State.int rnd (Array.length vs)) in
          if k = 2 then both (fun s -> Store.remove s (var i) v placeholder_pruning)
          else if k = 3 && v > Domain.lo d then
            both (fun s -> Store.set_lo s (var i) v placeholder_pruning)
          else if v < Domain.hi d then
            both (fun s -> Store.set_hi s (var i) v placeholder_pruning));
    let ra = Alldiff.propagate pa sa in
    let rb = Alldiff.propagate pb sb in
    match (ra, rb) with
    | Propagator.Fixpoint, Propagator.Fixpoint -> if not (agree ()) then ok := false
    | Propagator.Conflict _, Propagator.Conflict _ ->
        if not (agree ()) then ok := false;
        if Store.level sa = 0 then live := false
        else (
          Store.backtrack sa;
          Store.backtrack sb)
    | _ -> ok := false
  done;
  !ok && agree ()

let test_alldiff_quiet_random () =
  let rnd = Random.State.make [| 235 |] in
  let bad = ref 0 in
  Counters.c.quiet_skips <- 0;
  for _ = 1 to 400 do
    if not (quiet_random_scene rnd) then incr bad
  done;
  check
    (Printf.sprintf
       "alldiff (g) D-0235: over 400 random scenes stage 1 with the quiet-bounds skip \
        prunes exactly what it prunes without it, trail entry for trail entry (%d passes \
        skipped, %d scenes disagreeing)"
       Counters.c.quiet_skips !bad)
    (!bad = 0);
  check "alldiff (g) D-0235: the scenes exercise the skip" (Counters.c.quiet_skips > 100)

(* ------------------------------------------- (h) THE HALL-FREE TEST (D-0242) *)

(* [Alldiff.hall_free] claims to answer, by counting, exactly whether [Alldiff.pass_scan]
   on the same bound vector moves nothing and raises nothing. BAGUETTE_DEBUG checks the
   direction that soundness needs (a [true] is a scan that does nothing); this lane checks
   both, so a test that is merely conservative (never skips) fails here too, and it does
   so on random vectors with ties, fixed variables, over-full and tight intervals and,
   in a quarter of the scenes, a variable repeated in the scope. Each scene: a fresh
   store at level 1, the kept permutations sorted from a scrambled start, the test, then
   the scan itself. *)
let hall_free_scene rnd =
  let n = 1 + Random.State.int rnd 7 in
  let boxes =
    List.init n (fun _ ->
        let lo = Random.State.int rnd 6 in
        (lo, lo + Random.State.int rnd 4))
  in
  let names = List.init n (Printf.sprintf "v%d") in
  let scope =
    List.init n var
    @ if Random.State.int rnd 4 = 0 then [ var (Random.State.int rnd n) ] else []
  in
  let e = Encoding.create () in
  List.iter2 (fun n (lo, hi) -> Encoding.declare_int e n ~lo ~hi) names boxes;
  List.iter (Encoding.request_direct e) names;
  (* D-0374: the rows of the scope [Alldiff.make] is given, the repeat included, as its
     contract says ([rows] is what [Encoding.add_all_different] returned for it): the
     repeat's pair (v, v) has its rows, which a conflict's derivation cites. The rows of
     the distinct names left them out, and under BAGUETTE_DEBUG the agreement check,
     which forces the derivation at the conflict, raised "no model row for v1 <> 5 \/ v1
     <> 5" on every scene whose repeat met a Hall conflict (377 of the 726 repeats). The
     solver never repeats a variable in an alldiff scope (lib/flatzinc/compile.ml
     [post_all_different] passes the distinct ones and posts the repeat as [post_ne]). *)
  let rows =
    Encoding.add_all_different e
      (List.map (fun x -> List.nth names (Baguette_core.Var.to_int x)) scope)
  in
  let store = mk_store (List.map2 (fun n (lo, hi) -> (n, lo, hi)) names boxes) in
  let p = Alldiff.make store e ~rows scope in
  sink_proof e;
  Store.new_level store;
  let nt = Array.length p.Alldiff.terms in
  let lo0 =
    Array.init nt (fun i -> Domain.lo (Store.get store p.Alldiff.terms.(i).Alldiff.x))
  and hi0 =
    Array.init nt (fun i -> Domain.hi (Store.get store p.Alldiff.terms.(i).Alldiff.x))
  in
  let scramble a =
    for i = Array.length a - 1 downto 1 do
      let j = Random.State.int rnd (i + 1) in
      let x = a.(i) in
      a.(i) <- a.(j);
      a.(j) <- x
    done
  in
  let by_lo = Array.init nt Fun.id and by_hi = Array.init nt Fun.id in
  scramble by_lo;
  scramble by_hi;
  Alldiff.sort_by lo0 by_lo;
  Alldiff.sort_by hi0 by_hi;
  let sorted key a =
    let ok = ref true in
    for i = 1 to Array.length a - 1 do
      if key.(a.(i - 1)) > key.(a.(i)) then ok := false
    done;
    !ok
  in
  let free = Alldiff.hall_free ~by_lo ~by_hi lo0 hi0 in
  let quiet =
    match Alldiff.pass_scan p store ~lo0 ~hi0 with
    | moved -> not moved
    | exception Alldiff.Found _ -> false
  in
  (sorted lo0 by_lo && sorted hi0 by_hi && free = quiet, free)

let test_alldiff_hall_free_random () =
  let rnd = Random.State.make [| 242 |] in
  let bad = ref 0 and free = ref 0 and busy = ref 0 in
  for _ = 1 to 3000 do
    let ok, f = hall_free_scene rnd in
    if not ok then incr bad;
    if f then incr free else incr busy
  done;
  check
    (Printf.sprintf
       "alldiff (h) D-0242: over 3000 random bound vectors [hall_free] answers exactly \
        whether a stage 1 scan moves nothing (%d Hall-free, %d not, %d disagreeing)"
       !free !busy !bad)
    (!bad = 0);
  check "alldiff (h) D-0242: the vectors exercise both answers"
    (!free > 500 && !busy > 500)

let test_regin_gate_random () =
  let rnd = Random.State.make [| 215 |] in
  let stats = (ref 0, ref 0) in
  let bad = ref 0 in
  for _ = 1 to 400 do
    if not (regin_gate_random_scene rnd stats) then incr bad
  done;
  check
    (Printf.sprintf
       "regin (f) D-0215: over 400 random scenes the gated stage prunes exactly what the \
        scratch stage prunes, trail entry for trail entry, and the gate is exact (%d \
        skips, %d passes it let through, %d scenes disagreeing)"
       !(fst stats)
       !(snd stats)
       !bad)
    (!bad = 0);
  check "regin (f) D-0215: the scenes exercise both verdicts"
    (!(fst stats) > 100 && !(snd stats) > 100)

(* ------------------------------------------------------- (c)/(d) THE CITATION *)

(* Three variables over 1..4 with 2 and 3 taken out of each by an `int_ne`: three
   variables and two values, so it is the pigeonhole -- but over the value SET {1, 4},
   which is not an interval, so no Hall INTERVAL contains a surplus of variables and
   stage 1 cannot refute it. Every id is read back out of the file. *)
let regin_unsat_src =
  "var 1..4: a;\n\
   var 1..4: b;\n\
   var 1..4: c;\n\
   constraint int_ne(a, 2);\n\
   constraint int_ne(a, 3);\n\
   constraint int_ne(b, 2);\n\
   constraint int_ne(b, 3);\n\
   constraint int_ne(c, 2);\n\
   constraint int_ne(c, 3);\n\
   constraint all_different_int([a, b, c]);\n\
   solve satisfy;\n"

let test_regin_conclusion () =
  let dir = Filename.temp_file "baguette_regin_concl" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let outcome, opb, pbp, minting, text, label =
    alldiff_conclusion_kind dir ~file:"regin_unsat" regin_unsat_src
  in
  check "regin (c): the non-interval pigeonhole is UNSAT" (outcome = Search.Unsat);
  let ls = String.split_on_char '\n' text in
  let regin = last_pol_before ls label in
  (match (minting, regin) with
  | None, _ -> check "regin (d): the conclusion names a line this proof minted" false
  | Some _, None ->
      check "regin (d): a Regin pol precedes the close for the empty clause to rest on"
        false
  | Some close, Some line ->
      check
        "regin (d): `conclusion UNSAT` cites the empty clause (D-0131's root close) and \
         the REGIN derivation -- a pol -- is on the page ahead of it"
        (String.trim (Writer.For_tests.strip_label (String.trim close)) = "rup >= 1 ;"
        && contains_sub ~needle:" pol " (" " ^ String.trim line));
      (* Established, not asserted: the ids the pol cites are looked up, and the ones
         that are one-literal `rup`s are the lines establishing the three variables'
         HOLES -- which is the thing an interval Hall argument never had to cancel. *)
      let rec cited_units seen id =
        if List.mem id seen then (seen, [])
        else
          let seen = id :: seen in
          match unit_rup_of ls id with
          | Some u -> (seen, [ u ])
          | None -> (
              match
                List.find_opt
                  (fun l ->
                    starts_with_str (Printf.sprintf "@c%d pol " id) (String.trim l))
                  ls
              with
              | None -> (seen, [])
              | Some l ->
                  List.fold_left
                    (fun (seen, acc) c ->
                      let seen, us = cited_units seen c in
                      (seen, acc @ us))
                    (seen, [])
                    (pol_cited (String.trim l)))
      in
      let ids = pol_cited (String.trim line) in
      let _, units =
        List.fold_left
          (fun (seen, acc) c ->
            let seen, us = cited_units seen c in
            (seen, acc @ us))
          ([], []) ids
      in
      let sorted = List.sort_uniq String.compare units in
      let want = [ "~a_eq_2"; "~a_eq_3"; "~b_eq_2"; "~b_eq_3"; "~c_eq_2"; "~c_eq_3" ] in
      if sorted <> want then
        Printf.printf "     cited units: %s\n" (String.concat " " sorted);
      check
        "regin (d): and the units it cites really are the lines establishing the six \
         HOLES the counting had to cancel"
        (sorted = want));
  (match (veripb_path (), regin) with
  | None, _ ->
      incr failures;
      Printf.printf
        "FAIL regin (c): veripb not found -- the derivation was NOT checked.\n"
  | Some veripb, Some line ->
      let lab =
        match String.index_opt (String.trim line) ' ' with
        | Some i -> String.sub (String.trim line) 0 i
        | None -> String.trim line
      in
      let run tag pbp =
        let log = Filename.concat dir ("log" ^ tag) in
        let rc =
          Sys.command
            (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
               (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
        in
        let ic = open_in_bin log in
        let out = really_input_string ic (in_channel_length ic) in
        close_in ic;
        (rc, out)
      in
      let rc, out = run "ok" pbp in
      if rc <> 0 then Printf.printf "     checker said: %s\n" (String.trim out);
      check "regin (c): 3.0.2 accepts the Regin derivation the conclusion rests on"
        (rc = 0);
      (* THE BREAK, on the solver's own artefact: the Regin pol is replaced by a tautology
         with its label kept, so every later citation parses and the checker has to
         judge the empty clause without the counting argument under it (D-0131: the
         close is `rup >= 1`, and this derivation is what it rests on). Until D-0131 the
         break SWAPPED one variable's at-least-one line for another's and asserted the
         conclusion's syntactic refusal of its citation; under the root close a swap
         inside the derivation is judged by reverse unit propagation over the whole page,
         where the trace's units can repair it (test_prop.ml's alldiff (b) records the
         same measurement), so the break that still says "this derivation is needed" is
         its absence. Replacing rather than deleting the line is still the rule: a
         dangling label is refused on the GRAMMAR, and a lane that accepted that would be
         reporting a parse error as a judgement (M2-T14). *)
      let broken = Filename.concat dir "regin_unsat_broken.pbp" in
      let oc = open_out broken in
      List.iteri
        (fun i l ->
          let l =
            if starts_with_str (lab ^ " ") (String.trim l) then
              lab ^ " rup +1 a_ge_2 +1 ~a_ge_2 >= 1 ;"
            else l
          in
          if i > 0 then output_char oc '\n';
          output_string oc l)
        ls;
      close_out oc;
      let rc, out = run "bad" broken in
      check "regin (c) BREAK premise: the broken proof differs from the honest one"
        (read_file broken <> text);
      check
        "regin (c) BREAK: with the Regin derivation blanked, the empty clause is rejected"
        (rc <> 0);
      if not (contains_sub ~needle:rup_wording out) then
        Printf.printf "     checker said: %s\n" (String.trim out);
      check
        "regin (c) BREAK: and the rejection is that JUDGEMENT -- the empty clause is no \
         longer implied by reverse unit propagation -- not a parse error"
        (contains_sub ~needle:rup_wording out)
  | _ -> check "regin (c): a Regin pol precedes the close, to break" false);
  Sys.readdir dir
  |> Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ());
  try Sys.rmdir dir with _ -> ()

(* ------------------------------- the routing defect D-0064 bounded and left open ----

   D-0064: "an int_lin_le conflict citing an alldiff entry with NO moved bound would
   still be mis-routed. No shipped model reaches it. lib/core/search.ml:1107."

   This is a model that reaches it, and it is four lines. x and y are declared 1..2, so
   the Hall set {x, y} is at its declared bounds and the derivation has no [Defining] in
   it anywhere; z is pushed to 3..4 and the `z <= 2` row then conflicts, citing z's
   alldiff entry as a [Term]. The old rule looked for a [Clause] or a [Defining], found
   neither, and called the pol closing -- so `conclusion UNSAT` cited a row that is not
   contradicting. Measured with genuinely different binaries: without
   [mixes_currencies] the conclusion cites @c42 and 3.0.2 answers "The constraint with
   ID 42 is not contradicting, as specified by the hint."

   What is asserted is the ROUTE and the verdict, not the id: the conflict's pol adds an
   order-currency .opb row to a direct-currency counting row, so it does not close, and
   D-0022's `rup >= 1` is the honest answer. *)
let regin_mixed_src =
  "var 1..2: x;\n\
   var 1..2: y;\n\
   var 1..4: z;\n\
   constraint all_different_int([x, y, z]);\n\
   constraint int_lin_le([1],[z],2);\n\
   solve satisfy;\n"

let test_regin_mixed_currency () =
  let dir = Filename.temp_file "baguette_regin_mixed" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let outcome, opb, pbp, minting, _, _ =
    alldiff_conclusion_kind dir ~file:"mixed" regin_mixed_src
  in
  check "regin D-0064: the no-moved-bound scene is UNSAT" (outcome = Search.Unsat);
  (match minting with
  | None ->
      check
        "regin D-0064: the conclusion is the D-0022 empty clause, not a pol that does \
         not close"
        false
  | Some line ->
      if not (contains_sub ~needle:"rup >= 1" (String.trim line)) then
        Printf.printf "     conclusion cites: %s\n" (String.trim line);
      check
        "regin D-0064: a conflict mixing an order-currency model row with a counting row \
         is routed the D-0022 way -- `rup >= 1`, not a pol that does not close"
        (contains_sub ~needle:"rup >= 1" (String.trim line)));
  (match veripb_path () with
  | None ->
      incr failures;
      Printf.printf "FAIL regin D-0064: veripb not found -- the proof was NOT checked.\n"
  | Some veripb ->
      let log = Filename.concat dir "log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
      in
      if rc <> 0 then (
        let ic = open_in_bin log in
        let out = really_input_string ic (in_channel_length ic) in
        close_in ic;
        Printf.printf "     checker said: %s\n" (String.trim out));
      check
        "regin D-0064: and 3.0.2 accepts it, where the old routing made it \"not \
         contradicting\""
        (rc = 0));
  Sys.readdir dir
  |> Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ());
  try Sys.rmdir dir with _ -> ()

(* ------------------------------------------------ (c) UNDER A DECISION, at random

   Every lane above reasons at the ROOT, and the branch of [gone] that only a decision
   can reach is the one nothing above touches: a hole punched below level 0, whose unit
   would be FALSE and which is therefore cancelled by [Explanation.clause] carrying that
   hole's own facts. A derivation that is only ever exercised at the root is a derivation
   whose interesting half is untested, and this project's signature failure is a check
   that cannot see its own subject fail.

   So: random scenes big enough that the search has to branch, solved with the proof on,
   every proof handed to 3.0.2, and the verdict cross-checked against brute-force
   enumeration of the declared box. Three things are asserted about the SWEEP itself and
   not only about its cases, because a sweep that reached none of the states it exists
   for is a count of nothing (test_random.ml's own lesson, and GCS's 96% coincidence):
   that some case branched, that some case wrote a hole line below level 0, and that both
   answers occur.

   Domains are five values wide and scopes are four variables (D-0028: the order encoding
   is width-proportional, and `all_different` plus a direct encoding is this project's
   worst width case). The seed is fixed and printed; BAGUETTE_REGIN_CASES resizes it. *)
let regin_sweep_cases () =
  match Option.map int_of_string_opt (Sys.getenv_opt "BAGUETTE_REGIN_CASES") with
  | Some (Some n) when n > 0 -> n
  | _ -> 60

let regin_random_src rnd =
  let n = 5 in
  let lo = 1 and hi = 6 in
  let names = List.init n (fun i -> Printf.sprintf "v%d" i) in
  let decls = List.map (fun nm -> Printf.sprintf "var %d..%d: %s;" lo hi nm) names in
  (* Holes, which are what a decision-level `gone` needs to exist at all. *)
  let nes =
    List.concat
      (List.map
         (fun nm ->
           List.filter_map
             (fun v ->
               if Random.State.int rnd 4 = 0 then
                 Some (Printf.sprintf "constraint int_ne(%s, %d);" nm v)
               else None)
             (List.init (hi - lo - 1) (fun k -> lo + 1 + k)))
         names)
  in
  ignore (List.length nes);
  (* One linear row, so the root fixpoint does not decide everything and the search has
     to guess -- which is the whole point of the lane. *)
  let coeffs = List.map (fun _ -> 1 + Random.State.int rnd 2) names in
  let rhs = 18 + Random.State.int rnd 12 in
  let lin =
    Printf.sprintf "constraint int_lin_le([%s],[%s],%d);"
      (String.concat "," (List.map string_of_int coeffs))
      (String.concat "," names) rhs
  in
  ( String.concat "\n" (decls @ nes)
    ^ Printf.sprintf "\n%s\nconstraint all_different_int([%s]);\nsolve satisfy;\n" lin
        (String.concat ", " names),
    coeffs,
    rhs,
    List.map
      (fun nm ->
        List.filter
          (fun v ->
            not
              (List.exists
                 (fun l -> l = Printf.sprintf "constraint int_ne(%s, %d);" nm v)
                 nes))
          (List.init (hi - lo + 1) (fun k -> lo + k)))
      names )

(* Brute force over the declared box: does any pairwise-distinct tuple satisfy the
   linear row? Read off the model text, not from the propagators (I-S1's discipline). *)
let regin_brute doms coeffs rhs =
  let arr = Array.of_list doms and cs = Array.of_list coeffs in
  let n = Array.length arr in
  let cur = Array.make n 0 in
  let rec go i =
    if i = n then (
      let ok = ref true in
      for a = 0 to n - 1 do
        for b = a + 1 to n - 1 do
          if cur.(a) = cur.(b) then ok := false
        done
      done;
      let sum = ref 0 in
      Array.iteri (fun k v -> sum := !sum + (cs.(k) * v)) cur;
      !ok && !sum <= rhs)
    else
      List.exists
        (fun v ->
          cur.(i) <- v;
          go (i + 1))
        arr.(i)
  in
  go 0

let test_regin_random_proofs () =
  match veripb_path () with
  | None ->
      incr failures;
      Printf.printf "FAIL regin sweep: veripb not found -- NOT ONE proof was checked.\n"
  | Some veripb -> (
      let dir = Filename.temp_file "baguette_regin_sweep" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      let seed = 20260922 in
      let rnd = Random.State.make [| seed |] in
      let n = regin_sweep_cases () in
      let bad_answer = ref [] and bad_proof = ref [] in
      let branched = ref 0 and deep_hole = ref 0 and sat = ref 0 and unsat = ref 0 in
      for i = 0 to n - 1 do
        let src, coeffs, rhs, doms = regin_random_src rnd in
        let file = Printf.sprintf "sweep%d" i in
        let deep_before = Counters.c.deep_hole_cancels in
        let outcome, opb, pbp, _, text, _ = alldiff_conclusion_kind dir ~file src in
        let want = regin_brute doms coeffs rhs in
        (match outcome with Search.Unsat -> incr unsat | _ -> incr sat);
        if want <> (outcome <> Search.Unsat) then bad_answer := src :: !bad_answer;
        (* Did the search branch, and did a hole line get written below level 0? The
           proof itself is the witness: `set_level` steps the writer down a level, and a
           two-literal `~x_ge_v +1 x_ge_(v+1)` rup is a hole claim. *)
        let ls = String.split_on_char '\n' text in
        (* [Writer.set_level] has no rule in 3.0 and leaves `% level N` instead, which is
           the only thing in the file that says where a decision began. *)
        if
          List.exists
            (fun l ->
              starts_with_str "% level " (String.trim l) && String.trim l <> "% level 0")
            ls
        then incr branched;
        let log = Filename.concat dir "log" in
        let rc =
          Sys.command
            (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
               (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
        in
        if rc <> 0 then (
          let ic = open_in_bin log in
          let out = really_input_string ic (in_channel_length ic) in
          close_in ic;
          bad_proof := (src, String.trim out) :: !bad_proof);
        if Counters.c.deep_hole_cancels > deep_before then incr deep_hole;
        Sys.readdir dir
        |> Array.iter (fun f -> try Sys.remove (Filename.concat dir f) with _ -> ())
      done;
      Printf.printf
        "     regin sweep: seed %d, %d cases -- %d SAT, %d UNSAT, %d branched, %d wrote \
         a hole a DECISION punched\n"
        seed n !sat !unsat !branched !deep_hole;
      (match !bad_answer with
      | [] -> ()
      | src :: _ -> Printf.printf "     first wrong answer:\n%s\n" src);
      (match !bad_proof with
      | [] -> ()
      | (src, out) :: _ ->
          Printf.printf "     first rejected proof:\n%s     checker said: %s\n" src out);
      check "regin sweep: the answer agrees with brute force on every case"
        (!bad_answer = []);
      check "regin sweep: 3.0.2 accepts EVERY proof (I-X1)" (!bad_proof = []);
      check
        "regin sweep: the sweep actually branched -- a sweep decided at the root tests \
         nothing about a decision-level hole"
        (!branched > 0);
      check
        "regin sweep: and some case cancelled a hole a DECISION punched -- [gone]'s \
         Clause branch, which nothing at the root can reach"
        (!deep_hole > 0);
      check "regin sweep: both answers occur, so neither arm is untested"
        (!sat > 0 && !unsat > 0);
      try Sys.rmdir dir with _ -> ())

(* ====================================================================== M4-T9

   array_int_maximum / array_int_minimum (lib/core/prop/maxmin.ml, D-0095). The instance
   is the DISJUNCTIVE half, `m <= max_i x_i`; the `m >= x_i` rows are [Linear]'s. Four
   questions, each a different one:

   1. Each rule on a hand-built store: the bound it moves, the clause it cites (C_v,
      literal for literal), the facts on its trace line, and the D-0026 agreement of the
      two halves.
   2. I-P1 / I-P2 / I-P3 and the declared BOUNDS level, by brute force over every
      sub-box of a small scope, for both directions.
   3. The checker: the R3 line is RUP against the posted rows over a SATISFIABLE model
      (D-0053); the same line one unit stronger is refused on the RUP judgement; and the
      same honest line against an .opb holding only the linear rows is refused too --
      which is what makes the per-value rows, and not the ladder, the thing that carries
      hi(m). *)

module Maxmin = Baguette_core.Maxmin
module View = Baguette_core.View

let mm_clause e =
  match Explanation.force e with
  | Explanation.Clause { lits = ls; _ } -> Some ls
  | _ -> None

let mm_entry_of store before v =
  List.find_opt
    (fun (e : Store.entry) -> Var.equal e.Store.var v)
    (List.filteri
       (fun i _ -> i < Store.trail_length store - before)
       (Store.For_tests.trail_entries store))

let mm_make store ~dir m xs =
  Maxmin.make store ~dir
    (View.of_var (var m))
    (List.map (function `V i -> View.of_var (var i) | `C k -> View.const k) xs)

let test_maxmin_rules () =
  let lits ls = String.concat " " (List.map Lit.to_string ls) in
  let scene ~title ~dir ~bounds ~m ~xs ~setup ~pushed ~expect_bound ~clause ~facts =
    let store = mk_store bounds in
    let p = mm_make store ~dir m xs in
    List.iter
      (fun (i, lo, hi) ->
        ignore (Store.set_lo store (var i) lo placeholder_pruning);
        ignore (Store.set_hi store (var i) hi placeholder_pruning))
      setup;
    let before = Store.trail_length store in
    match Maxmin.propagate p store with
    | Propagator.Conflict c -> (
        check (title ^ ": the outcome") (pushed = None);
        match mm_clause c.Store.c_why with
        | Some ls -> check (title ^ ": the conflict cites C_v") (lits ls = clause)
        | None -> check (title ^ ": the conflict is a clause") false)
    | Propagator.Fixpoint -> (
        match pushed with
        | None -> check (title ^ ": expected a conflict") false
        | Some v -> (
            let d = Store.get store (var v) in
            check (title ^ ": the bound moved") (expect_bound d);
            match mm_entry_of store before (var v) with
            | None -> check (title ^ ": an entry was pushed") false
            | Some e ->
                let ex = Store.explanation store e in
                check
                  (title ^ ": the explanation is C_v, literal for literal")
                  (Option.map lits (mm_clause ex) = Some clause);
                check
                  (title ^ ": the trace line's facts are the bounds read")
                  (lits (Reason.lits e.Store.reason) = facts);
                check
                  (title ^ ": D-0026, the reason and the clause agree")
                  (Store.For_tests.agreement_holds store
                     (Reason.because ~concludes:None (Reason.facts e.Store.reason) ex))))
  in
  let b3 = [ ("m", 0, 5); ("a", 0, 5); ("b", 0, 5) ] in
  scene ~title:"maxmin R3 (hi(m) <= max hi(x))" ~dir:Maxmin.Max ~bounds:b3 ~m:0
    ~xs:[ `V 1; `V 2 ]
    ~setup:[ (1, 0, 2); (2, 0, 3) ]
    ~pushed:(Some 0)
    ~expect_bound:(fun d -> Domain.hi d = 3)
    ~clause:"~m_ge_4 a_ge_4 b_ge_4" ~facts:"~a_ge_4 ~b_ge_4";
  scene ~title:"maxmin R4 (the only reacher takes lo(m))" ~dir:Maxmin.Max ~bounds:b3 ~m:0
    ~xs:[ `V 1; `V 2 ]
    ~setup:[ (0, 3, 5); (1, 0, 2) ]
    ~pushed:(Some 2)
    ~expect_bound:(fun d -> Domain.lo d = 3)
    ~clause:"~m_ge_3 a_ge_3 b_ge_3" ~facts:"m_ge_3 ~a_ge_3";
  scene ~title:"maxmin conflict (max hi(x) < lo(m))" ~dir:Maxmin.Max ~bounds:b3 ~m:0
    ~xs:[ `V 1; `V 2 ]
    ~setup:[ (0, 4, 5); (1, 0, 3); (2, 0, 2) ]
    ~pushed:None
    ~expect_bound:(fun _ -> true)
    ~clause:"~m_ge_4 a_ge_4 b_ge_4" ~facts:"";
  (* The mirror through negated views: lo(m) >= min lo(x), and the clause is C_v in the
     mirror, over the BASE's literals -- `~[m <= 1] \/ [a <= 1] \/ [b <= 1]`. *)
  scene ~title:"maxmin minimum R3 (lo(m) >= min lo(x))" ~dir:Maxmin.Min ~bounds:b3 ~m:0
    ~xs:[ `V 1; `V 2 ]
    ~setup:[ (1, 3, 5); (2, 2, 5) ]
    ~pushed:(Some 0)
    ~expect_bound:(fun d -> Domain.lo d = 2)
    ~clause:"m_ge_2 ~a_ge_2 ~b_ge_2" ~facts:"a_ge_2 b_ge_2";
  scene ~title:"maxmin minimum R4" ~dir:Maxmin.Min ~bounds:b3 ~m:0
    ~xs:[ `V 1; `V 2 ]
    ~setup:[ (0, 0, 2); (1, 3, 5) ]
    ~pushed:(Some 2)
    ~expect_bound:(fun d -> Domain.hi d = 2)
    ~clause:"m_ge_3 ~a_ge_3 ~b_ge_3" ~facts:"~m_ge_3 a_ge_3";
  (* A constant operand folds: max(a, 3) never needs a literal for the 3, and with
     a <= 2 the maximum is the constant. C_4 has no literal for it at all. *)
  scene ~title:"maxmin constant operand" ~dir:Maxmin.Max
    ~bounds:[ ("m", 0, 5); ("a", 0, 5) ]
    ~m:0
    ~xs:[ `V 1; `C 3 ]
    ~setup:[ (1, 0, 2) ]
    ~pushed:(Some 0)
    ~expect_bound:(fun d -> Domain.hi d = 3)
    ~clause:"~m_ge_4 a_ge_4" ~facts:"~a_ge_4";
  (* The rows: thresholds [max(dlo m, Lx + 1), min(dhi m, max(Hx + 1, dlo m))]. *)
  let store = mk_store [ ("m", 0, 6); ("a", 1, 3); ("b", 2, 4) ] in
  let p = mm_make store ~dir:Maxmin.Max 0 [ `V 1; `V 2 ] in
  check "maxmin rows: one per threshold 3..5, folded"
    (List.map lits (Maxmin.rows p)
    = [ "~m_ge_3 a_ge_3 b_ge_3"; "~m_ge_4 b_ge_4"; "~m_ge_5" ]);
  let store = mk_store [ ("m", 5, 6); ("a", 1, 3) ] in
  let p = mm_make store ~dir:Maxmin.Max 0 [ `V 1 ] in
  check "maxmin rows: dlo m above every x is the empty clause"
    (List.map lits (Maxmin.rows p) = [ "" ]);
  raises "maxmin: make refuses an empty array" (fun () ->
      ignore (mm_make (mk_store [ ("m", 0, 1) ]) ~dir:Maxmin.Max 0 []))

(* I-P1 (sound), bounds(Z) at the declared level, I-P2 (a second run moves nothing) and
   I-P3 (checking), against the instance's own relation `m <= max x` (resp. >= min), over
   every sub-box of m, a, b in 0..3, for both directions -- 1000 scenes each. *)
let test_maxmin_brute_force () =
  let rel dir mv xv =
    match dir with
    | Maxmin.Max -> mv <= List.fold_left max min_int xv
    | Maxmin.Min -> mv >= List.fold_left min max_int xv
  in
  let boxes =
    List.concat_map (fun lo -> List.init (4 - lo) (fun k -> (lo, lo + k))) [ 0; 1; 2; 3 ]
  in
  let bad = ref 0 and scenes = ref 0 in
  List.iter
    (fun dir ->
      List.iter
        (fun bm ->
          List.iter
            (fun ba ->
              List.iter
                (fun bb ->
                  incr scenes;
                  let box = [| bm; ba; bb |] in
                  let store = mk_store [ ("m", 0, 3); ("a", 0, 3); ("b", 0, 3) ] in
                  let p = mm_make store ~dir 0 [ `V 1; `V 2 ] in
                  Array.iteri
                    (fun i (lo, hi) ->
                      ignore (Store.set_lo store (var i) lo placeholder_pruning);
                      ignore (Store.set_hi store (var i) hi placeholder_pruning))
                    box;
                  let tuples =
                    List.filter
                      (function [ m; a; b ] -> rel dir m [ a; b ] | _ -> false)
                      (cartesian (Array.to_list box))
                  in
                  match Maxmin.propagate p store with
                  | Propagator.Conflict _ -> if tuples <> [] then incr bad
                  | Propagator.Fixpoint -> (
                      let cur = Array.init 3 (fun i -> Store.get store (var i)) in
                      (* I-P1: every surviving tuple of the box is still in the box. *)
                      let inside t =
                        List.for_all2
                          (fun d v -> Domain.lo d <= v && v <= Domain.hi d)
                          (Array.to_list cur) t
                      in
                      if not (List.for_all inside tuples) then incr bad;
                      (* BOUNDS: each bound has a support within the others' intervals. *)
                      Array.iteri
                        (fun i d ->
                          List.iter
                            (fun v ->
                              if
                                not
                                  (List.exists
                                     (fun t -> inside t && List.nth t i = v)
                                     tuples)
                              then incr bad)
                            [ Domain.lo d; Domain.hi d ])
                        cur;
                      (* I-P2. *)
                      let snap = Store.For_tests.snapshot store in
                      match Maxmin.propagate p store with
                      | Propagator.Conflict _ -> incr bad
                      | Propagator.Fixpoint ->
                          if not (Store.For_tests.same_domains store snap) then incr bad))
                boxes)
            boxes)
        boxes)
    [ Maxmin.Max; Maxmin.Min ];
  check
    (Printf.sprintf
       "maxmin I-P1/I-P2/I-P3 and bounds(Z), %d scenes over both directions: no violation"
       !scenes)
    (!bad = 0 && !scenes = 2000)

(* The checker. m, a, b in 0..5 with the posted rows of max(m, [a, b]) and the unit
   facts a <= 2, b <= 3 -- SATISFIABLE (m = 3, a = 0, b = 3), so a RUP line here is not
   vacuous (D-0053, D-0066). [~clauses:false] keeps only the two linear rows. *)
let build_maxmin_r3 ~clauses ~claim dir =
  let e = Encoding.create () in
  List.iter (fun n -> Encoding.declare_int e n ~lo:0 ~hi:5) [ "m"; "a"; "b" ];
  ignore (Encoding.add_int_lin_le e [ (1, "a"); (-1, "m") ] 0 : int);
  ignore (Encoding.add_int_lin_le e [ (1, "b"); (-1, "m") ] 0 : int);
  (if clauses then
     let store = mk_store [ ("m", 0, 5); ("a", 0, 5); ("b", 0, 5) ] in
     let p = mm_make store ~dir:Maxmin.Max 0 [ `V 1; `V 2 ] in
     List.iter
       (fun ls ->
         ignore
           (Encoding.add_constraint e (Opb.ge (List.map (fun l -> (1, l)) ls) 1) : int))
       (Maxmin.rows p));
  ignore (Encoding.add_constraint e (Opb.ge [ (1, Lit.le "a" 2) ] 1) : int);
  ignore (Encoding.add_constraint e (Opb.ge [ (1, Lit.le "b" 3) ] 1) : int);
  let opb = Filename.concat dir "maxmin.opb" and pbp = Filename.concat dir "maxmin.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "m = max(a, b); a <= 2; b <= 3" ] e oc;
  close_out oc;
  let n = Opb.n_checker_constraints (Encoding.For_tests.constraints e) in
  let oc = open_out pbp in
  Printf.fprintf oc
    "pseudo-Boolean proof version 3.0\n\
     f %d ;\n\
     rup %s >= 1 ;\n\
     output NONE ;\n\
     conclusion NONE ;\n\
     end pseudo-Boolean proof ;\n"
    n claim;
  close_out oc;
  (opb, pbp)

let maxmin_rup_refusal =
  "The constraint is not implied by reverse unit propagation (RUP) from core and derived \
   database."

let test_maxmin_veripb () =
  run_veripb ~name:"maxmin R3: hi(m) <= 3 is RUP against the posted rows"
    ~build:(build_maxmin_r3 ~clauses:true ~claim:"+1 ~m_ge_4");
  run_veripb_rejects_saying
    ~name:"maxmin R3 BREAK: hi(m) <= 2, one unit stronger, is refused"
    ~build:(build_maxmin_r3 ~clauses:true ~claim:"+1 ~m_ge_3")
    ~saying:maxmin_rup_refusal;
  run_veripb_rejects_saying
    ~name:"maxmin R3 BREAK: the honest hi(m) <= 3 WITHOUT the per-value rows is refused"
    ~build:(build_maxmin_r3 ~clauses:false ~claim:"+1 ~m_ge_4")
    ~saying:maxmin_rup_refusal
(* ================================================================ M8-bits-encoding-T3

   maxmin's SELECTOR shape (D-0134): over a scope with a bits variable the disjunction is
   one big-M row per operand over `$mxN` plus a clause over the selectors, and every
   pruning is one `pol` that resolves the selector rows (Explanation.Resolve). The scene
   is D-0134 section 1's Model A: m, x in 0..7 and y in 0..3, all on bits, m = max(x, y)
   as two linear rows plus the choice group -- SATISFIABLE, so a line the checker accepts
   here is not accepted for the database's sake (D-0053). Three questions:

   1. Each rule's Resolve derives C_v literal for literal -- the SAME clause the per-value
      twin cites -- with the reason unchanged (D-0026's split) and the agreement holding.
   2. The checker accepts the R3 line written by [Justify.emit_bits_pruning] under a
      decision, its atoms minted by `red` pairs at level 0 (D-0127's rule: under a
      decision), and refuses the same `pol` pinned by the unit claim alone (probe a3) at
      the `ia` wording.
   3. The factless root conflict (probe c1, m in 5..7 over x, y in 0..3) closes to
      `0 >= 1` through the same emitter, and the refutation verifies. *)

let bits_mm_scene ?(root_unsat = false) () =
  let e = Encoding.create () in
  (* Literal widths, for the width lint: Model A, or Model C (m above every operand). *)
  if root_unsat then (
    Encoding.declare_int_bits e "m" ~lo:5 ~hi:7;
    Encoding.declare_int_bits e "x" ~lo:0 ~hi:3)
  else (
    Encoding.declare_int_bits e "m" ~lo:0 ~hi:7;
    Encoding.declare_int_bits e "x" ~lo:0 ~hi:7);
  Encoding.declare_int_bits e "y" ~lo:0 ~hi:3;
  ignore (Encoding.add_int_lin_le e [ (1, "x"); (-1, "m") ] 0 : int);
  ignore (Encoding.add_int_lin_le e [ (1, "y"); (-1, "m") ] 0 : int);
  let decls =
    if root_unsat then [ ("m", 5, 7); ("x", 0, 3); ("y", 0, 3) ]
    else [ ("m", 0, 7); ("x", 0, 7); ("y", 0, 3) ]
  in
  let store = mk_store decls in
  let p =
    Maxmin.make ~shape:`Selector store ~dir:Maxmin.Max
      (View.of_var (var 0))
      [ View.of_var (var 1); View.of_var (var 2) ]
  in
  let rows =
    List.map
      (fun (r : Maxmin.selector_row) ->
        (r.Maxmin.sr_terms, r.Maxmin.sr_big_m, r.Maxmin.sr_rhs))
      (Maxmin.selector_rows p)
  in
  let ids, clause = Encoding.add_choice e ~rows ~pick:(Maxmin.chosen p) in
  Maxmin.attach_selectors p ~rows:ids ~clause;
  (e, store, p, mk_store decls)

let test_bits_maxmin_rules () =
  let sorted ls = List.sort compare (List.map Lit.to_string ls) in
  let resolve_of e =
    match Explanation.force e with
    | Explanation.Resolve { parts; _ } -> Some parts
    | _ -> None
  in
  let scene ~title ~setup ~pushed ~clause ~facts =
    let _, store, p, twin_store = bits_mm_scene () in
    let twin = mm_make twin_store ~dir:Maxmin.Max 0 [ `V 1; `V 2 ] in
    List.iter
      (fun (i, lo, hi) ->
        ignore (Store.set_lo store (var i) lo placeholder_pruning);
        ignore (Store.set_hi store (var i) hi placeholder_pruning))
      setup;
    let before = Store.trail_length store in
    let judge ex ~v =
      match resolve_of ex with
      | None -> check (title ^ ": the justification is a Resolve") false
      | Some parts ->
          check
            (title ^ ": n + 1 parts (one per operand, then the selector clause)")
            (List.length parts = 3);
          let derived = sorted (Justify.For_tests.resolve_clause parts) in
          check (title ^ ": it derives C_v, literal for literal") (derived = clause);
          check
            (title ^ ": ... the very clause the per-value twin cites")
            (Option.map sorted (mm_clause (Maxmin.expl_at twin v)) = Some derived)
    in
    match (Maxmin.propagate p store, pushed) with
    | Propagator.Conflict c, None -> judge c.Store.c_why ~v:5
    | Propagator.Fixpoint, Some (i, v) -> (
        match mm_entry_of store before (var i) with
        | None -> check (title ^ ": an entry was pushed") false
        | Some e ->
            let ex = Store.explanation store e in
            judge ex ~v;
            check
              (title ^ ": the trace line's facts are the bounds read")
              (sorted (Reason.lits e.Store.reason) = facts);
            check
              (title ^ ": D-0026, the reason and the derivation agree")
              (Store.For_tests.agreement_holds store
                 (Reason.because ~concludes:None (Reason.facts e.Store.reason) ex)))
    | _ -> check (title ^ ": the outcome") false
  in
  scene ~title:"bits maxmin R3"
    ~setup:[ (1, 0, 4) ]
    ~pushed:(Some (0, 5))
    ~clause:[ "x_ge_5"; "~m_ge_5" ] ~facts:[ "~x_ge_5" ];
  scene ~title:"bits maxmin R4"
    ~setup:[ (0, 5, 7) ]
    ~pushed:(Some (1, 5))
    ~clause:[ "x_ge_5"; "~m_ge_5" ] ~facts:[ "m_ge_5" ];
  scene ~title:"bits maxmin conflict"
    ~setup:[ (0, 5, 7); (1, 0, 4) ]
    ~pushed:None ~clause:[ "x_ge_5"; "~m_ge_5" ] ~facts:[];
  (* The pick a `sol` lists: the first operand attaining m, here at a TIE. *)
  let _, _, p, _ = bits_mm_scene () in
  let tie = function "m" -> 3 | "x" -> 3 | "y" -> 3 | _ -> 0 in
  let y_only = function "m" -> 3 | "x" -> 1 | "y" -> 3 | _ -> 0 in
  check "bits maxmin: the choice picks the first operand attaining m"
    (Maxmin.chosen p tie = 0 && Maxmin.chosen p y_only = 1);
  raises "bits maxmin: a per-value instance has no selectors to attach" (fun () ->
      Maxmin.attach_selectors
        (mm_make (mk_store [ ("m", 0, 3); ("a", 0, 3) ]) ~dir:Maxmin.Max 0 [ `V 1 ])
        ~rows:[] ~clause:0)

let read_text path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

(* The `ia` line's constraint replaced by [claim], the `pol` kept: probe a3's shape. A
   line is `@cN ia <constraint> : @cM ;`. *)
let replace_ia_claim text claim =
  let rewrite l =
    match String.split_on_char ' ' l with
    | lbl :: "ia" :: _ -> (
        match String.index_opt l ':' with
        | Some k ->
            Printf.sprintf "%s ia %s >= 1 %s" lbl claim
              (String.sub l k (String.length l - k))
        | None -> l)
    | _ -> l
  in
  String.concat "\n" (List.map rewrite (String.split_on_char '\n' text))

let build_bits_mm_r3 ~tamper dir =
  let e, store, p, _ = bits_mm_scene () in
  let opb = Filename.concat dir "bits_mm.opb"
  and pbp = Filename.concat dir "bits_mm.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "m = max(x, y), selector shape, all on bits" ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  (* under a DECISION: the atoms' `red` pairs land at level 0 while the writer is at 1 *)
  Writer.set_level w 1;
  ignore (Store.set_hi store (var 1) 4 placeholder_pruning);
  let before = Store.trail_length store in
  (match Maxmin.propagate p store with
  | Propagator.Fixpoint -> ()
  | _ -> failwith "bits maxmin R3: the scene did not propagate");
  (match mm_entry_of store before (var 0) with
  | None -> failwith "bits maxmin R3: no entry for m"
  | Some en ->
      let _cid, clause =
        Justify.emit_bits_pruning ctx ~origin:"bits maxmin R3"
          ~concludes:en.Store.concludes (Store.explanation store en)
      in
      check "bits maxmin R3: the emitter pins C_5"
        (List.sort compare (List.map Lit.to_string clause) = [ "x_ge_5"; "~m_ge_5" ]));
  Writer.set_level w 0;
  Writer.delete_many w (Writer.live_ids w);
  Writer.conclusion w Writer.No_conclusion;
  close_out oc;
  if tamper then (
    let text = replace_ia_claim (read_text pbp) "+1 ~m_ge_5" in
    let oc = open_out_bin pbp in
    output_string oc text;
    close_out oc);
  (opb, pbp)

let build_bits_mm_root_conflict dir =
  let e, store, p, _ = bits_mm_scene ~root_unsat:true () in
  let opb = Filename.concat dir "bits_mm_c.opb"
  and pbp = Filename.concat dir "bits_mm_c.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "m in 5..7 = max(x, y), x, y in 0..3: UNSAT" ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  (match Maxmin.propagate p store with
  | Propagator.Conflict c ->
      let _cid, clause =
        Justify.emit_bits_pruning ctx ~origin:"bits maxmin root conflict" ~concludes:None
          c.Store.c_why
      in
      check "bits maxmin c1: the factless conflict derives the empty clause" (clause = []);
      let close = Justify.emit ctx (Explanation.clause []) in
      Writer.delete_many w (List.filter (fun id -> id <> close) (Writer.live_ids w));
      Writer.conclusion w (Writer.Unsat (Some close))
  | _ -> failwith "bits maxmin c1: the scene did not conflict");
  close_out oc;
  (opb, pbp)

let bits_mm_ia_refusal =
  "Expected constraint is not syntactically implied by the constraint at the hint."

let test_bits_maxmin_veripb () =
  run_veripb ~name:"bits maxmin R3: the selector-shape pol, under a decision, verifies"
    ~build:(build_bits_mm_r3 ~tamper:false);
  run_veripb_rejects_saying
    ~name:"bits maxmin R3 BREAK: the same pol pinned by the unit ~m_ge_5 (probe a3)"
    ~build:(build_bits_mm_r3 ~tamper:true)
    ~saying:bits_mm_ia_refusal;
  run_veripb ~name:"bits maxmin c1: the factless root conflict refutes the model"
    ~build:build_bits_mm_root_conflict

(* M8-bits-encoding-T3 (D-0134 section 6, D-0130 section 7.4, probe g1): int_lin_ne over
   bits. x in 0..7 and y in 0..3 on bits, x + y <> 5 as Encoding's A/B pair, the instance
   built with the pair's ids. y fixed at 2 removes the INTERIOR value 3 from x: a hole in
   a bits domain, justified by one Resolve of the two halves, whose clause is the
   per-value twin's nogood literal for literal. The emitter's line verifies under a
   decision over this satisfiable model; pinned one literal short it is refused at `ia`. *)
let bits_ne_scene () =
  let e = Encoding.create () in
  Encoding.declare_int_bits e "x" ~lo:0 ~hi:7;
  Encoding.declare_int_bits e "y" ~lo:0 ~hi:3;
  let rows = Encoding.add_int_lin_ne e [ (1, "x"); (1, "y") ] 5 in
  let decls = [ ("x", 0, 7); ("y", 0, 3) ] in
  let store = mk_store decls in
  let p = Ne.make ~rows store [ (1, var 0); (1, var 1) ] 5 in
  let twin_store = mk_store decls in
  let twin = Ne.make twin_store [ (1, var 0); (1, var 1) ] 5 in
  (e, store, p, twin_store, twin)

let bits_ne_hole store p =
  ignore (Store.set_lo store (var 1) 2 placeholder_pruning);
  ignore (Store.set_hi store (var 1) 2 placeholder_pruning);
  let before = Store.trail_length store in
  (match Ne.propagate p store with
  | Propagator.Fixpoint -> ()
  | _ -> failwith "bits ne: the scene did not prune");
  mm_entry_of store before (var 0)

let test_bits_ne_rules () =
  let sorted ls = List.sort compare (List.map Lit.to_string ls) in
  let _, store, p, twin_store, twin = bits_ne_scene () in
  match (bits_ne_hole store p, bits_ne_hole twin_store twin) with
  | Some e, Some te -> (
      check "bits ne: the hole is interior (3 is out, both bounds stay)"
        (let d = Store.get store (var 0) in
         (not (Domain.mem d 3)) && Domain.lo d = 0 && Domain.hi d = 7);
      let ex = Store.explanation store e in
      match
        (Explanation.force ex, Explanation.force (Store.explanation twin_store te))
      with
      | Explanation.Resolve { parts; _ }, Explanation.Clause { lits = twin_lits; _ } ->
          check "bits ne: two parts, the A half and the B half" (List.length parts = 2);
          check "bits ne: the derived clause is the twin's nogood, literal for literal"
            (sorted (Justify.For_tests.resolve_clause parts) = sorted twin_lits
            && sorted twin_lits = [ "x_ge_4"; "y_ge_3"; "~x_ge_3"; "~y_ge_2" ]);
          check "bits ne: D-0026, the reason and the derivation agree"
            (Store.For_tests.agreement_holds store
               (Reason.because ~concludes:None (Reason.facts e.Store.reason) ex))
      | _ -> check "bits ne: a Resolve against the twin's Clause" false)
  | _ -> check "bits ne: both instances pushed an entry for x" false

let build_bits_ne ~tamper dir =
  let e, store, p, _, _ = bits_ne_scene () in
  let opb = Filename.concat dir "bits_ne.opb"
  and pbp = Filename.concat dir "bits_ne.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "x + y <> 5, both on bits" ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  Writer.set_level w 1;
  (match bits_ne_hole store p with
  | None -> failwith "bits ne: no entry for x"
  | Some en ->
      ignore
        (Justify.emit_bits_pruning ctx ~origin:"bits ne hole"
           ~concludes:en.Store.concludes (Store.explanation store en)
          : Writer.cid * Lit.t list));
  Writer.set_level w 0;
  Writer.delete_many w (Writer.live_ids w);
  Writer.conclusion w Writer.No_conclusion;
  close_out oc;
  if tamper then (
    let text = replace_ia_claim (read_text pbp) "+1 ~x_ge_3 +1 x_ge_4 +1 ~y_ge_2" in
    let oc = open_out_bin pbp in
    output_string oc text;
    close_out oc);
  (opb, pbp)

let test_bits_ne_veripb () =
  run_veripb ~name:"bits ne g1: the two-half pol of a hole, under a decision, verifies"
    ~build:(build_bits_ne ~tamper:false);
  run_veripb_rejects_saying ~name:"bits ne BREAK: the same pol pinned one literal short"
    ~build:(build_bits_ne ~tamper:true) ~saying:bits_mm_ia_refusal

(* M8-bits-encoding-T3 continuation (D-0134 section 8, probes r1/r2/n1/r8 of
   bench/bits_spike/probe_t3c.sh): int_eq_reif / int_ne_reif over bits. x in 0..7 and y
   in 0..3 on bits, b a bool (order, width 1), b <-> (x + y = 5) as Encoding's four
   guarded rows, the instance built with A's and B's ids and big-Ms. The two [Clause]
   pieces become one Resolve of the two halves, each carrying the reifier as one more
   term; every clause is the per-value twin's literal for literal. *)
let bits_reif_scene ~positive () =
  let e = Encoding.create () in
  Encoding.declare_int_bits e "x" ~lo:0 ~hi:7;
  Encoding.declare_int_bits e "y" ~lo:0 ~hi:3;
  Encoding.declare_bool e "b";
  let r =
    Encoding.add_int_lin_eq_reif e [ (1, "x"); (1, "y") ] 5 ~reifier:"b" ~pos:positive
  in
  let rows =
    {
      Reif_lin_eq.a_id = r.Encoding.a_id;
      b_id = r.Encoding.b_id;
      big_a = r.Encoding.big_a;
      big_b = r.Encoding.big_b;
    }
  in
  let decls = [ ("x", 0, 7); ("y", 0, 3); ("b", 0, 1) ] in
  let mk ?rows st =
    Reif_lin_eq.make ?rows ~le_id:r.Encoding.le_id ~ge_id:r.Encoding.ge_id
      ~k_le:r.Encoding.k_le ~k_ge:r.Encoding.k_ge ~positive st
      [ (1, var 0); (1, var 1) ]
      5 ~reifier:(var 2)
  in
  let store = mk_store decls and twin_store = mk_store decls in
  (e, store, mk ~rows store, twin_store, mk twin_store)

(* The three scenes: [`Hole] fixes b at the value denying the equality and y = 2, so
   x <> 3 (an interior hole); [`Entail] fixes x = 3, y = 2 and leaves b open, so the
   entailment piece pushes b; [`Conflict] fixes all three with the sum on 5 and b
   denying it. Returns the entry for the pruned variable, or the conflict. *)
let bits_reif_run ~positive scene store p =
  let wrong = if positive then 0 else 1 in
  let fix v k =
    ignore (Store.set_lo store (var v) k placeholder_pruning);
    ignore (Store.set_hi store (var v) k placeholder_pruning)
  in
  (match scene with
  | `Hole ->
      fix 2 wrong;
      fix 1 2
  | `Entail ->
      fix 0 3;
      fix 1 2
  | `Conflict ->
      fix 2 wrong;
      fix 0 3;
      fix 1 2);
  let before = Store.trail_length store in
  match (Reif_lin_eq.propagate p store, scene) with
  | Propagator.Conflict c, `Conflict -> `Conflict c
  | Propagator.Fixpoint, `Hole -> (
      match mm_entry_of store before (var 0) with
      | Some e -> `Entry e
      | None -> failwith "bits reif: no entry for x")
  | Propagator.Fixpoint, `Entail -> (
      match mm_entry_of store before (var 2) with
      | Some e -> `Entry e
      | None -> failwith "bits reif: no entry for b")
  | _ -> failwith "bits reif: the scene did not do what it was built for"

let test_bits_reif_rules () =
  let sorted ls = List.sort compare (List.map Lit.to_string ls) in
  let one ~positive scene ~title ~expect =
    let _, store, p, twin_store, twin = bits_reif_scene ~positive () in
    let got = bits_reif_run ~positive scene store p
    and tgot = bits_reif_run ~positive scene twin_store twin in
    let why, twhy, facts =
      match (got, tgot) with
      | `Entry e, `Entry te ->
          ( Store.explanation store e,
            Store.explanation twin_store te,
            Reason.facts e.Store.reason )
      | `Conflict c, `Conflict tc ->
          (c.Store.c_why, tc.Store.c_why, Reason.facts c.Store.c_reason)
      | _ -> failwith "bits reif: the twin did something else"
    in
    match (Explanation.force why, Explanation.force twhy) with
    | Explanation.Resolve { parts; _ }, Explanation.Clause { lits = twin_lits; _ } ->
        check (title ^ ": two parts, the A half and the B half") (List.length parts = 2);
        check
          (title ^ ": the derived clause is the twin's nogood, literal for literal")
          (sorted (Justify.For_tests.resolve_clause parts) = sorted twin_lits
          && sorted twin_lits = List.sort compare expect);
        check
          (title ^ ": D-0026, the reason and the derivation agree")
          (Store.For_tests.agreement_holds store
             (Reason.because ~concludes:None facts why))
    | _ -> check (title ^ ": a Resolve against the twin's Clause") false
  in
  let hole = [ "x_ge_4"; "y_ge_3"; "~x_ge_3"; "~y_ge_2" ] in
  one ~positive:true `Hole ~title:"bits int_eq_reif r1, the hole at b = 0"
    ~expect:("b_ge_1" :: hole);
  one ~positive:true `Entail ~title:"bits int_eq_reif r2, the entailment pushes b"
    ~expect:("b_ge_1" :: hole);
  one ~positive:true `Conflict ~title:"bits int_eq_reif r8, the all-fixed conflict"
    ~expect:("b_ge_1" :: hole);
  one ~positive:false `Hole ~title:"bits int_ne_reif n1, the hole at b = 1"
    ~expect:("~b_ge_1" :: hole);
  one ~positive:false `Entail ~title:"bits int_ne_reif, the entailment pushes b to 0"
    ~expect:("~b_ge_1" :: hole);
  (* the hole is interior: 3 is out of x, both bounds stay *)
  let _, store, p, _, _ = bits_reif_scene ~positive:true () in
  ignore (bits_reif_run ~positive:true `Hole store p);
  check "bits int_eq_reif r1: the hole is interior"
    (let d = Store.get store (var 0) in
     (not (Domain.mem d 3)) && Domain.lo d = 0 && Domain.hi d = 7)

(* The emitter's line for a scene, under a DECISION (the writer at level 1 while the
   atoms' pairs land at level 0) over the satisfiable model; [tamper] replaces the
   `ia`'s clause by [tamper]'s literals, the `pol` kept. *)
let build_bits_reif ~positive scene ~tamper dir =
  let e, store, p, _, _ = bits_reif_scene ~positive () in
  let opb = Filename.concat dir "bits_reif.opb"
  and pbp = Filename.concat dir "bits_reif.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "b <-> x + y = 5, x and y on bits" ] e oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  Writer.set_level w 1;
  (match bits_reif_run ~positive scene store p with
  | `Entry en ->
      ignore
        (Justify.emit_bits_pruning ctx ~origin:"bits reif" ~concludes:en.Store.concludes
           (Store.explanation store en)
          : Writer.cid * Lit.t list)
  | `Conflict c ->
      ignore
        (Justify.emit_bits_pruning ctx ~origin:"bits reif conflict" ~concludes:None
           c.Store.c_why
          : Writer.cid * Lit.t list));
  Writer.set_level w 0;
  Writer.delete_many w (Writer.live_ids w);
  Writer.conclusion w Writer.No_conclusion;
  close_out oc;
  (match tamper with
  | None -> ()
  | Some claim ->
      let text = replace_ia_claim (read_text pbp) claim in
      let oc = open_out_bin pbp in
      output_string oc text;
      close_out oc);
  (opb, pbp)

let test_bits_reif_veripb () =
  let hole = "+1 ~x_ge_3 +1 x_ge_4 +1 ~y_ge_2 +1 y_ge_3" in
  run_veripb ~name:"bits int_eq_reif r1: the hole's two-half pol, under a decision"
    ~build:(build_bits_reif ~positive:true `Hole ~tamper:None);
  run_veripb_rejects_saying
    ~name:
      "bits int_eq_reif BREAK (probe r3): the hole pinned without the reifier's literal"
    ~build:(build_bits_reif ~positive:true `Hole ~tamper:(Some hole))
    ~saying:bits_mm_ia_refusal;
  run_veripb ~name:"bits int_eq_reif r2: the entailment's pol, under a decision"
    ~build:(build_bits_reif ~positive:true `Entail ~tamper:None);
  run_veripb_rejects_saying
    ~name:"bits int_eq_reif BREAK: the entailment pinned without its claim"
    ~build:(build_bits_reif ~positive:true `Entail ~tamper:(Some hole))
    ~saying:bits_mm_ia_refusal;
  run_veripb ~name:"bits int_eq_reif r8: the all-fixed conflict, under a decision"
    ~build:(build_bits_reif ~positive:true `Conflict ~tamper:None);
  run_veripb ~name:"bits int_ne_reif n1: the hole at b = 1, under a decision"
    ~build:(build_bits_reif ~positive:false `Hole ~tamper:None);
  run_veripb_rejects_saying
    ~name:"bits int_ne_reif BREAK (probe n2): the reifier's literal of the wrong polarity"
    ~build:(build_bits_reif ~positive:false `Hole ~tamper:(Some (hole ^ " +1 b_ge_1")))
    ~saying:bits_mm_ia_refusal

(* ================================================================ M4-T10, D-0096

   cumulative (and disjunctive as its cap = 1 case), lib/core/prop/cumulative.ml.

   Every scene here is HAND-BUILT -- store, encoding, capacity rows, engine -- so none of
   it needs lib/flatzinc/'s dispatch arm, which is a cross-session request this wave.
   Declared widths are single digits and horizons under 10 (D-0028). *)

module Cumulative = Baguette_core.Cumulative
module Cumulative_detect = Baguette_core.Cumulative_detect

(* [tasks] is (variable index, duration, resource). *)
let cumul_scene decls ~cap tasks =
  let e = Encoding.create () in
  List.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) decls;
  let store = mk_store decls in
  let p =
    Cumulative.make store e ~cap
      (List.map (fun (i, d, r) -> (Cumulative.Start (var i), d, r)) tasks)
  in
  (store, e, p)

(* The relation, written as the obvious scan over every integer time and NOT over the
   rows [make] posts -- an oracle phrased in the propagator's own terms could not tell a
   wrong row from a right one. *)
let cumul_holds ~cap tasks (values : int list) =
  let starts = List.map (fun (i, d, r) -> (List.nth values i, d, r)) tasks in
  let lo = List.fold_left (fun a (s, _, _) -> min a s) max_int starts in
  let hi = List.fold_left (fun a (s, d, _) -> max a (s + d)) min_int starts in
  starts = []
  || List.for_all
       (fun t ->
         List.fold_left
           (fun a (s, d, r) -> if s <= t && t < s + d then a + r else a)
           0 starts
         <= cap)
       (List.init (hi - lo) (fun k -> lo + k))

let cumul_random_case rng =
  let n = 2 + Random.State.int rng 3 in
  let cap = 1 + Random.State.int rng 3 in
  let decls =
    List.init n (fun i ->
        let lo = Random.State.int rng 2 in
        (Printf.sprintf "s%d" i, lo, lo + 1 + Random.State.int rng 4))
  in
  let tasks =
    List.init n (fun i -> (i, 1 + Random.State.int rng 3, 1 + Random.State.int rng cap))
  in
  (decls, cap, tasks)

(* I-P1 (no supported value removed) and conflict-only-when-unsat, by brute force over
   the declared box, on 300 seeded scenes -- plus I-P2: a second run at the fixpoint
   changes nothing. The last check is that the scenes PRUNE at all: a soundness harness
   whose propagator never moved a bound would pass vacuously. *)
let test_cumulative_soundness () =
  let rng = Random.State.make [| 9601 |] in
  let unsound = ref [] and refuted_sat = ref [] and not_idem = ref [] in
  let pruned = ref 0 and conflicts = ref 0 in
  for k = 1 to 300 do
    let decls, cap, tasks = cumul_random_case rng in
    let store, _, p = cumul_scene decls ~cap tasks in
    let ranges = List.map (fun (_, lo, hi) -> (lo, hi)) decls in
    let sols = List.filter (cumul_holds ~cap tasks) (cartesian ranges) in
    match Cumulative.propagate p store with
    | Propagator.Conflict _ ->
        incr conflicts;
        if sols <> [] then refuted_sat := k :: !refuted_sat
    | Propagator.Fixpoint ->
        List.iteri
          (fun i (lo, hi) ->
            let d = Store.get store (var i) in
            if Domain.lo d > lo || Domain.hi d < hi then incr pruned;
            for v = lo to hi do
              if List.exists (fun s -> List.nth s i = v) sols && not (Domain.mem d v) then
                unsound := k :: !unsound
            done)
          ranges;
        let snap = Store.For_tests.snapshot store in
        (match Cumulative.propagate p store with
        | Propagator.Fixpoint -> ()
        | Propagator.Conflict _ -> not_idem := k :: !not_idem);
        if not (Store.For_tests.same_domains store snap) then not_idem := k :: !not_idem
  done;
  check "cumulative: I-P1, no supported start value removed (300 scenes)" (!unsound = []);
  check "cumulative: a conflict only where the box has no solution" (!refuted_sat = []);
  check "cumulative: I-P2, a second run at the fixpoint changes nothing" (!not_idem = []);
  check
    (Printf.sprintf "cumulative: the scenes are not vacuous (%d bounds moved, %d refuted)"
       !pruned !conflicts)
    (!pruned > 20 && !conflicts > 5)

(* I-P3: with every start fixed, a conflict iff the assignment overloads some time. The
   declared boxes are the wide ones, so [make] posts its rows over them and the fixing
   comes after, as [test_checking] does for the linear family. *)
let test_cumulative_checking () =
  let rng = Random.State.make [| 9602 |] in
  let wrong = ref [] and violated = ref 0 in
  for k = 1 to 300 do
    let decls, cap, tasks = cumul_random_case rng in
    let store, _, p = cumul_scene decls ~cap tasks in
    let values =
      List.map (fun (_, lo, hi) -> lo + Random.State.int rng (hi - lo + 1)) decls
    in
    List.iteri (fun i v -> ignore (Store.fix store (var i) v placeholder_pruning)) values;
    let holds = cumul_holds ~cap tasks values in
    if not holds then incr violated;
    match Cumulative.propagate p store with
    | Propagator.Conflict _ -> if holds then wrong := k :: !wrong
    | Propagator.Fixpoint -> if not holds then wrong := k :: !wrong
  done;
  check
    (Printf.sprintf
       "cumulative: I-P3, all starts fixed -> conflict iff overloaded (300, %d violated)"
       !violated)
    (!wrong = [] && !violated > 30)

(* The rows [make] posts: only where the may-load exceeds the capacity, over ORDER
   literals only (no `o_it`, no direct encoding), with the clipped ends folded. D-0096's
   four tasks, whose row at t = 2 is quoted there; pinned here by its text. *)
let test_cumulative_rows () =
  let decls = [ ("sA", 0, 4); ("sB", 0, 4); ("sC", 0, 4); ("sD", 0, 6) ] in
  let _, e, _ = cumul_scene decls ~cap:2 [ (0, 3, 2); (1, 2, 1); (2, 2, 1); (3, 2, 1) ] in
  let rows = List.map Opb.constr_to_string (Encoding.For_tests.constraints e) in
  let ladder = 3 + 3 + 3 + 5 in
  check
    (Printf.sprintf "cumulative rows: the ladder plus 7 capacity rows (got %d lines)"
       (List.length rows))
    (List.length rows = ladder + 7);
  let has s = List.exists (fun r -> String.equal (String.trim r) s) rows in
  check "cumulative rows: D-0096's row at t = 2, byte for byte"
    (has
       "+2 sA_ge_3 -1 sB_ge_1 +1 sB_ge_3 -1 sC_ge_1 +1 sC_ge_3 -1 sD_ge_1 +1 sD_ge_3 >= \
        0 ;");
  check "cumulative rows: D-0096's row at t = 3, byte for byte"
    (has
       "-2 sA_ge_1 +2 sA_ge_4 -1 sB_ge_2 +1 sB_ge_4 -1 sC_ge_2 +1 sC_ge_4 -1 sD_ge_2 +1 \
        sD_ge_4 >= -2 ;");
  check "cumulative rows: no direct literal anywhere"
    (not (List.exists (fun r -> contains_sub ~needle:"_eq_" r) rows))

(* The same scene with D-0096's three facts as linear rows, propagated at the root by
   the engine: A's compulsory part [2, 3] at r = 2 = cap pushes D off 2 and then off 3,
   so lo(sD) = 4 -- and NOT 5, which is what the brute force says is the true lower
   bound. Time-table stops there because no compulsory part covers 4; that is what the
   [Checking] tag does not promise, pinned so a stronger rule is a visible change. *)
let test_cumulative_timetable_fixpoint () =
  let decls = [ ("sA", 0, 4); ("sB", 0, 4); ("sC", 0, 4); ("sD", 0, 6) ] in
  let e = Encoding.create () in
  List.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) decls;
  let store = mk_store decls in
  let facts = [ ([ (-1, 0) ], -1); ([ (1, 0) ], 2); ([ (-1, 3) ], -2) ] in
  let lins =
    List.mapi
      (fun k (terms, rhs) ->
        let row =
          Encoding.add_int_lin_le e
            (List.map
               (fun (a, i) ->
                 ( a,
                   let n, _, _ = List.nth decls i in
                   n ))
               terms)
            rhs
        in
        pack_linear ~id:k
          (Linear.make ~row_id:row store (List.map (fun (a, i) -> (a, var i)) terms) rhs))
      facts
  in
  let p =
    Cumulative.make store e ~cap:2
      (List.map
         (fun (i, d, r) -> (Cumulative.Start (var i), d, r))
         [ (0, 3, 2); (1, 2, 1); (2, 2, 1); (3, 2, 1) ])
  in
  let engine =
    Engine.create
      (lins
      @ [
          Propagator.pack ~id:3
            (module Cumulative : Propagator.S with type t = Cumulative.t)
            p;
        ])
  in
  (match Engine.propagate engine store with
  | Engine.Fixpoint -> check "cumulative fixpoint: the D-0096 scene propagates" true
  | _ -> check "cumulative fixpoint: the D-0096 scene propagates" false);
  let d = Store.get store (var 3) in
  check
    (Printf.sprintf "cumulative fixpoint: lo(sD) = 4 by two time-table pushes (got %d)"
       (Domain.lo d))
    (Domain.lo d = 4)

(* D-0321: the row a push or an overload hands to PB conflict analysis
   ([Cumulative.pb_row]), on the 300 seeded scenes of the soundness harness. For every
   trail entry the propagator wrote and for every conflict it reported:

     - the row FOLLOWS from the capacity row it names: at every point of the declared box
       where that .opb row holds, the derived row holds (the clearing is sound, checked
       against the row and not against the propagator's own terms);
     - its first premise IS the .opb's row of that id, term for term;
     - it PROPAGATES the push: under the bounds in force just before the entry, the
       pivot's coefficient exceeds the slack, for the literal at the pushed bound and for
       the literal one rung inside it (the walk onto the pivot);
     - a conflict's row is conflicting under the bounds at the conflict.

   The counts at the end keep it from passing on nothing. *)
let test_cumulative_pb_row () =
  let module Learned = Baguette_core.Learned in
  let default = !Cumulative.row_setting in
  Cumulative.row_setting := Cumulative.Cleared;
  let rng = Random.State.make [| 9601 |] in
  let unsound = ref 0 and weak = ref 0 and drift = ref 0 and missing = ref 0 in
  let auto_bad = ref 0 in
  let pushes = ref 0 and walked = ref 0 and overloads = ref 0 and above_one = ref 0 in
  for _ = 1 to 300 do
    let decls, cap, tasks = cumul_random_case rng in
    let store, e, p = cumul_scene decls ~cap tasks in
    let names = Array.of_list (List.map (fun (n, _, _) -> n) decls) in
    let index_of x =
      let rec go i = if String.equal names.(i) x then i else go (i + 1) in
      go 0
    in
    let box = cartesian (List.map (fun (_, lo, hi) -> (lo, hi)) decls) in
    let constraints = Array.of_list (Encoding.For_tests.constraints e) in
    let lit_at point (l : Lit.t) =
      match l.Lit.v with
      | Lit.Ge (x, k) -> List.nth point (index_of x) >= k = l.Lit.positive
      | _ -> false
    in
    let holds_at point (row : Learned.t) =
      List.fold_left
        (fun acc (tm : Learned.term) ->
          if lit_at point tm.Learned.lit then acc + tm.Learned.coeff else acc)
        0 (Learned.terms row)
      >= Learned.degree row
    in
    let slack bounds (row : Learned.t) =
      List.fold_left
        (fun acc (tm : Learned.term) ->
          let falsified =
            match tm.Learned.lit.Lit.v with
            | Lit.Ge (x, k) ->
                let lo, hi = bounds.(index_of x) in
                if tm.Learned.lit.Lit.positive then hi < k else lo >= k
            | _ -> false
          in
          if falsified then acc else acc + tm.Learned.coeff)
        0 (Learned.terms row)
      - Learned.degree row
    in
    let follows (r : Propagator.pb_row) =
      let row = Learned.of_pb_row r in
      if Learned.degree row > 1 then incr above_one;
      match r.Propagator.r_base with
      | Some { Propagator.b_premises = (lazy (first :: _)); _ } ->
          let mine = Learned.of_pb_row first in
          let c = constraints.(first.Propagator.r_cid - 1) in
          if
            first.Propagator.r_cid <> r.Propagator.r_cid
            || not
                 (String.equal (Learned.to_string mine)
                    (Learned.to_string (Learned.make c.Opb.terms c.Opb.rhs)))
          then incr drift;
          List.iter
            (fun point ->
              if holds_at point mine && not (holds_at point row) then incr unsound)
            box
      | _ -> incr drift
    in
    let bounds_before i =
      let b = Array.of_list (List.map (fun (_, lo, hi) -> (lo, hi)) decls) in
      for j = 0 to i - 1 do
        let en = Store.trail_entry store j in
        b.(Var.to_int en.Store.var) <- (Domain.lo en.Store.now, Domain.hi en.Store.now)
      done;
      b
    in
    let propagates i pivot =
      (* D-0321 section 6: [auto] hands the row to BAGUETTE_PB_ONLY's analysis and to no
         other, and hands it the row [cleared] would. *)
      let q b = { Propagator.q_at = i; q_pivot = Some pivot; q_pb_only = b } in
      Cumulative.row_setting := Cumulative.Auto;
      let on = Cumulative.pb_row p store (q true)
      and off = Cumulative.pb_row p store (q false) in
      Cumulative.row_setting := Cumulative.Cleared;
      let cleared = Cumulative.pb_row p store (q false) in
      if
        Option.is_some off
        || Option.is_some on <> Option.is_some cleared
        ||
        match (on, cleared) with
        | Some a, Some b -> a.Propagator.r_terms <> b.Propagator.r_terms
        | _ -> false
      then incr auto_bad;
      match
        Cumulative.pb_row p store
          { Propagator.q_at = i; q_pivot = Some pivot; q_pb_only = false }
      with
      | None -> incr missing
      | Some r -> (
          follows r;
          let row = Learned.of_pb_row r in
          let sl = slack (bounds_before i) row in
          match
            List.find_opt
              (fun (tm : Learned.term) -> Lit.equal tm.Learned.lit pivot)
              (Learned.terms row)
          with
          | Some tm when sl >= 0 && tm.Learned.coeff > sl -> ()
          | _ -> incr weak)
    in
    match Cumulative.propagate p store with
    | Propagator.Conflict _ -> (
        incr overloads;
        match
          Cumulative.pb_row p store
            { Propagator.q_at = -1; q_pivot = None; q_pb_only = false }
        with
        | None ->
            (* A row whose FIXED load alone overloads it is the model's own
               contradiction, reported at the root with no push behind it. *)
            if p.Cumulative.ground = None && p.Cumulative.overload = None then
              incr missing
        | Some r ->
            follows r;
            if slack (bounds_before (Store.trail_length store)) (Learned.of_pb_row r) >= 0
            then incr weak)
    | Propagator.Fixpoint ->
        for i = 0 to Store.trail_length store - 1 do
          let en = Store.trail_entry store i in
          let x = names.(Var.to_int en.Store.var) in
          let lo0 = Domain.lo en.Store.old and lo1 = Domain.lo en.Store.now in
          let hi0 = Domain.hi en.Store.old and hi1 = Domain.hi en.Store.now in
          incr pushes;
          if lo1 > lo0 then (
            propagates i (Lit.ge x lo1);
            if lo1 > lo0 + 1 then (
              incr walked;
              propagates i (Lit.ge x (lo0 + 1))))
          else (
            propagates i (Lit.le x hi1);
            if hi1 < hi0 - 1 then (
              incr walked;
              propagates i (Lit.le x (hi0 - 1))))
        done
  done;
  check "D-0321: every push and every overload has a row" (!missing = 0);
  check "D-0321 section 6: auto is cleared for BAGUETTE_PB_ONLY's analysis, off otherwise"
    (!auto_bad = 0);
  check "D-0321: the row follows from the capacity row it names, over the declared box"
    (!unsound = 0);
  check "D-0321: its first premise is the .opb row of that id, term for term" (!drift = 0);
  check
    "D-0321: the row propagates its push under the bounds before the entry, and a \
     conflict's row is conflicting"
    (!weak = 0);
  check
    (Printf.sprintf
       "D-0321: not vacuous (%d pushes, %d of them asked one rung inside, %d overloads, \
        %d rows of degree above 1)"
       !pushes !walked !overloads !above_one)
    (!pushes > 100 && !walked > 10 && !overloads > 10 && !above_one > 0);
  Cumulative.row_setting := default

(* D-0332: the Hall row all_different hands PB conflict analysis ([Alldiff.pb_row]) and
   global_cardinality's capacity row ([Gcc.pb_row]), under [scope], [tight] and [hall],
   on 600 seeded scenes compiled from
   FlatZinc, driven by random decisions at levels 1 to 4. For every trail entry the
   instance wrote and every conflict it reported, the row the engine hands the analysis
   ([Engine.row_of], the analysis's own path):

     - HOLDS at every point of the declared box that satisfies the constraint (the row is
       a consequence of the model, whatever the trail);
     - PROPAGATES the entry's literal under the bounds just before the entry (its
       coefficient exceeds the slack), for the literal at the new bound and for the one a
       rung inside it (the walk onto the pivot), and a conflict's row is conflicting;
     - is handed to BAGUETTE_PB_ONLY's analysis only under [auto].

   Whether the derivation ([r_base]) derives the row is the checker's question, asked by
   the model suites under BAGUETTE_PB_ONLY=on. The counts keep it from passing on nothing. *)
let test_d0332_hall_rows () =
  let module Learned = Baguette_core.Learned in
  let module Gcc = Baguette_core.Gcc in
  let a_default = !Alldiff.row_setting and g_default = !Gcc.row_setting in
  let rng = Random.State.make [| 3320 |] in
  let unsound = ref 0 and weak = ref 0 and auto_bad = ref 0 in
  let pushes = Array.make 2 0 and walked = Array.make 2 0 in
  let conflicts = Array.make 2 0 and above_clause = Array.make 2 0 in
  for case = 1 to 600 do
    let fam = case mod 2 in
    let n = 3 + Random.State.int rng 3 in
    let decls =
      List.init n (fun i ->
          let lo = Random.State.int rng 3 in
          (Printf.sprintf "x%d" i, lo, lo + 1 + Random.State.int rng 3))
    in
    let lo_all = List.fold_left (fun m (_, lo, _) -> min m lo) max_int decls in
    let hi_all = List.fold_left (fun m (_, _, hi) -> max m hi) min_int decls in
    (* gcc: a cover of consecutive values, constant counts, and one count variable
       [c] on the first value one case in three. *)
    let cover = List.init (hi_all - lo_all + 1) (fun i -> lo_all + i) in
    (* Counts summing to n where the cover allows it, so most scenes are satisfiable at
       the root and the decisions make the conflicts. *)
    let counts =
      let m = List.length cover in
      let a = Array.make m 0 in
      for _ = 1 to n do
        let j = Random.State.int rng m in
        a.(j) <- a.(j) + 1
      done;
      Array.to_list a
    in
    let var_count = fam = 1 && case mod 3 = 0 in
    let src =
      String.concat ""
        (List.map (fun (x, lo, hi) -> Printf.sprintf "var %d..%d: %s;\n" lo hi x) decls)
      ^ (if var_count then "var 0..2: c;\n" else "")
      ^ (if fam = 0 then
           Printf.sprintf "constraint all_different_int([%s]);\n"
             (String.concat "," (List.map (fun (x, _, _) -> x) decls))
         else
           Printf.sprintf "constraint fzn_global_cardinality([%s],[%s],[%s]);\n"
             (String.concat "," (List.map (fun (x, _, _) -> x) decls))
             (String.concat "," (List.map string_of_int cover))
             (String.concat ","
                (List.mapi
                   (fun j k -> if var_count && j = 0 then "c" else string_of_int k)
                   counts)))
      (* A variable [y] above a random subset of the x (x <= y), so that ONE decision on
         [y] moves several bounds at once and can overfill an interval: alone, a
         domain-consistent constraint never fails after a decision. *)
      ^ Printf.sprintf "var %d..%d: y;\n" lo_all hi_all
      ^ String.concat ""
          (List.init n (fun i ->
               if Random.State.int rng 3 = 0 then ""
               else Printf.sprintf "constraint int_lin_le([1,-1],[x%d,y],0);\n" i))
      ^ "solve satisfy;\n"
    in
    match compile_src src with
    | exception _ -> ()
    | c ->
        (* D-0374: a proof started, as the CLI always does ([sink_proof], M6-T8): under
           BAGUETTE_DEBUG the agreement check forces each alldiff derivation at its push,
           and those cite direct-encoding ids [Encoding.start_proof] mints; without it the
           debug run stopped on "Alldiff: d_fwd has no constraint id". *)
        sink_proof c.Compile.encoding;
        let store = c.Compile.store and engine = c.Compile.engine in
        let names =
          List.map (fun (x, _, _) -> x) decls @ if var_count then [ "c" ] else []
        in
        let index_of x =
          let rec go i = function
            | [] -> -1
            | y :: rest -> if String.equal x y then i else go (i + 1) rest
          in
          go 0 names
        in
        let box =
          cartesian
            (List.map (fun (_, lo, hi) -> (lo, hi)) decls
            @ if var_count then [ (0, 2) ] else [])
        in
        let satisfies point =
          let xs = List.filteri (fun i _ -> i < n) point in
          if fam = 0 then List.length (List.sort_uniq Int.compare xs) = List.length xs
          else
            List.for_all2
              (fun j (v, k) ->
                let k = if var_count && j = 0 then List.nth point n else k in
                List.length (List.filter (( = ) v) xs) = k)
              (List.init (List.length cover) Fun.id)
              (List.combine cover counts)
        in
        let lit_at point (l : Lit.t) =
          match l.Lit.v with
          | Lit.Ge (x, k) -> List.nth point (index_of x) >= k = l.Lit.positive
          | _ -> false
        in
        let holds_at point row =
          List.fold_left
            (fun acc (tm : Learned.term) ->
              if lit_at point tm.Learned.lit then acc + tm.Learned.coeff else acc)
            0 (Learned.terms row)
          >= Learned.degree row
        in
        let bounds_before i =
          let b =
            Array.of_list
              (List.map
                 (fun x ->
                   let d = Store.get store (Option.get (Store.var_named store x)) in
                   (Domain.lo d, Domain.hi d))
                 names)
          in
          (* Every variable's bounds at [i]: the oldest entry at or after [i] on it holds
             them in its [old], otherwise the live domain. *)
          for j = Store.trail_length store - 1 downto i do
            let en = Store.trail_entry store j in
            let k = index_of (Store.name store en.Store.var) in
            if k >= 0 then b.(k) <- (Domain.lo en.Store.old, Domain.hi en.Store.old)
          done;
          b
        in
        let slack bounds row =
          List.fold_left
            (fun acc (tm : Learned.term) ->
              let falsified =
                match tm.Learned.lit.Lit.v with
                | Lit.Ge (x, k) ->
                    let lo, hi = bounds.(index_of x) in
                    if tm.Learned.lit.Lit.positive then hi < k else lo >= k
                | _ -> false
              in
              if falsified then acc else acc + tm.Learned.coeff)
            0 (Learned.terms row)
          - Learned.degree row
        in
        let check_row (r : Propagator.pb_row) =
          let row = Learned.of_pb_row r in
          if
            Learned.degree row > 1
            && List.exists
                 (fun (tm : Learned.term) -> tm.Learned.coeff < Learned.degree row)
                 (Learned.terms row)
          then above_clause.(fam) <- above_clause.(fam) + 1;
          List.iter
            (fun point ->
              if satisfies point && not (holds_at point row) then incr unsound)
            box;
          row
        in
        let ask id q =
          Alldiff.row_setting := Alldiff.Row_auto;
          Gcc.row_setting := Gcc.Row_auto;
          let off =
            Engine.row_of engine store ~query:{ q with Propagator.q_pb_only = false } id
          and on =
            Engine.row_of engine store ~query:{ q with Propagator.q_pb_only = true } id
          in
          if Option.is_some off then incr auto_bad;
          Alldiff.row_setting := Alldiff.Scope;
          Gcc.row_setting := Gcc.Scope;
          let scope = Engine.row_of engine store ~query:q id in
          (match (on, scope) with
          | Some a, Some b when a.Propagator.r_terms = b.Propagator.r_terms -> ()
          | None, None -> ()
          | _ -> incr auto_bad);
          (* The two other settings, held to the same checks. *)
          let other a g =
            Alldiff.row_setting := a;
            Gcc.row_setting := g;
            let r = Engine.row_of engine store ~query:q id in
            Alldiff.row_setting := Alldiff.Scope;
            Gcc.row_setting := Gcc.Scope;
            r
          in
          match scope with
          | None -> []
          | Some r ->
              r
              :: List.filter_map Fun.id
                   [ other Alldiff.Tight Gcc.Tight; other Alldiff.Hall_set Gcc.Hall_set ]
        in
        let ours id =
          Engine.name_of engine id = if fam = 0 then Alldiff.name else Gcc.name
        in
        let decide () =
          let i = Random.State.int rng (n + 2) in
          let name = if i >= n then "y" else Printf.sprintf "x%d" i in
          let x = Option.get (Store.var_named store name) in
          let d = Store.get store x in
          if Domain.lo d < Domain.hi d then (
            Store.new_level store;
            let mid = Domain.lo d + Random.State.int rng (Domain.hi d - Domain.lo d) in
            ignore
              (if Random.State.bool rng then
                 Store.set_hi store x mid
                   (Reason.because ~concludes:None Reason.none
                      (Explanation.decision (Lit.le name mid)))
               else
                 Store.set_lo store x (mid + 1)
                   (Reason.because ~concludes:None Reason.none
                      (Explanation.decision (Lit.ge name (mid + 1))))
                : Store.outcome);
            true)
          else false
        in
        if Engine.propagate engine store = Engine.Fixpoint then (
          let rec dive depth =
            if depth < 4 && (decide () || decide () || decide ()) then
              match Engine.propagate engine store with
              | Engine.Conflict cf -> (
                  if ours cf.Store.c_prop then
                    match
                      ask cf.Store.c_prop
                        { Propagator.q_at = -1; q_pivot = None; q_pb_only = false }
                    with
                    | [] -> ()
                    | rows ->
                        conflicts.(fam) <- conflicts.(fam) + 1;
                        List.iter
                          (fun r ->
                            let row = check_row r in
                            if slack (bounds_before (Store.trail_length store)) row >= 0
                            then incr weak)
                          rows)
              | Engine.Fixpoint -> dive (depth + 1)
          in
          dive 0;
          for i = 0 to Store.trail_length store - 1 do
            let en = Store.trail_entry store i in
            if ours en.Store.prop then
              let x = Store.name store en.Store.var in
              let lo0 = Domain.lo en.Store.old and lo1 = Domain.lo en.Store.now in
              let hi0 = Domain.hi en.Store.old and hi1 = Domain.hi en.Store.now in
              let propagates pivot inside =
                match
                  ask en.Store.prop
                    { Propagator.q_at = i; q_pivot = Some pivot; q_pb_only = false }
                with
                | [] -> ()
                | rows ->
                    pushes.(fam) <- pushes.(fam) + 1;
                    if inside then walked.(fam) <- walked.(fam) + 1;
                    List.iter
                      (fun r ->
                        let row = check_row r in
                        let sl = slack (bounds_before i) row in
                        match
                          List.find_opt
                            (fun (tm : Learned.term) -> Lit.equal tm.Learned.lit pivot)
                            (Learned.terms row)
                        with
                        | Some tm when sl >= 0 && tm.Learned.coeff > sl -> ()
                        | _ -> incr weak)
                      rows
              in
              if lo1 > lo0 then (
                propagates (Lit.ge x lo1) false;
                if lo1 > lo0 + 1 then propagates (Lit.ge x (lo0 + 1)) true)
              else if hi1 < hi0 then (
                propagates (Lit.le x hi1) false;
                if hi1 < hi0 - 1 then propagates (Lit.le x (hi0 - 1)) true)
          done)
  done;
  Alldiff.row_setting := a_default;
  Gcc.row_setting := g_default;
  check "D-0332: every Hall and capacity row holds over the declared box" (!unsound = 0);
  check
    "D-0332: every row propagates its entry's literal under the bounds before it, and a \
     conflict's row is conflicting"
    (!weak = 0);
  check "D-0332: auto hands the row to BAGUETTE_PB_ONLY's analysis only" (!auto_bad = 0);
  check
    (Printf.sprintf
       "D-0332: not vacuous (all_different: %d pushes, %d walked, %d conflicts, %d rows \
        above a clause; gcc: %d, %d, %d, %d)"
       pushes.(0) walked.(0) conflicts.(0) above_clause.(0) pushes.(1) walked.(1)
       conflicts.(1) above_clause.(1))
    (pushes.(0) > 50
    && pushes.(1) > 50
    && walked.(0) > 0
    && conflicts.(0) > 0
    && conflicts.(1) > 0
    && above_clause.(0) > 0
    && above_clause.(1) > 0)

(* D-0359: the row element hands BAGUETTE_PB_ONLY's analysis for a push of its result's
   bound ([Element.pb_row], BAGUETTE_ELEMENT_ROW=on), on 600 seeded scenes compiled from
   FlatZinc: an array_int_element over a random constant array, a result with a random
   declared range, a variable [y] above or below the result, and random decisions at levels
   1 to 4. For every trail entry the instance wrote and every conflict it reported, the row
   the engine hands ([Engine.row_of], the analysis's own path):

     - HOLDS at every point of the declared box of (index, result) that satisfies the
       element (the row is a consequence of the model, whatever the trail);
     - FORCES the entry's literal under the bounds just before the entry: every point
       inside those bounds where the literal is false falsifies the row (over the
       integers: the analysis reads the result's run as one term, its ladder lift), for
       the literal at the new bound and for the one a rung inside it; a conflict's row is
       false at every point inside the bounds at the conflict;
     - is [None] with the switch off and for an analysis other than BAGUETTE_PB_ONLY's.

   Whether [r_base] derives the row is the checker's question, asked by the model suites
   under BAGUETTE_PB_ONLY=on with the switch. The counts keep it from passing on nothing. *)
(* D-0362: the energy rules' rungs are LAZY now ([Cumulative_energy.resolve] records each
   chain and sums them per rung only when a derivation or a handed row's premises ask).
   What the rungs are for, checked over random leftovers and sides: with them, the task's
   axioms and its guards, the leftover CLOSES, i.e. for every value v of the start

     sum_left c [v >= w] + sum_rungs m ([v >= u] - [v >= u + 1]) + sum_axioms m [lit(v)]
       = - g_lo [v >= lo guard] + g_hi [v >= hi guard] + cost

   which is the per-task arithmetic the derivation's `pol` relies on (the header's
   "[resolve] turns what is left of ONE task into a constant and at most two GUARD
   literals"). A rung lost or doubled by the lazy sum breaks it at some v. *)
let test_d0362_lazy_rungs () =
  let rng = Random.State.make [| 362 |] in
  let closes = ref true
  and ordered = ref true
  and rungs_seen = ref 0
  and guarded = ref 0 in
  let ind b = if b then 1 else 0 in
  let holds (l : Lit.t) v =
    match l.Lit.v with Lit.Ge (_, k) -> v >= k = l.Lit.positive | _ -> false
  in
  for _ = 1 to 3000 do
    let dlo = Random.State.int rng 3 in
    let dhi = dlo + 2 + Random.State.int rng 10 in
    let task = { Cumulative.x = Var.of_int 0; name = "s"; dlo; dhi; dur = 1; res = 1 } in
    let s =
      {
        Cumulative.s_task = task;
        s_name = "s";
        s_dlo = dlo;
        s_dhi = dhi;
        s_lo = dlo;
        s_hi = dhi;
        s_lo_root = false;
        s_hi_root = false;
      }
    in
    let left =
      List.filter_map
        (fun w ->
          if Random.State.int rng 3 = 0 then None
          else
            Some
              (w, (1 + Random.State.int rng 5) * if Random.State.bool rng then 1 else -1))
        (List.init (dhi - dlo + 1) (fun i -> dlo + 1 + i))
    in
    (* a side: none, a lifted threshold, or a root bound walked to itself *)
    let side ~low =
      match Random.State.int rng 3 with
      | 0 -> None
      | k ->
          let thr = dlo + Random.State.int rng (dhi - dlo + 1) in
          Some
            {
              Baguette_core.Cumulative_energy.thr;
              onto = (if k = 2 then Some (if low then thr else thr + 1) else None);
              root = k = 2;
              fact = true;
            }
    in
    let low = side ~low:true and high = side ~low:false in
    let p = Baguette_core.Cumulative_energy.resolve s left ~low ~high in
    let rungs = Lazy.force p.Baguette_core.Cumulative_energy.rungs in
    rungs_seen := !rungs_seen + List.length rungs;
    if
      fst p.Baguette_core.Cumulative_energy.g_lo > 0
      || fst p.Baguette_core.Cumulative_energy.g_hi > 0
    then incr guarded;
    let rec asc = function
      | (u1, m1) :: ((u2, _) :: _ as rest) -> m1 > 0 && u1 < u2 && asc rest
      | [ (_, m) ] -> m > 0
      | [] -> true
    in
    if not (asc rungs) then ordered := false;
    let glo, tlo = p.Baguette_core.Cumulative_energy.g_lo
    and ghi, thi = p.Baguette_core.Cumulative_energy.g_hi in
    for v = dlo - 1 to dhi + 2 do
      let lhs =
        List.fold_left (fun a (w, c) -> a + (c * ind (v >= w))) 0 left
        + List.fold_left
            (fun a (u, m) -> a + (m * (ind (v >= u) - ind (v >= u + 1))))
            0 rungs
        + List.fold_left
            (fun a (m, l) -> a + (m * ind (holds l v)))
            0 p.Baguette_core.Cumulative_energy.axioms
      in
      let rhs =
        (-glo * ind (v >= tlo))
        + (ghi * ind (v >= thi))
        + p.Baguette_core.Cumulative_energy.cost
      in
      if lhs <> rhs then closes := false
    done
  done;
  check "D-0362: with its lazy rungs, axioms and guards every task's leftover closes"
    !closes;
  check
    "D-0362: the lazy rungs are ascending, one per rung, each cited a positive number of \
     times"
    !ordered;
  check
    (Printf.sprintf "D-0362: not vacuous (%d rungs over 3000 scenes, %d with a guard)"
       !rungs_seen !guarded)
    (!rungs_seen > 3000 && !guarded > 1000)

let test_d0359_element_rows () =
  let module Learned = Baguette_core.Learned in
  let module Element = Baguette_core.Element in
  let default = !Element.row_on in
  let rng = Random.State.make [| 3590 |] in
  let unsound = ref 0 and weak = ref 0 and gate_bad = ref 0 in
  let pushes = ref 0 and walked = ref 0 and conflicts = ref 0 and above_clause = ref 0 in
  for _case = 1 to 600 do
    Element.row_on := true;
    let n = 3 + Random.State.int rng 4 in
    let values = List.init n (fun _ -> Random.State.int rng 7) in
    let rlo = Random.State.int rng 3 in
    let rhi = rlo + 2 + Random.State.int rng 5 in
    let above = Random.State.bool rng in
    let src =
      Printf.sprintf "var 1..%d: i;\nvar %d..%d: r;\nvar %d..%d: y;\n" n rlo rhi rlo rhi
      ^ Printf.sprintf "constraint array_int_element(i,[%s],r);\n"
          (String.concat "," (List.map string_of_int values))
      ^ (if above then "constraint int_lin_le([1,-1],[r,y],0);\n"
         else "constraint int_lin_le([1,-1],[y,r],0);\n")
      ^ "solve satisfy;\n"
    in
    match compile_src src with
    | exception _ -> ()
    | c ->
        (* D-0374: a proof started, as in [test_d0332_hall_rows] (the same reason: element's
           derivations cite ids [Encoding.start_proof] mints, and BAGUETTE_DEBUG forces them) *)
        sink_proof c.Compile.encoding;
        let store = c.Compile.store and engine = c.Compile.engine in
        let va = Array.of_list values in
        let box = cartesian [ (1, n); (rlo, rhi) ] in
        let satisfies = function [ i; r ] -> va.(i - 1) = r | _ -> false in
        let lit_at point (l : Lit.t) =
          match (l.Lit.v, point) with
          | Lit.Ge ("i", k), [ i; _ ] -> i >= k = l.Lit.positive
          | Lit.Ge ("r", k), [ _; r ] -> r >= k = l.Lit.positive
          | _ -> false
        in
        let holds_at point row =
          List.fold_left
            (fun acc (tm : Learned.term) ->
              if lit_at point tm.Learned.lit then acc + tm.Learned.coeff else acc)
            0 (Learned.terms row)
          >= Learned.degree row
        in
        (* the bounds of i and r just before trail position [at] *)
        let bounds_before at =
          let get x =
            let d = Store.get store (Option.get (Store.var_named store x)) in
            ref (Domain.lo d, Domain.hi d)
          in
          let bi = get "i" and br = get "r" in
          for j = Store.trail_length store - 1 downto at do
            let en = Store.trail_entry store j in
            match Store.name store en.Store.var with
            | "i" -> bi := (Domain.lo en.Store.old, Domain.hi en.Store.old)
            | "r" -> br := (Domain.lo en.Store.old, Domain.hi en.Store.old)
            | _ -> ()
          done;
          (!bi, !br)
        in
        let inside ((ilo, ihi), (clo, chi)) = function
          | [ i; r ] -> ilo <= i && i <= ihi && clo <= r && r <= chi
          | _ -> false
        in
        let check_row (r : Propagator.pb_row) =
          let row = Learned.of_pb_row r in
          if
            Learned.degree row > 1
            && List.exists
                 (fun (tm : Learned.term) -> tm.Learned.coeff < Learned.degree row)
                 (Learned.terms row)
          then incr above_clause;
          List.iter
            (fun point ->
              if satisfies point && not (holds_at point row) then incr unsound)
            box;
          row
        in
        let ask id q =
          let off_pb =
            Engine.row_of engine store ~query:{ q with Propagator.q_pb_only = false } id
          in
          Element.row_on := false;
          let off = Engine.row_of engine store ~query:q id in
          Element.row_on := true;
          if Option.is_some off_pb || Option.is_some off then incr gate_bad;
          Engine.row_of engine store ~query:q id
        in
        let ours id = Engine.name_of engine id = Element.name in
        let decide () =
          let names = [| "i"; "r"; "y" |] in
          let name = names.(Random.State.int rng 3) in
          let x = Option.get (Store.var_named store name) in
          let d = Store.get store x in
          if Domain.lo d < Domain.hi d then (
            Store.new_level store;
            let mid = Domain.lo d + Random.State.int rng (Domain.hi d - Domain.lo d) in
            ignore
              (if Random.State.bool rng then
                 Store.set_hi store x mid
                   (Reason.because ~concludes:None Reason.none
                      (Explanation.decision (Lit.le name mid)))
               else
                 Store.set_lo store x (mid + 1)
                   (Reason.because ~concludes:None Reason.none
                      (Explanation.decision (Lit.ge name (mid + 1))))
                : Store.outcome);
            true)
          else false
        in
        if Engine.propagate engine store = Engine.Fixpoint then (
          let rec dive depth =
            if depth < 4 && (decide () || decide () || decide ()) then
              match Engine.propagate engine store with
              | Engine.Conflict cf -> (
                  if ours cf.Store.c_prop then
                    match
                      ask cf.Store.c_prop
                        { Propagator.q_at = -1; q_pivot = None; q_pb_only = true }
                    with
                    | None -> ()
                    | Some r ->
                        incr conflicts;
                        let row = check_row r in
                        let bb = bounds_before (Store.trail_length store) in
                        if List.exists (fun p -> inside bb p && holds_at p row) box then
                          incr weak)
              | Engine.Fixpoint -> dive (depth + 1)
          in
          dive 0;
          for at = 0 to Store.trail_length store - 1 do
            let en = Store.trail_entry store at in
            if ours en.Store.prop && Store.name store en.Store.var = "r" then
              let lo0 = Domain.lo en.Store.old and lo1 = Domain.lo en.Store.now in
              let hi0 = Domain.hi en.Store.old and hi1 = Domain.hi en.Store.now in
              let forces pivot in_ =
                match
                  ask en.Store.prop
                    { Propagator.q_at = at; q_pivot = Some pivot; q_pb_only = true }
                with
                | None -> ()
                | Some r ->
                    incr pushes;
                    if in_ then incr walked;
                    let row = check_row r in
                    let bb = bounds_before at in
                    if
                      List.exists
                        (fun p -> inside bb p && (not (lit_at p pivot)) && holds_at p row)
                        box
                    then incr weak
              in
              if lo1 > lo0 then (
                forces (Lit.ge "r" lo1) false;
                if lo1 > lo0 + 1 then forces (Lit.ge "r" (lo0 + 1)) true)
              else if hi1 < hi0 then (
                forces (Lit.le "r" hi1) false;
                if hi1 < hi0 - 1 then forces (Lit.le "r" (hi0 - 1)) true)
          done)
  done;
  Element.row_on := default;
  check "D-0359: every element row holds over the declared box" (!unsound = 0);
  check
    "D-0359: every element row forces its entry's literal under the bounds before it, \
     and a conflict's row is false inside the bounds at the conflict"
    (!weak = 0);
  check "D-0359: no row with the switch off or for another analysis" (!gate_bad = 0);
  check
    (Printf.sprintf
       "D-0359: not vacuous (%d pushes, %d walked, %d conflicts, %d rows above a clause)"
       !pushes !walked !conflicts !above_clause)
    (* [filter_index] runs before [filter_result] and removes every position whose value
       is outside the result's domain, so a result push meeting the other bound (the one
       conflict that has a row) is rare; it is counted, not required *)
    (!pushes > 100 && !walked > 10 && !above_clause > 10)

(* D-0372: element's push log ([Element.pb_row]'s record of each result push) is ONE stack
   per store of the LIVE pushes, where D-0359 kept an array per instance indexed by trail
   position (instances times trail length, D-0368 section 7). On 300 seeded scenes of two
   array_int_element sharing their result [r], random decisions, propagations and
   backtracks of one to three levels, and after every step:

     - the stack holds exactly as many records as there are trail entries now on the trail
       in which an element instance moved a bound of [r] (the memory is the live pushes);
     - asked through the analysis's own path ([Engine.row_of], BAGUETTE_PB_ONLY's query),
       the instance that wrote such an entry finds its record (it is not counted
       [rows_unlogged]), and the OTHER instance does not. D-0359's array failed the second
       half: a slot kept the record of a push undone by a backtrack, and with both
       instances moving [r] the other instance's stale slot at the same position passed
       [pb_row]'s check against the entry. The analysis never asks an instance about an
       entry it did not write, so that stale answer never reached a row; here it is what
       pins the live-push invariant across backtracks. *)
let test_d0372_element_log () =
  let module Element = Baguette_core.Element in
  let default = !Element.row_on in
  let rng = Random.State.make [| 3720 |] in
  let count_bad = ref 0 and own_bad = ref 0 and other_bad = ref 0 in
  let checks = ref 0 and asked = ref 0 and live_max = ref 0 and backtracks = ref 0 in
  for _case = 1 to 300 do
    Element.row_on := true;
    let n = 3 + Random.State.int rng 4 in
    let arr () =
      String.concat "," (List.init n (fun _ -> string_of_int (Random.State.int rng 7)))
    in
    let src =
      Printf.sprintf "var 1..%d: i;\nvar 1..%d: j;\nvar 0..6: r;\nvar 0..6: y;\n" n n
      ^ Printf.sprintf "constraint array_int_element(i,[%s],r);\n" (arr ())
      ^ Printf.sprintf "constraint array_int_element(j,[%s],r);\n" (arr ())
      ^ "constraint int_lin_le([1,-1],[r,y],0);\nsolve satisfy;\n"
    in
    match compile_src src with
    | exception _ -> ()
    | c ->
        (* D-0374: a proof started, as in [test_d0332_hall_rows] (the same reason) *)
        sink_proof c.Compile.encoding;
        let store = c.Compile.store and engine = c.Compile.engine in
        let ours id = Engine.name_of engine id = Element.name in
        let elems = List.filter ours (List.init (Engine.n_instances engine) Fun.id) in
        let r = Option.get (Store.var_named store "r") in
        let moves (en : Store.entry) =
          Domain.lo en.Store.now > Domain.lo en.Store.old
          || Domain.hi en.Store.now < Domain.hi en.Store.old
        in
        let unlogged id q =
          let before = !Element.rows_unlogged in
          ignore (Engine.row_of engine store ~query:q id : Propagator.pb_row option);
          !Element.rows_unlogged > before
        in
        let check_now () =
          incr checks;
          let live = ref 0 in
          for at = 0 to Store.trail_length store - 1 do
            let en = Store.trail_entry store at in
            if ours en.Store.prop && Var.equal en.Store.var r && moves en then (
              incr live;
              let pivot =
                if Domain.lo en.Store.now > Domain.lo en.Store.old then
                  Lit.ge "r" (Domain.lo en.Store.now)
                else Lit.le "r" (Domain.hi en.Store.now)
              in
              let q = { Propagator.q_at = at; q_pivot = Some pivot; q_pb_only = true } in
              List.iter
                (fun id ->
                  incr asked;
                  let u = unlogged id q in
                  if id = en.Store.prop && u then incr own_bad;
                  if id <> en.Store.prop && not u then incr other_bad)
                elems)
          done;
          let held = Element.live_pushes store in
          live_max := Int.max !live_max held;
          if held <> !live then incr count_bad
        in
        let decide () =
          let names = [| "i"; "j"; "r"; "y" |] in
          let name = names.(Random.State.int rng 4) in
          let x = Option.get (Store.var_named store name) in
          let d = Store.get store x in
          if Domain.lo d < Domain.hi d then (
            Store.new_level store;
            let mid = Domain.lo d + Random.State.int rng (Domain.hi d - Domain.lo d) in
            ignore
              (if Random.State.bool rng then
                 Store.set_hi store x mid
                   (Reason.because ~concludes:None Reason.none
                      (Explanation.decision (Lit.le name mid)))
               else
                 Store.set_lo store x (mid + 1)
                   (Reason.because ~concludes:None Reason.none
                      (Explanation.decision (Lit.ge name (mid + 1))))
                : Store.outcome);
            true)
          else false
        in
        let back () =
          let k = 1 + Random.State.int rng 3 in
          for _ = 1 to Int.min k (Store.level store) do
            Store.backtrack store
          done;
          incr backtracks;
          check_now ()
        in
        if Engine.propagate engine store = Engine.Fixpoint then (
          check_now ();
          for _step = 1 to 12 do
            if Store.level store > 0 && Random.State.int rng 3 = 0 then back ()
            else if decide () || decide () || decide () then (
              let outcome = Engine.propagate engine store in
              check_now ();
              match outcome with Engine.Conflict _ -> back () | Engine.Fixpoint -> ())
            else if Store.level store > 0 then back ()
          done)
  done;
  Element.row_on := default;
  check
    "D-0372: element's push log holds one record per live result push, after every \
     propagation and every backtrack"
    (!count_bad = 0);
  check "D-0372: every live result push is found by the instance that logged it"
    (!own_bad = 0);
  check "D-0372: no instance finds a push it did not log, nor one a backtrack undid"
    (!other_bad = 0);
  check
    (Printf.sprintf
       "D-0372: not vacuous (%d checks, %d questions, %d backtracks, at most %d live \
        pushes)"
       !checks !asked !backtracks !live_max)
    (!checks > 1000 && !asked > 1000 && !backtracks > 500 && !live_max >= 4)

(* End to end with search, proof and checker. [order] is an input-order phase over the
   variables as listed; the value choice is the scene's. Returns what [run_veripb]
   needs and the outcome, which the caller checks. *)
let cumul_search_case ?(energy = false) dir ~file ~decls ~cap ~tasks ~vars ~value =
  let e = Encoding.create () in
  List.iter (fun (n, lo, hi) -> Encoding.declare_int e n ~lo ~hi) decls;
  let store = mk_store decls in
  let p =
    Cumulative.make store e ~cap
      (List.map (fun (i, d, r) -> (Cumulative.Start (var i), d, r)) tasks)
  in
  let opb = Filename.concat dir (file ^ ".opb") in
  let pbp = Filename.concat dir (file ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ file ] e oc;
  close_out oc;
  let engine =
    Engine.create
      [
        (if energy then
           Propagator.pack ~id:0 ~row_at:(Cumulative.pb_row p)
             (module Baguette_core.Cumulative_energy : Propagator.S
               with type t = Cumulative.t)
             p
         else
           Propagator.pack ~id:0
             (module Cumulative : Propagator.S with type t = Cumulative.t)
             p);
      ]
  in
  let order =
    Search.sequence
      [
        {
          Search.p_vars = Array.of_list (List.map var vars);
          p_var = Search.input_order;
          p_val = value;
        };
      ]
  in
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof e w;
  let ctx = Justify.create ~writer:w ~encoding:e in
  let check_sol asn =
    cumul_holds ~cap tasks (List.mapi (fun i _ -> List.assoc (var i) asn) decls)
  in
  let outcome = Search.solve ~engine ~store ~ctx ~check:check_sol ~order () in
  close_out oc;
  (outcome, opb, pbp, Encoding.For_tests.n_constraints e)

(* The SAT lane: five tasks, cap 2, one task at r = 2 (so the division by r_j does real
   work), searched latest-first so the first guesses are wrong. Found by a seeded
   search over random scenes for one whose proof FAILS when every cumulative derivation
   is replaced by its bare capacity row -- i.e. one whose derivations are load-bearing
   (D-0066/D-0073), measured with a mutant binary on 2026-10-02. *)
let cumul_sat_decls =
  [ ("s0", 0, 2); ("s1", 0, 4); ("s2", 0, 4); ("s3", 0, 3); ("s4", 0, 3) ]

let cumul_sat_tasks = [ (0, 3, 1); (1, 1, 1); (2, 1, 2); (3, 2, 1); (4, 2, 1) ]

(* The UNSAT lane: D-0096's four tasks with the horizon cut to 6, which no packing fits
   (any two-unit task in the three free points covers the middle one). Refuted by the
   capacity alone, under search. *)
let cumul_unsat_decls = [ ("sa", 0, 3); ("sb", 0, 4); ("sc", 0, 4); ("sd", 0, 4) ]
let cumul_unsat_tasks = [ (0, 3, 2); (1, 2, 1); (2, 2, 1); (3, 2, 1) ]

(* A rup line of [pbp] stated ALONE against [opb] (with [n] model constraints): refused
   on the RUP judgement, or accepted, or no checker. *)
let cumul_standalone ~dir ~opb ~n line =
  match veripb_path () with
  | None -> None
  | Some veripb ->
      let p = Filename.concat dir "standalone.pbp" in
      let oc = open_out p in
      Printf.fprintf oc
        "pseudo-Boolean proof version 3.0\n\
         f %d ;\n\
         %s\n\
         output NONE ;\n\
         conclusion NONE ;\n\
         end pseudo-Boolean proof ;\n"
        n line;
      close_out oc;
      let log = Filename.concat dir "standalone.log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote p) (Filename.quote log))
      in
      Some (rc = 0, read_file log)

let test_cumulative_search () =
  let mkdir () =
    let dir = Filename.temp_file "baguette_cumul" "" in
    Sys.remove dir;
    Sys.mkdir dir 0o700;
    dir
  in
  let sat_dir = mkdir () in
  let outcome, opb, pbp, n =
    cumul_search_case sat_dir ~file:"cumul_sat" ~decls:cumul_sat_decls ~cap:2
      ~tasks:cumul_sat_tasks ~vars:[ 3; 4; 2; 1; 0 ] ~value:Search.indomain_max
  in
  check "cumulative search: the SAT lane finds a solution"
    (match outcome with Search.Sat _ -> true | _ -> false);
  (* I-X10's obligation, on this lane's own output: some trace line the solver wrote
     after a cumulative [pol] is REFUSED when stated alone -- so the derivation ahead of
     it is load-bearing -- and the full proof below verifies. Read before [run_veripb],
     which removes its directory. *)
  let ls =
    List.map Writer.For_tests.strip_label (String.split_on_char '\n' (read_file pbp))
  in
  (* Only a rup the derive-ahead path wrote -- the line right after a [pol] -- counts:
     a nogood is refused standalone by design and would make this pass vacuously. *)
  let is_ s l = String.length l > 4 && String.sub l 0 4 = s in
  let rec after_pol = function
    | a :: (b :: _ as rest) ->
        if is_ "pol " a && is_ "rup " b then b :: after_pol rest else after_pol rest
    | _ -> []
  in
  let rups = after_pol ls in
  let refused =
    List.exists
      (fun l ->
        match cumul_standalone ~dir:sat_dir ~opb ~n l with
        | Some (false, log) ->
            contains_sub
              ~needle:
                "not implied by reverse unit propagation (RUP) from core and derived \
                 database"
              log
        | _ -> false)
      rups
  in
  check
    (Printf.sprintf
       "cumulative search: at least one of the SAT lane's %d rup lines is REFUSED \
        standalone, on the RUP judgement (I-X10: the pol ahead of it carries it)"
       (List.length rups))
    refused;
  run_veripb ~name:"cumulative search: the SAT lane's proof verifies" ~build:(fun _ ->
      (opb, pbp));
  let unsat_dir = mkdir () in
  let outcome, opb, pbp, _ =
    cumul_search_case unsat_dir ~file:"cumul_unsat" ~decls:cumul_unsat_decls ~cap:2
      ~tasks:cumul_unsat_tasks ~vars:[ 1; 2; 3; 0 ] ~value:Search.indomain_min
  in
  check "cumulative search: the UNSAT lane is refuted"
    (match outcome with Search.Unsat -> true | _ -> false);
  run_veripb ~name:"cumulative search: the UNSAT lane's refutation verifies"
    ~build:(fun _ -> (opb, pbp))

(* ---------------------------------------------------------------------------
   M25-gap-T3 stage 2 (D-0322): the energy rules of lib/core/prop/cumulative_energy.ml,
   overload checking and edge-finding over the rows the model has.

   (1) The derivation was worked out by hand and checked BEFORE the propagator was
       written. The two hand-written proofs are kept here and checked on every run: an
       overload over [0, 5) of three tasks of duration 2 at capacity 1 with starts at
       most 3, and the edge-finding push of the module's header (z >= 4). A third proof
       claims z >= 5 from the same sum and must be REFUSED, on the checker's wording.
   (2) Soundness by brute force over the declared box, on seeded scenes, at both
       levels: no supported value removed, a conflict only where the box has no
       solution, a second run changes nothing; and the rules are not vacuous (they
       prune or refute where the time-table alone does not).
   (3) Under search, with the proof checked: the scenes with no solution that the
       time-table does not refute at the root, at both levels.
   --------------------------------------------------------------------------- *)
module Cumulative_energy = Baguette_core.Cumulative_energy

let hand_ladder x n =
  String.concat ""
    (List.init (n - 1) (fun k ->
         Printf.sprintf "+1 ~%s_ge_%d +1 %s_ge_%d >= 1 ;\n" x (k + 2) x (k + 1)))

(* Three tasks x, y, z of duration 2 and resource 1 at capacity 1, starts declared 0..5:
   rows 13 to 19 are the capacity rows of t = 0..6 as [Cumulative.make] writes them, and
   rows 20 to 22 say every start is at most 3. *)
let hand_overload_opb =
  "* #variable= 15 #constraint= 22\n" ^ hand_ladder "x" 5 ^ hand_ladder "y" 5
  ^ hand_ladder "z" 5
  ^ "+1 x_ge_1 +1 y_ge_1 +1 z_ge_1 >= 2 ;\n\
     +1 x_ge_2 +1 y_ge_2 +1 z_ge_2 >= 2 ;\n\
     -1 x_ge_1 +1 x_ge_3 -1 y_ge_1 +1 y_ge_3 -1 z_ge_1 +1 z_ge_3 >= -1 ;\n\
     -1 x_ge_2 +1 x_ge_4 -1 y_ge_2 +1 y_ge_4 -1 z_ge_2 +1 z_ge_4 >= -1 ;\n\
     -1 x_ge_3 +1 x_ge_5 -1 y_ge_3 +1 y_ge_5 -1 z_ge_3 +1 z_ge_5 >= -1 ;\n\
     -1 x_ge_4 -1 y_ge_4 -1 z_ge_4 >= -1 ;\n\
     -1 x_ge_5 -1 y_ge_5 -1 z_ge_5 >= -1 ;\n\
     +1 ~x_ge_4 >= 1 ;\n\
     +1 ~y_ge_4 >= 1 ;\n\
     +1 ~z_ge_4 >= 1 ;\n"

(* The rows of [0, 5) summed (line 23), each task's leftover walked onto its guard by
   one rung (25), the three bounds (27): 0 >= 1. *)
let hand_overload_pbp =
  "pseudo-Boolean proof version 3.0\n\
   f 22 ;\n\
   pol 13 14 + 15 + 16 + 17 + ;\n\
   ia +1 x_ge_4 +1 x_ge_5 +1 y_ge_4 +1 y_ge_5 +1 z_ge_4 +1 z_ge_5 >= 1 : 23 ;\n\
   pol 23 4 + 8 + 12 + ;\n\
   ia +2 x_ge_4 +2 y_ge_4 +2 z_ge_4 >= 1 : 25 ;\n\
   pol 25 20 2 * + 21 2 * + 22 2 * + ;\n\
   ia >= 1 : 27 ;\n\
   output NONE ;\n\
   conclusion UNSAT : 28 ;\n\
   end pseudo-Boolean proof ;\n"

(* x, y of duration 2 (starts declared 0..5, rows 21 and 22 say at most 3), z of
   duration 3 (starts 0..6), capacity 1. Rows 14 to 20 are the capacity rows of
   t = 0..6. *)
let hand_ef_opb =
  "* #variable= 16 #constraint= 22\n" ^ hand_ladder "x" 5 ^ hand_ladder "y" 5
  ^ hand_ladder "z" 6
  ^ "+1 x_ge_1 +1 y_ge_1 +1 z_ge_1 >= 2 ;\n\
     +1 x_ge_2 +1 y_ge_2 +1 z_ge_2 >= 2 ;\n\
     -1 x_ge_1 +1 x_ge_3 -1 y_ge_1 +1 y_ge_3 +1 z_ge_3 >= 0 ;\n\
     -1 x_ge_2 +1 x_ge_4 -1 y_ge_2 +1 y_ge_4 -1 z_ge_1 +1 z_ge_4 >= -1 ;\n\
     -1 x_ge_3 +1 x_ge_5 -1 y_ge_3 +1 y_ge_5 -1 z_ge_2 +1 z_ge_5 >= -1 ;\n\
     -1 x_ge_4 -1 y_ge_4 -1 z_ge_3 +1 z_ge_6 >= -1 ;\n\
     -1 x_ge_5 -1 y_ge_5 -1 z_ge_4 >= -1 ;\n\
     +1 ~x_ge_4 >= 1 ;\n\
     +1 ~y_ge_4 >= 1 ;\n"

(* The rows of [0, 5) summed (23). x and y walk onto their guards, z_ge_5 onto the
   conclusion's literal z_ge_4 (rung 12), and z_ge_3, which z <= 3 does not decide,
   leaves by its literal axiom at the cost of 1 (25). The two bounds and one division
   (27): z >= 4. [claim] is the last line's statement. *)
let hand_ef_pbp claim =
  Printf.sprintf
    "pseudo-Boolean proof version 3.0\n\
     f 22 ;\n\
     pol 14 15 + 16 + 17 + 18 + ;\n\
     ia +1 x_ge_4 +1 x_ge_5 +1 y_ge_4 +1 y_ge_5 +1 z_ge_3 +1 z_ge_4 +1 z_ge_5 >= 2 : 23 ;\n\
     pol 23 4 + 8 + 12 + ~z_ge_3 + ;\n\
     ia +2 x_ge_4 +2 y_ge_4 +2 z_ge_4 >= 1 : 25 ;\n\
     pol 25 21 2 * + 22 2 * + 2 d ;\n\
     ia %s >= 1 : 27 ;\n\
     output NONE ;\n\
     conclusion NONE ;\n\
     end pseudo-Boolean proof ;\n"
    claim

let energy_random_case rng =
  let n = 3 + Random.State.int rng 2 in
  let cap = 1 + Random.State.int rng 2 in
  let decls =
    List.init n (fun i ->
        let lo = Random.State.int rng 2 in
        (Printf.sprintf "s%d" i, lo, lo + 1 + Random.State.int rng 5))
  in
  let tasks =
    List.init n (fun i -> (i, 1 + Random.State.int rng 3, 1 + Random.State.int rng cap))
  in
  (decls, cap, tasks)

(* D-0340: the Theta-tree detection names exactly the windows the quadratic scan names
   (overload calls in order, the lower and upper candidates), on random task sets with
   equal starts, zero durations, compulsory parts and a supply less its profile, B, that
   may step down as well as up. *)
let test_cumulative_detect_tree () =
  let rnd = Random.State.make [| 340 |] in
  let bad = ref 0 and with_cand = ref 0 and with_over = ref 0 in
  for case = 1 to 20000 do
    let n = Random.State.int rnd 13 in
    let est = Array.init n (fun _ -> Random.State.int rnd 15) in
    let dur = Array.init n (fun _ -> Random.State.int rnd 7) in
    let lst = Array.init n (fun i -> est.(i) + Random.State.int rnd 6) in
    let lct = Array.init n (fun i -> lst.(i) + dur.(i)) in
    let res = Array.init n (fun _ -> 1 + Random.State.int rnd 4) in
    let free =
      Array.init n (fun i ->
          res.(i) * (dur.(i) - Int.max 0 (est.(i) + dur.(i) - lst.(i))))
    in
    let lo = -2 and hi = 30 in
    let steps = Array.init (hi - lo) (fun _ -> Random.State.int rnd 8 - 2) in
    let pre = Array.make (hi - lo + 1) 0 in
    Array.iteri (fun k s -> pre.(k + 1) <- pre.(k) + s) steps;
    let b x = pre.(Int.max 0 (Int.min (hi - lo) (x - lo))) in
    let inp = { Cumulative_detect.n; est; lct; lst; dur; res; free; b } in
    List.iter
      (fun ef ->
        let calls_s = ref [] and calls_t = ref [] in
        let rs =
          Cumulative_detect.scan inp ~ef
            ~poll:(fun _ -> ())
            ~overload:(fun l u -> calls_s := (l, u) :: !calls_s)
        and rt =
          Cumulative_detect.tree inp ~ef
            ~poll:(fun _ -> ())
            ~overload:(fun l u -> calls_t := (l, u) :: !calls_t)
        in
        if
          ef
          && Array.exists Option.is_some (fst rs)
          && Array.exists Option.is_some (snd rs)
        then incr with_cand;
        if !calls_s <> [] then incr with_over;
        if rs <> rt || !calls_s <> !calls_t then (
          incr bad;
          if !bad <= 3 then
            Printf.printf "  case %d ef=%b: %s\n" case ef (Cumulative_detect.show inp)))
      [ false; true ]
  done;
  (* the test means something only if the cases exercise both rules *)
  Printf.printf "  %d cases with a lower and an upper candidate, %d with an overload\n"
    !with_cand !with_over;
  check "D-0340: the cases exercise the rules" (!with_cand > 1000 && !with_over > 1000);
  check "D-0340: the tree names the scan's windows on 20000 random task sets" (!bad = 0)

let test_cumulative_energy () =
  let write dir name text =
    let p = Filename.concat dir name in
    let oc = open_out p in
    output_string oc text;
    close_out oc;
    p
  in
  (* (1) the hand-written proofs *)
  run_veripb ~name:"D-0322: the hand-written overload derivation verifies"
    ~build:(fun dir ->
      (write dir "ov.opb" hand_overload_opb, write dir "ov.pbp" hand_overload_pbp));
  run_veripb ~name:"D-0322: the hand-written edge-finding derivation verifies (z >= 4)"
    ~build:(fun dir ->
      (write dir "ef.opb" hand_ef_opb, write dir "ef.pbp" (hand_ef_pbp "+1 z_ge_4")));
  run_veripb_rejects_saying
    ~name:"D-0322: the same sum does not give z >= 5, and the checker says so"
    ~build:(fun dir ->
      (write dir "ef.opb" hand_ef_opb, write dir "ef.pbp" (hand_ef_pbp "+1 z_ge_5")))
    ~saying:"not syntactically implied";
  (* (1b) the same scene through the propagator: nothing by the time-table, z >= 4 by
     edge-finding once x and y are at most 3. *)
  let default = !Cumulative_energy.level in
  let scene level =
    Cumulative_energy.level := level;
    let decls = [ ("x", 0, 3); ("y", 0, 3); ("z", 0, 6) ] in
    let store, _, p = cumul_scene decls ~cap:1 [ (0, 2, 1); (1, 2, 1); (2, 3, 1) ] in
    let r = Cumulative_energy.propagate p store in
    (r, Domain.lo (Store.get store (var 2)))
  in
  check "D-0322: the worked scene, time-table alone: no push"
    (scene Cumulative_energy.Timetable = (Propagator.Fixpoint, 0));
  check "D-0322: the worked scene, overload checking alone: no push"
    (scene Cumulative_energy.Overload = (Propagator.Fixpoint, 0));
  check "D-0322: the worked scene, edge-finding: z >= 4"
    (scene Cumulative_energy.Edge_finding = (Propagator.Fixpoint, 4));
  (* (2) soundness by brute force *)
  List.iter
    (fun (level, tag) ->
      Cumulative_energy.level := level;
      let rng = Random.State.make [| 322 |] in
      let unsound = ref 0 and refuted_sat = ref 0 and not_idem = ref 0 in
      let stronger = ref 0 and refutes_more = ref 0 in
      for _ = 1 to 400 do
        let decls, cap, tasks = energy_random_case rng in
        let store, _, p = cumul_scene decls ~cap tasks in
        let tt_store, _, tt_p = cumul_scene decls ~cap tasks in
        let tt = Cumulative.propagate tt_p tt_store in
        let ranges = List.map (fun (_, lo, hi) -> (lo, hi)) decls in
        let sols = List.filter (cumul_holds ~cap tasks) (cartesian ranges) in
        match Cumulative_energy.propagate p store with
        | Propagator.Conflict _ -> (
            if sols <> [] then incr refuted_sat;
            match tt with Propagator.Fixpoint -> incr refutes_more | _ -> ())
        | Propagator.Fixpoint ->
            List.iteri
              (fun i (lo, hi) ->
                let d = Store.get store (var i) in
                let dt = Store.get tt_store (var i) in
                if Domain.lo d > Domain.lo dt || Domain.hi d < Domain.hi dt then
                  incr stronger;
                for v = lo to hi do
                  if List.exists (fun s -> List.nth s i = v) sols && not (Domain.mem d v)
                  then incr unsound
                done)
              ranges;
            let snap = Store.For_tests.snapshot store in
            (match Cumulative_energy.propagate p store with
            | Propagator.Fixpoint -> ()
            | Propagator.Conflict _ -> incr not_idem);
            if not (Store.For_tests.same_domains store snap) then incr not_idem
      done;
      check
        (Printf.sprintf "D-0322 %s: I-P1, no supported start value removed (400 scenes)"
           tag)
        (!unsound = 0);
      check
        (Printf.sprintf "D-0322 %s: a conflict only where the box has no solution" tag)
        (!refuted_sat = 0);
      check
        (Printf.sprintf "D-0322 %s: I-P2, a second run at the fixpoint changes nothing"
           tag)
        (!not_idem = 0);
      check
        (Printf.sprintf
           "D-0322 %s: not vacuous (%d bounds beyond the time-table's, %d scenes refuted \
            that it does not refute)"
           tag !stronger !refutes_more)
        (!refutes_more > 0 && (level = Cumulative_energy.Overload || !stronger > 0)))
    [ (Cumulative_energy.Overload, "overload"); (Cumulative_energy.Edge_finding, "ef") ];
  (* (3) under search, the proof checked. The conflicts are learned from, and with
     BAGUETTE_CUMULATIVE_ROW=cleared PB conflict analysis is handed the window's row of
     an energy inference (D-0321), so the lane runs with and without it. *)
  let default_row = !Cumulative.row_setting in
  List.iter
    (fun (level, row, tag) ->
      Cumulative_energy.level := level;
      Cumulative.row_setting := row;
      let rng = Random.State.make [| 3220 |] in
      let done_ = ref 0 and tried = ref 0 in
      while !done_ < 25 && !tried < 4000 do
        incr tried;
        let decls, cap, tasks = energy_random_case rng in
        let ranges = List.map (fun (_, lo, hi) -> (lo, hi)) decls in
        let unsat = not (List.exists (cumul_holds ~cap tasks) (cartesian ranges)) in
        let tt_store, _, tt_p = cumul_scene decls ~cap tasks in
        let root_open =
          match Cumulative.propagate tt_p tt_store with
          | Propagator.Fixpoint -> true
          | Propagator.Conflict _ -> false
        in
        if unsat && root_open then (
          incr done_;
          let k = !done_ in
          run_veripb
            ~name:
              (Printf.sprintf "D-0322 %s: scene %d refuted under search, proof verified"
                 tag k) ~build:(fun dir ->
              let outcome, opb, pbp, _ =
                cumul_search_case ~energy:true dir ~file:"energy" ~decls ~cap ~tasks
                  ~vars:(List.mapi (fun i _ -> i) decls)
                  ~value:Search.indomain_min
              in
              if outcome <> Search.Unsat then (
                incr failures;
                Printf.printf "FAIL D-0322 %s: scene %d was not refuted\n" tag k);
              (opb, pbp)))
      done;
      check
        (Printf.sprintf "D-0322 %s: 25 scenes with no solution were searched" tag)
        (!done_ = 25))
    [
      (Cumulative_energy.Overload, Cumulative.No_row, "overload");
      (Cumulative_energy.Edge_finding, Cumulative.No_row, "ef");
      (Cumulative_energy.Overload, Cumulative.Cleared, "overload, rows to PB analysis");
      (Cumulative_energy.Edge_finding, Cumulative.Cleared, "ef, rows to PB analysis");
    ];
  Cumulative.row_setting := default_row;
  Cumulative_energy.level := default

(* ---------------------------------------------------------------------------
   M11-complexity-T3 (D-0142, E7): [Linear.propagate] without its two lists

   The run used to build the list of term minima and its [List.combine] with the terms;
   it now keeps the minima in the row's scratch array. [Ref_linear.propagate] is the old
   function, kept here verbatim as the specification, and 3 000 random rows (four
   variables over small boxes that include negatives, coefficients -3..3 with zeros,
   every right-hand side from infeasible to slack) are run through both from the same
   narrowed store: same outcome, same conflict reason, same trail with the same reasons. *)
module Ref_linear = struct
  open Linear

  let propagate (t : Linear.t) store =
    let mins = List.map (fun tm -> term_min store tm) (Linear.terms t) in
    let total_min = Checked.sum mins in
    let slack = Checked.sub t.rhs total_min in
    if slack < 0 then
      let snaps = row_snaps store t.arr ~exclude:None in
      Propagator.Conflict
        (Store.conflict store
           (justified_of_snaps ~concludes:None (base_explanation t) snaps 1))
    else
      let result = ref Propagator.Fixpoint in
      let conflict = ref None in
      let cross_conflict (tm : term) snaps =
        let opposite_fact = opposite_bound_fact store tm in
        conflict :=
          Some
            (Store.conflict store
               (Reason.because ~concludes:None
                  (List.map fact_of_snap snaps @ [ opposite_fact ])
                  (explain_cross_conflict ~base:(base_explanation t) ~snaps ~crossed:tm
                     ~name:(Store.name store tm.x)
                     ~opposite_value:(Reason.fact_value opposite_fact)
                     ~opposite:(opposite_rests_on store tm))))
      in
      List.iteri
        (fun idx ((tm : term), m) ->
          if Option.is_none !conflict && tm.coeff <> 0 then
            let max_term = Checked.add m slack in
            let d = Store.get store tm.x in
            if tm.coeff > 0 then (
              let new_hi = floordiv max_term tm.coeff in
              if new_hi < Domain.hi d then
                let h = Store.history store in
                let exclude = Some idx in
                let concludes =
                  Some
                    (Reason.at_most ~name:(Store.name store tm.x) ~decl:tm.decl_hi new_hi)
                in
                let j =
                  justified_at ~concludes (base_explanation t) h t.arr ~exclude tm.coeff
                in
                match Store.set_hi store tm.x new_hi j with
                | Store.Conflict _ -> cross_conflict tm (row_snaps_at h t.arr ~exclude)
                | Store.Changed | Store.Unchanged -> ())
            else
              let new_lo = ceildiv max_term tm.coeff in
              if new_lo > Domain.lo d then
                let h = Store.history store in
                let exclude = Some idx in
                let divisor = Checked.neg tm.coeff in
                let concludes =
                  Some
                    (Reason.at_least ~name:(Store.name store tm.x) ~decl:tm.decl_lo new_lo)
                in
                let j =
                  justified_at ~concludes (base_explanation t) h t.arr ~exclude divisor
                in
                match Store.set_lo store tm.x new_lo j with
                | Store.Conflict _ -> cross_conflict tm (row_snaps_at h t.arr ~exclude)
                | Store.Changed | Store.Unchanged -> ())
        (List.combine (Linear.terms t) mins);
      (match !conflict with Some c -> result := Propagator.Conflict c | None -> ());
      !result
end

let test_linear_scratch () =
  print_endline
    "\n-- M11-complexity-T3 (D-0142, E7): Linear.propagate without its two lists";
  let bounds = [ ("a", -3, 4); ("b", 0, 5); ("c", -2, 2); ("d", 1, 6) ] in
  let rng = Random.State.make [| 0x0142; 7 |] in
  let observe store r =
    let out =
      match r with
      | exception e -> "raised " ^ Printexc.to_string e
      | Propagator.Fixpoint -> "fix"
      | Propagator.Conflict c -> "conflict " ^ Reason.to_string c.Store.c_reason
    in
    let trail =
      List.init (Store.trail_length store) (fun i ->
          let e = Store.trail_entry store i in
          Printf.sprintf "%d:%d..%d:%s" (Var.to_int e.Store.var) (Domain.lo e.Store.now)
            (Domain.hi e.Store.now)
            (Reason.to_string e.Store.reason))
    in
    (out, trail)
  in
  let trials = 3000 and same = ref 0 and prunes = ref 0 and conflicts = ref 0 in
  for _ = 1 to trials do
    let raw =
      List.filter_map
        (fun i ->
          if Random.State.int rng 4 = 0 then None
          else Some (Random.State.int rng 7 - 3, var i))
        [ 0; 1; 2; 3 ]
    in
    let rhs = Random.State.int rng 21 - 8 in
    let narrow () =
      let s = mk_store bounds in
      Store.new_level s;
      List.iteri
        (fun i (_, lo, hi) ->
          let lo' = lo + Random.State.int rng (hi - lo + 1) in
          let hi' = lo' + Random.State.int rng (hi - lo' + 1) in
          ignore (Store.set_lo s (var i) lo' placeholder_pruning);
          ignore (Store.set_hi s (var i) hi' placeholder_pruning))
        bounds;
      s
    in
    let st = Random.State.copy rng in
    let s1 = narrow () in
    let s2 =
      (* the same narrowing, replayed from the saved generator state *)
      let s = mk_store bounds in
      Store.new_level s;
      List.iteri
        (fun i (_, lo, hi) ->
          let lo' = lo + Random.State.int st (hi - lo + 1) in
          let hi' = lo' + Random.State.int st (hi - lo' + 1) in
          ignore (Store.set_lo s (var i) lo' placeholder_pruning);
          ignore (Store.set_hi s (var i) hi' placeholder_pruning))
        bounds;
      s
    in
    let base = Store.trail_length s1 in
    let row = Linear.make ~row_id:1 (mk_store bounds) raw rhs in
    let got = observe s1 (Linear.propagate row s1) in
    let want = observe s2 (Ref_linear.propagate row s2) in
    if got = want then incr same;
    match want with
    | o, _ when String.length o > 8 && String.sub o 0 8 = "conflict" -> incr conflicts
    | _, tr when List.length tr > base -> incr prunes
    | _ -> ()
  done;
  check
    (Printf.sprintf
       "E7: %d random rows, the scratch-array run and the list run show the same outcome \
        and trail"
       trials)
    (!same = trials);
  check (Printf.sprintf "E7: ...%d of them prune (> 300)" !prunes) (!prunes > 300);
  check (Printf.sprintf "E7: ...%d of them conflict (> 300)" !conflicts) (!conflicts > 300)

(* ===================================================== M20-pernode-T3 (D-0212)

   A row that passes D-0212's precondition runs in plain [+], [*], [/]; one that does not
   keeps every operation checked. The precondition is M1-T23's cap on the row's magnitude
   M = |c| + sum_i |a_i| * max(|lo_i|, |hi_i|) over the bounds [make] froze. Pinned here
   AT the boundary, with coefficients near the cap and negative bounds:

   - for each row, the precondition's verdict: M = limit is in range, M = limit + 1 is not
     ([Linear.in_range]);
   - on both sides, the run is EXACT: the bounds it leaves are the brute-force bounds of
     the row's solutions (one linear row's bounds propagation is exact on its own box),
     and a conflict is reported iff there is no solution. The brute force evaluates in
     [Checked], so it cannot wrap in agreement with the propagator;
   - on both sides, [Linear.propagate] and [Ref_linear.propagate] (the checked
     specification) give the same outcome and trail, from the declared box and from a
     narrowed one (the premise: live bounds inside the frozen ones).

   Each coefficient set is run at rhs = +-(limit - S) (M = limit) and +-(limit - S + 1)
   (M = limit + 1), S being sum_i |a_i| * B_i. *)
let test_linear_in_range () =
  print_endline "\n-- M20-pernode-T3 (D-0212): plain arithmetic for rows in range";
  let l = Checked.limit in
  let sets =
    [
      ("a = limit/4 on [-3,2], 1 on [-1,4]", [ l / 4; 1 ], [ (-3, 2); (-1, 4) ]);
      ( "mixed signs, all-negative and straddling bounds",
        [ -(l / 16); l / 32; 7 ],
        [ (-4, -1); (-2, 3); (-5, 5) ] );
      ("one term, a = limit/2 on [-1,1]", [ l / 2 ], [ (-1, 1) ]);
      ( "two negative coefficients on negative boxes",
        [ -(l / 8); -(l / 8) ],
        [ (-3, -1); (-2, -1) ] );
      ( "a zero coefficient and a fixed-at-0 term",
        [ l / 3; 0; max_int / 2 ],
        [ (-2, 1); (-9, 9); (0, 0) ] );
    ]
  in
  let observe store r =
    let out =
      match r with
      | exception e -> "raised " ^ Printexc.to_string e
      | Propagator.Fixpoint -> "fix"
      | Propagator.Conflict c -> "conflict " ^ Reason.to_string c.Store.c_reason
    in
    let trail =
      List.init (Store.trail_length store) (fun i ->
          let e = Store.trail_entry store i in
          Printf.sprintf "%d:%d..%d:%s" (Var.to_int e.Store.var) (Domain.lo e.Store.now)
            (Domain.hi e.Store.now)
            (Reason.to_string e.Store.reason))
    in
    (out, trail)
  in
  let rows = ref 0 and inside = ref 0 and outside = ref 0 and exact = ref 0 in
  let same = ref 0 and narrowed_same = ref 0 and pruned = ref 0 and conflicted = ref 0 in
  List.iter
    (fun (what, coeffs, ranges) ->
      let s =
        List.fold_left2
          (fun acc a (lo, hi) ->
            Checked.add acc (Checked.mul (abs a) (max (abs lo) (abs hi))))
          0 coeffs ranges
      in
      let bounds =
        List.mapi (fun i (lo, hi) -> (Printf.sprintf "x%d" i, lo, hi)) ranges
      in
      let raw = List.mapi (fun i a -> (a, var i)) coeffs in
      List.iter
        (fun (rhs, want_in) ->
          incr rows;
          let name = Printf.sprintf "D-0212 %s, rhs %d" what rhs in
          let m =
            Checked.row_magnitude
              (List.map2 (fun a (lo, hi) -> (a, lo, hi)) coeffs ranges)
              rhs
          in
          check
            (name ^ ": M is the intended side of the cap")
            (m = Some (if want_in then l else l + 1));
          let row = Linear.make ~row_id:1 (mk_store bounds) raw rhs in
          check
            (name ^ ": in_range is the precondition's verdict")
            (Linear.in_range row = want_in);
          if want_in then incr inside else incr outside;
          (* exact, against the brute force *)
          let sols =
            List.filter
              (fun xs ->
                List.fold_left2
                  (fun acc a x -> Checked.add acc (Checked.mul a x))
                  0 coeffs xs
                <= rhs)
              (cartesian ranges)
          in
          let st = mk_store bounds in
          let r = Linear.propagate row st in
          let ok =
            match (r, sols) with
            | Propagator.Conflict _, [] ->
                incr conflicted;
                true
            | Propagator.Conflict _, _ :: _ -> false
            | Propagator.Fixpoint, [] -> false
            | Propagator.Fixpoint, _ :: _ ->
                if Store.trail_length st > 0 then incr pruned;
                List.for_all
                  (fun i ->
                    let vals = List.map (fun xs -> List.nth xs i) sols in
                    let d = Store.get st (var i) in
                    Domain.lo d = List.fold_left Int.min max_int vals
                    && Domain.hi d = List.fold_left Int.max min_int vals)
                  (List.init (List.length coeffs) Fun.id)
          in
          check (name ^ ": the run leaves exactly the brute-force bounds") ok;
          if ok then incr exact;
          (* the same outcome and trail as the checked specification, declared box *)
          let s1 = mk_store bounds and s2 = mk_store bounds in
          if
            observe s1 (Linear.propagate row s1)
            = observe s2 (Ref_linear.propagate row s2)
          then incr same
          else
            check (name ^ ": same outcome and trail as Ref_linear (declared box)") false;
          (* and from a box narrowed below the frozen bounds, the premise's case *)
          let narrow () =
            let s = mk_store bounds in
            Store.new_level s;
            List.iter
              (fun (i, (lo, hi)) ->
                if hi > lo then (
                  ignore
                    (Store.set_lo s (var i)
                       (lo + ((hi - lo + 1) / 3))
                       placeholder_pruning);
                  ignore
                    (Store.set_hi s (var i) (hi - ((hi - lo) / 4)) placeholder_pruning)))
              (List.mapi (fun i r -> (i, r)) ranges);
            s
          in
          let n1 = narrow () and n2 = narrow () in
          if
            observe n1 (Linear.propagate row n1)
            = observe n2 (Ref_linear.propagate row n2)
          then incr narrowed_same
          else
            check (name ^ ": same outcome and trail as Ref_linear (narrowed box)") false)
        [ (l - s, true); (-(l - s), true); (l - s + 1, false); (-(l - s + 1), false) ])
    sets;
  check
    (Printf.sprintf "D-0212: %d boundary rows, %d in range and %d just outside" !rows
       !inside !outside)
    (!inside = !outside && !inside > 0);
  check
    (Printf.sprintf "D-0212: all %d runs exact (%d prune, %d conflict)" !rows !pruned
       !conflicted)
    (!exact = !rows && !pruned > 0 && !conflicted > 0);
  check
    (Printf.sprintf "D-0212: all %d rows agree with Ref_linear, declared and narrowed"
       !rows)
    (!same = !rows && !narrowed_same = !rows);
  (* Far outside: the checked path still raises rather than wraps (M1-T23), and the row
     says it is not in range. *)
  let store = mk_store [ ("x", 3, 4) ] in
  let far = Linear.make ~row_id:1 store [ (-2305843009213693952, var 0) ] 0 in
  check "D-0212: a row whose products overflow is not in range"
    (not (Linear.in_range far));
  (* Under BAGUETTE_DEBUG an in-range row is AUDITED, and the audit asserts the premise.
     A row built at a narrowed level, then run after the backtrack that widens its
     variables past the bounds it froze, breaks it and must fail loudly. Without
     BAGUETTE_DEBUG the row runs plain and this case is not observable, so it is skipped
     and said so. *)
  if Baguette_core.Debug.enabled then (
    let st = mk_store [ ("x", -5, 5); ("y", -5, 5) ] in
    Store.new_level st;
    ignore (Store.set_lo st (var 0) 0 placeholder_pruning);
    let row = Linear.make ~row_id:1 st [ (1, var 0); (1, var 1) ] 3 in
    Store.For_tests.backtrack_to st 0;
    let fired =
      match Linear.propagate row st with
      | _ -> false
      | exception Failure msg -> contains_sub ~needle:"D-0212" msg
    in
    check "D-0212 (BAGUETTE_DEBUG): a run outside the frozen bounds fails the audit" fired)
  else print_endline "  (the BAGUETTE_DEBUG audit case is skipped: BAGUETTE_DEBUG is off)"

(* ======================================================================== M7-T28

   regular (D-0146). Two questions, the module header's two claims:

   1. BRUTE FORCE, over random small automata and random narrowed domains: the call is
      sound (I-P1: no solution of the constraint is removed, and a conflict only where
      there is none), DOMAIN consistent over the joint scope (every remaining value of
      every letter AND every flag extends to a solution inside the current domains) and
      idempotent (I-P2). A solution is a word the automaton accepts together with the
      flags its run sets -- the relation Model.check_assignment grades.
   2. THE CHECKER, on the solver's own output: D-0146 section 4's instance 2 (two live
      states in layer 1, so a backward-chain lemma is load-bearing), compiled from an
      inlined FlatZinc, searched to a conflict and a solution; the proof verifies, and
      the rows and lemmas are the counts section 3 states. The load-bearing claims are
      test/unit/test_mutation.ml's regular lanes. *)
module Regular = Baguette_core.Regular

let regular_rng = ref 2026

let regular_rnd k =
  regular_rng := ((!regular_rng * 1103515245) + 12345) land 0x3fffffff;
  (!regular_rng lsr 8) mod k

let rec regular_product = function
  | [] -> [ [] ]
  | l :: rest ->
      let tails = regular_product rest in
      List.concat_map (fun v -> List.map (fun t -> v :: t) tails) l

(* The run of the automaton (alphabet 1..2, start 1) over [word], if it is accepted. *)
let regular_accepts ~nq ~delta ~final word =
  let step q v = if v < 1 || v > 2 then 0 else delta.(((q - 1) * 2) + v - 1) in
  let rec go q acc = function
    | [] -> if List.mem q final then Some (Array.of_list (List.rev acc)) else None
    | v :: rest ->
        let q' = step q v in
        if q' = 0 then None else go q' (q' :: acc) rest
  in
  ignore nq;
  go 1 [ 1 ] word

let test_regular_brute_force () =
  regular_rng := 2026;
  let bad = ref 0 and scenes = ref 0 and changed = ref 0 and conflicts = ref 0 in
  let first_bad = ref "" in
  let flag_bad what = if !first_bad = "" then first_bad := what in
  for _ = 1 to 300 do
    let n = 2 + regular_rnd 2 and nq = 2 + regular_rnd 2 in
    let delta = Array.init (nq * 2) (fun _ -> regular_rnd (nq + 1)) in
    let final =
      List.filter (fun _ -> regular_rnd 2 = 0) (List.init nq (fun k -> k + 1))
    in
    let final = if final = [] then [ nq ] else final in
    for _ = 1 to 4 do
      incr scenes;
      let nf = (n + 1) * nq in
      let decls =
        List.init n (fun i -> (Printf.sprintf "x%d" i, 0, 3))
        @ List.init nf (fun k ->
              (Printf.sprintf "s%d_%d" (k / nq) ((k mod nq) + 1), 0, 1))
      in
      let store = mk_store decls in
      let xs =
        Array.init n (fun i ->
            Regular.Letter
              { var = var i; name = Printf.sprintf "x%d" i; dlo = 0; dhi = 3 })
      in
      let flags = Array.init nf (fun k -> var (n + k)) in
      let p = Regular.make store ~xs ~nq ~smin:1 ~delta ~q0:1 ~final ~flags in
      for i = 0 to n - 1 do
        ignore (Store.set_lo store (var i) (regular_rnd 2) placeholder_pruning);
        ignore (Store.set_hi store (var i) (2 + regular_rnd 2) placeholder_pruning);
        if regular_rnd 3 = 0 then
          ignore (Store.remove store (var i) (1 + regular_rnd 2) placeholder_pruning)
      done;
      for k = 0 to nf - 1 do
        match regular_rnd 14 with
        | 0 -> ignore (Store.set_hi store (var (n + k)) 0 placeholder_pruning)
        | 1 -> ignore (Store.set_lo store (var (n + k)) 1 placeholder_pruning)
        | _ -> ()
      done;
      let dom v = Store.get store v in
      let flag_of states k = if states.(k / nq) = (k mod nq) + 1 then 1 else 0 in
      let inside_flags states =
        List.for_all
          (fun k -> Domain.mem (dom (var (n + k))) (flag_of states k))
          (List.init nf Fun.id)
      in
      let words = regular_product (List.init n (fun i -> Domain.to_list (dom (var i)))) in
      let sols =
        List.filter_map
          (fun w ->
            match regular_accepts ~nq ~delta ~final w with
            | Some st when inside_flags st -> Some (w, st)
            | _ -> None)
          words
      in
      let before = Store.For_tests.snapshot store in
      match Regular.propagate p store with
      | Propagator.Conflict _ ->
          incr conflicts;
          if sols <> [] then (
            incr bad;
            flag_bad "a conflict on a scene with a solution")
      | Propagator.Fixpoint -> (
          if not (Store.For_tests.same_domains store before) then incr changed;
          let in_now (w, st) =
            List.for_all2 (fun i v -> Domain.mem (dom (var i)) v) (List.init n Fun.id) w
            && inside_flags st
          in
          (* I-P1 *)
          if not (List.for_all in_now sols) then (
            incr bad;
            flag_bad "a solution was removed");
          (* DOMAIN: every remaining value of every variable of the scope has a support *)
          for i = 0 to n - 1 do
            Domain.iter
              (fun v ->
                if not (List.exists (fun (w, _) -> List.nth w i = v) sols) then (
                  incr bad;
                  flag_bad (Printf.sprintf "letter %d keeps the unsupported %d" i v)))
              (dom (var i))
          done;
          for k = 0 to nf - 1 do
            Domain.iter
              (fun b ->
                if not (List.exists (fun (_, st) -> flag_of st k = b) sols) then (
                  incr bad;
                  flag_bad (Printf.sprintf "flag %d keeps the unsupported %d" k b)))
              (dom (var (n + k)))
          done;
          (* I-P2 *)
          let snap = Store.For_tests.snapshot store in
          match Regular.propagate p store with
          | Propagator.Conflict _ ->
              incr bad;
              flag_bad "the second call conflicts"
          | Propagator.Fixpoint ->
              if not (Store.For_tests.same_domains store snap) then (
                incr bad;
                flag_bad "the second call prunes"))
    done
  done;
  if !first_bad <> "" then Printf.printf "     first violation: %s\n" !first_bad;
  check
    (Printf.sprintf
       "regular: I-P1, DOMAIN consistency over letters and flags, and I-P2, %d scenes \
        (%d pruned, %d conflicts): no violation"
       !scenes !changed !conflicts)
    (!bad = 0 && !scenes = 1200 && !changed > 100 && !conflicts > 10)

(* D-0151: the reasons ON THE LETTERS, by brute force over the same random scenes. Every
   pruning and conflict the call reports must be SOUND on its own facts over the DECLARED
   domains -- every accepted word (letters 0..3, flags its run) that satisfies the facts
   keeps the claim (no removed value; for a conflict, no word at all) -- and no fact may
   name a flag THIS call moved: a flag fact is allowed only on a flag the scene fixed
   (cited as itself, as a decision would be). Two narrowing rounds per scene, so the
   second call recurses into tails the first one cached. *)
let test_regular_letter_reasons () =
  regular_rng := 2027;
  let unsound = ref 0 and flag_facts = ref 0 and reasons = ref 0 and facts_n = ref 0 in
  let conflicts = ref 0 and widest = ref 0 and first_bad = ref "" in
  let bad what =
    incr unsound;
    if !first_bad = "" then first_bad := what
  in
  for _ = 1 to 300 do
    let n = 2 + regular_rnd 2 and nq = 2 + regular_rnd 2 in
    let delta = Array.init (nq * 2) (fun _ -> regular_rnd (nq + 1)) in
    let final =
      List.filter (fun _ -> regular_rnd 2 = 0) (List.init nq (fun k -> k + 1))
    in
    let final = if final = [] then [ nq ] else final in
    let nf = (n + 1) * nq in
    let decls =
      List.init n (fun i -> (Printf.sprintf "x%d" i, 0, 3))
      @ List.init nf (fun k -> (Printf.sprintf "s%d_%d" (k / nq) ((k mod nq) + 1), 0, 1))
    in
    let store = mk_store decls in
    let xs =
      Array.init n (fun i ->
          Regular.Letter { var = var i; name = Printf.sprintf "x%d" i; dlo = 0; dhi = 3 })
    in
    let flags = Array.init nf (fun k -> var (n + k)) in
    let p = Regular.make store ~xs ~nq ~smin:1 ~delta ~q0:1 ~final ~flags in
    let fixed_by_scene = Hashtbl.create 4 in
    (* every accepted word over the declared letters, with its run *)
    let words =
      List.filter_map
        (fun w ->
          match regular_accepts ~nq ~delta ~final w with
          | Some st -> Some (Array.of_list w, st)
          | None -> None)
        (regular_product (List.init n (fun _ -> [ 0; 1; 2; 3 ])))
    in
    let value_of (w, st) name =
      let rest = String.sub name 1 (String.length name - 1) in
      match (name.[0], String.index_opt rest '_') with
      | 'x', None -> w.(int_of_string rest)
      | 's', Some u ->
          let i = int_of_string (String.sub rest 0 u)
          and q = int_of_string (String.sub rest (u + 1) (String.length rest - u - 1)) in
          if st.(i) = q then 1 else 0
      | _ -> failwith ("test_regular_letter_reasons: a fact on " ^ name)
    in
    let holds sol (f : Reason.fact) =
      let v = value_of sol (Reason.fact_owner f) in
      if Reason.fact_is_lower f then v >= Reason.fact_value f
      else v <= Reason.fact_value f
    in
    let audit what facts claim_ok =
      incr reasons;
      facts_n := !facts_n + List.length facts;
      widest := max !widest (List.length facts);
      List.iter
        (fun f ->
          let nm = Reason.fact_owner f in
          if nm.[0] = 's' then (
            incr flag_facts;
            if not (Hashtbl.mem fixed_by_scene nm) then
              bad (Printf.sprintf "%s cites the flag %s, which it moved itself" what nm)))
        facts;
      List.iter
        (fun sol ->
          if List.for_all (holds sol) facts && not (claim_ok sol) then
            bad (Printf.sprintf "%s: an accepted word satisfies its facts" what))
        words
    in
    for _round = 1 to 2 do
      for i = 0 to n - 1 do
        let d = Store.get store (var i) in
        if not (Domain.is_fixed d) then (
          if regular_rnd 2 = 0 then
            ignore
              (Store.set_lo store (var i)
                 (Domain.lo d + regular_rnd 2)
                 placeholder_pruning);
          if regular_rnd 3 = 0 then
            ignore
              (Store.set_hi store (var i)
                 (Domain.hi d - regular_rnd 2)
                 placeholder_pruning))
      done;
      for k = 0 to nf - 1 do
        let nm = Printf.sprintf "s%d_%d" (k / nq) ((k mod nq) + 1) in
        if Domain.size (Store.get store (var (n + k))) = 2 then
          match regular_rnd 20 with
          | 0 ->
              Hashtbl.replace fixed_by_scene nm ();
              ignore (Store.set_hi store (var (n + k)) 0 placeholder_pruning)
          | 1 ->
              Hashtbl.replace fixed_by_scene nm ();
              ignore (Store.set_lo store (var (n + k)) 1 placeholder_pruning)
          | _ -> ()
      done;
      let from = Store.trail_length store in
      let outcome = Regular.propagate p store in
      for pos = from to Store.trail_length store - 1 do
        let e = Store.trail_entry store pos in
        let nm = Store.name store e.Store.var in
        let removed =
          List.filter
            (fun v -> not (Domain.mem e.Store.now v))
            (Domain.to_list e.Store.old)
        in
        audit (Printf.sprintf "the pruning of %s" nm) (Reason.facts e.Store.reason)
          (fun sol -> not (List.mem (value_of sol nm) removed))
      done;
      match outcome with
      | Propagator.Conflict c ->
          incr conflicts;
          audit "a conflict" (Reason.facts c.Store.c_reason) (fun _ -> false)
      | Propagator.Fixpoint -> ()
    done
  done;
  if !first_bad <> "" then Printf.printf "     first violation: %s\n" !first_bad;
  check
    (Printf.sprintf
       "regular (D-0151): %d reasons (%d conflicts, %d facts, widest %d, %d flag facts \
        all on flags the scene fixed): every one SOUND over the declared domains, none \
        naming a flag the propagator moved"
       !reasons !conflicts !facts_n !widest !flag_facts)
    (!unsound = 0 && !reasons > 1000 && !conflicts > 10)

(* ======================================================================== M7-T28

   inverse (D-0151 section 2), by brute force over random small scenes: f over 1..nf, g
   over 1..ng (nf, ng in 2..3, so some scenes have no solution at all), each declared one
   value wider than the other's index set on a side so the restriction rows are read, then
   random bound narrowings and holes. The claims of lib/core/prop/inverse.ml's header:

   - I-P1: no solution (an f/g pair of mutual inverses inside the current domains) is
     removed, and a conflict only where there is none;
   - CHANNEL consistency after a fixpoint: every value of f_i is an index of g, and
     j in dom(f_i) <=> i in dom(g_j), both ways;
   - I-P2: a second call changes nothing;
   - every reason SOUND on its own facts over the DECLARED domains: each pair of mutual
     inverses satisfying the facts keeps the claim (for a conflict, none satisfies them). *)
module Inverse = Baguette_core.Inverse

let test_inverse_brute_force () =
  regular_rng := 2028;
  let bad = ref 0 and scenes = ref 0 and changed = ref 0 and conflicts = ref 0 in
  let reasons = ref 0 and first_bad = ref "" in
  let flag what =
    incr bad;
    if !first_bad = "" then first_bad := what
  in
  for _ = 1 to 400 do
    incr scenes;
    let nf = 2 + regular_rnd 2 and ng = 2 + regular_rnd 2 in
    (* f_i declared over 0..ng+1 sometimes, g_j over 1..nf otherwise *)
    let wide = regular_rnd 2 = 0 in
    let fdecl = if wide then (0, ng + 1) else (1, ng) in
    let decls =
      List.init nf (fun i -> (Printf.sprintf "f%d" (i + 1), fst fdecl, snd fdecl))
      @ List.init ng (fun j -> (Printf.sprintf "g%d" (j + 1), 1, nf))
    in
    let store = mk_store decls in
    let cell k name (lo, hi) = Inverse.Cell { var = var k; name; dlo = lo; dhi = hi } in
    let f = Array.init nf (fun i -> cell i (Printf.sprintf "f%d" (i + 1)) fdecl) in
    let g =
      Array.init ng (fun j -> cell (nf + j) (Printf.sprintf "g%d" (j + 1)) (1, nf))
    in
    let p = Inverse.make ~f ~fmin:1 ~g ~gmin:1 in
    let nv = nf + ng in
    (* The scene's holes are punched with no facts, as a ROOT hole is: the propagator
       cites a hole through its remover's facts, which are none, so the audit below holds
       every solution to the scene's holes the way the page holds it to a root line. *)
    let holes = ref [] in
    for k = 0 to nv - 1 do
      let d = Store.get store (var k) in
      if regular_rnd 3 = 0 then
        ignore (Store.set_lo store (var k) (Domain.lo d + 1) placeholder_pruning);
      if regular_rnd 4 = 0 then
        ignore (Store.set_hi store (var k) (Domain.hi d - 1) placeholder_pruning);
      let d = Store.get store (var k) in
      if regular_rnd 3 = 0 && Domain.hi d - Domain.lo d >= 2 then (
        holes := (k, Domain.lo d + 1) :: !holes;
        ignore (Store.remove store (var k) (Domain.lo d + 1) placeholder_pruning))
    done;
    (* every pair of mutual inverses over the DECLARED domains *)
    let declared k = if k < nf then fdecl else (1, nf) in
    let rec words k =
      if k = nv then [ [] ]
      else
        let lo, hi = declared k in
        List.concat_map
          (fun v -> List.map (fun w -> v :: w) (words (k + 1)))
          (List.init (hi - lo + 1) (fun d -> lo + d))
    in
    let sols =
      if nf <> ng then []
      else
        List.filter_map
          (fun w ->
            let a = Array.of_list w in
            let ok_f i =
              let j = a.(i) in
              j >= 1 && j <= ng && a.(nf + j - 1) = i + 1
            and ok_g j =
              let i = a.(nf + j) in
              i >= 1 && i <= nf && a.(i - 1) = j + 1
            in
            if
              List.for_all ok_f (List.init nf Fun.id)
              && List.for_all ok_g (List.init ng Fun.id)
            then Some a
            else None)
          (words 0)
    in
    let inside a =
      Array.for_all Fun.id
        (Array.mapi (fun k v -> Domain.mem (Store.get store (var k)) v) a)
    in
    let live = List.filter inside sols in
    let value_of a name =
      let k = int_of_string (String.sub name 1 (String.length name - 1)) - 1 in
      if name.[0] = 'f' then a.(k) else a.(nf + k)
    in
    let holds a (fct : Reason.fact) =
      let v = value_of a (Reason.fact_owner fct) in
      if Reason.fact_is_lower fct then v >= Reason.fact_value fct
      else v <= Reason.fact_value fct
    in
    let audit what facts claim_ok =
      incr reasons;
      List.iter
        (fun a ->
          if
            List.for_all (fun (k, v) -> a.(k) <> v) !holes
            && List.for_all (holds a) facts
            && not (claim_ok a)
          then
            flag
              (Printf.sprintf "%s: a solution satisfies its facts [%s]" what
                 (Reason.to_string_facts facts)))
        sols
    in
    let from = Store.trail_length store in
    let before = Store.For_tests.snapshot store in
    let outcome = Inverse.propagate p store in
    for pos = from to Store.trail_length store - 1 do
      let e = Store.trail_entry store pos in
      let nm = Store.name store e.Store.var in
      let removed =
        List.filter (fun v -> not (Domain.mem e.Store.now v)) (Domain.to_list e.Store.old)
      in
      audit ("the pruning of " ^ nm) (Reason.facts e.Store.reason) (fun a ->
          not (List.mem (value_of a nm) removed))
    done;
    match outcome with
    | Propagator.Conflict c ->
        incr conflicts;
        audit "a conflict" (Reason.facts c.Store.c_reason) (fun _ -> false);
        if live <> [] then flag "a conflict on a scene with a solution"
    | Propagator.Fixpoint -> (
        if not (Store.For_tests.same_domains store before) then incr changed;
        if not (List.for_all inside live) then flag "a solution was removed";
        for i = 1 to nf do
          let df = Store.get store (var (i - 1)) in
          Domain.iter
            (fun j ->
              if j < 1 || j > ng then flag "f keeps a value outside g's index set")
            df;
          for j = 1 to ng do
            let dg = Store.get store (var (nf + j - 1)) in
            if Domain.mem df j <> Domain.mem dg i then
              flag (Printf.sprintf "f%d and g%d disagree after the call" i j)
          done
        done;
        let snap = Store.For_tests.snapshot store in
        match Inverse.propagate p store with
        | Propagator.Conflict _ -> flag "the second call conflicts"
        | Propagator.Fixpoint ->
            if not (Store.For_tests.same_domains store snap) then
              flag "the second call prunes")
  done;
  if !first_bad <> "" then Printf.printf "     first violation: %s\n" !first_bad;
  check
    (Printf.sprintf
       "inverse (D-0151): I-P1, channel consistency, I-P2 and every reason SOUND over \
        the declared domains, %d scenes (%d pruned, %d conflicts, %d reasons): no \
        violation"
       !scenes !changed !conflicts !reasons)
    (!bad = 0 && !changed > 100 && !conflicts > 20 && !reasons > 500)

(* A [baguette_regular] instance as FlatZinc: [n] letters on 1..[dom_hi], [nq] states,
   [table] row-major over the symbols 1..|table|/nq, start 1, accepting [final], flags
   s<i>_<q>, then the [extra] lines and an input-order, smallest-first search on x. Shared
   with test/unit/test_mutation.ml's lanes, which inline the same text. *)
let regular_fzn ~n ~dom_hi ~nq ~table ~final ?(extra = []) () =
  let xs = List.init n (Printf.sprintf "x%d") in
  let flags =
    List.init ((n + 1) * nq) (fun k -> Printf.sprintf "s%d_%d" (k / nq) ((k mod nq) + 1))
  in
  let ints l = String.concat ", " (List.map string_of_int l) in
  String.concat ""
    (List.map (fun x -> Printf.sprintf "var 1..%d: %s :: output_var;\n" dom_hi x) xs
    @ List.map (fun f -> Printf.sprintf "var bool: %s;\n" f) flags
    @ [
        Printf.sprintf "constraint baguette_regular([%s], %d, 1, [%s], 1, [%s], [%s]);\n"
          (String.concat ", " xs) nq (ints table) (ints final) (String.concat ", " flags);
      ]
    @ extra
    @ [
        Printf.sprintf
          "solve :: int_search([%s], input_order, indomain_min, complete) satisfy;\n"
          (String.concat ", " xs);
      ])

(* D-0146 section 4's instance 2: columns 1, 2, 3, 4 all distinct, so 4 runs a letter. *)
let regular_inst2 () =
  regular_fzn ~n:3 ~dom_hi:4 ~nq:4
    ~table:[ 2; 3; 0; 0; 2; 2; 2; 4; 3; 3; 3; 4; 4; 4; 4; 4 ]
    ~final:[ 4 ] ()

(* "No two consecutive 2s" over five letters on 1..2, and the letters sum to 8: three 2s,
   so 2 1 2 1 2 is the only word. Smallest-first on x0 fails first (the other four letters
   cannot hold three separated 2s), under a decision the root fixpoint does not see, so
   the trace lines of that branch -- deaths and value removals with a DECISION fact on
   their tail -- are on the page before the solution. *)
let regular_nocons () =
  regular_fzn ~n:5 ~dom_hi:2 ~nq:2 ~table:[ 1; 2; 1; 0 ] ~final:[ 1; 2 ]
    ~extra:[ "constraint int_lin_eq([1, 1, 1, 1, 1], [x0, x1, x2, x3, x4], 8);\n" ]
    ()

let regular_solve dir ~file src =
  let m = Flatzinc.Builder.of_string ~file src in
  let t = Compile.compile m in
  let opb = Filename.concat dir (file ^ ".opb")
  and pbp = Filename.concat dir (file ^ ".pbp") in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ file ] t.Compile.encoding oc;
  close_out oc;
  let oc = open_out pbp in
  let w = Writer.create ~comments:true ~audit:true oc in
  Encoding.start_proof t.Compile.encoding w;
  let ctx = Justify.create ~writer:w ~encoding:t.Compile.encoding in
  let check_sol (a : Search.assignment) =
    let values = Array.make (Model.nvars m) 0 in
    List.iter (fun (v, value) -> values.(Var.to_int v) <- value) a;
    Model.check_assignment m values
  in
  let outcome =
    Search.solve ~engine:t.Compile.engine ~store:t.Compile.store ~ctx ~check:check_sol
      ?order:t.Compile.order ()
  in
  close_out oc;
  (t, outcome, opb, pbp)

let test_regular_veripb () =
  let dir = Filename.temp_file "baguette_regular" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let t2 =
    Compile.compile (Flatzinc.Builder.of_string ~file:"inst2" (regular_inst2 ()))
  in
  check "regular: instance 2 registers n * Q * runs = 3 * 4 * 4 root lemmas"
    (Encoding.For_tests.n_root_lemmas t2.Compile.encoding = 48);
  let t, outcome, opb, pbp =
    regular_solve dir ~file:"regular_nocons" (regular_nocons ())
  in
  check "regular: no-two-consecutive registers 5 * 2 * 2 root lemmas"
    (Encoding.For_tests.n_root_lemmas t.Compile.encoding = 20);
  check "regular: the solver finds the one word, and the oracle accepts it"
    (match outcome with Search.Sat _ -> true | _ -> false);
  let lines = String.split_on_char '\n' (read_file pbp) in
  let ruplines =
    List.length (List.filter (fun l -> contains_sub ~needle:" rup " l) lines)
  in
  check
    (Printf.sprintf
       "regular: the proof derives its 20 lemmas and the failed branch's trace lines (%d \
        rup lines)"
       ruplines)
    (List.exists (fun l -> contains_sub ~needle:"root lemmas (D-0146)" l) lines
    && ruplines > 20);
  run_veripb
    ~name:"regular: the no-two-consecutive proof, lemmas, trace and nogood, verifies"
    ~build:(fun _ -> (opb, pbp))

(* ======================================================================== M7-T28

   member (D-0159), by brute force over random small scenes: n in 2..3 positions over
   1..4 (sometimes a constant), y over 1..4, one selector each; random bound narrowings,
   holes punched with no facts (a ROOT hole, which the page holds the way a model row
   does), selectors fixed by the scene, and now and then one variable twice among x and y
   (the [Aliased] packing). The claims of lib/core/prop/member.ml's header:

   - I-P1: no solution (x, y and the selectors, the relation over all three) inside the
     current domains is removed, and a conflict only where there is none;
   - DOMAIN consistency over (x, y, b) after a fixpoint, when nothing is aliased: every
     value of every variable of the scope is in a solution inside the domains;
   - I-P2: a second call changes nothing (aliased scenes too: the call loops to its own
     fixpoint);
   - every reason SOUND on its own facts over the DECLARED domains and the scene's holes:
     each solution satisfying the facts keeps the claim (for a conflict, none does), and
     no fact names a selector the propagator moved itself (the reasons are on the letters);
   - a removal of y's value with two hole-excluded live positions is made AHEAD (the one
     [Needs_derivation] shape), and each lemma of its derivation is a clause every
     solution satisfies. *)
module Member = Baguette_core.Member

let test_member_brute_force () =
  regular_rng := 2031;
  let bad = ref 0 and scenes = ref 0 and changed = ref 0 and conflicts = ref 0 in
  let reasons = ref 0 and ahead = ref 0 and lemmas = ref 0 and first_bad = ref "" in
  let thresholds = ref 0 in
  let aliased_scenes = ref 0 and sel_facts = ref 0 in
  let flag what =
    incr bad;
    if !first_bad = "" then first_bad := what
  in
  for _ = 1 to 1500 do
    incr scenes;
    let n = 2 + regular_rnd 2 in
    (* var k < n: x_k; n: y; n + 1 + i: b_i *)
    let decls =
      List.init n (fun k -> (Printf.sprintf "x%d" k, 1, 4))
      @ [ ("y", 1, 4) ]
      @ List.init n (fun i -> (Printf.sprintf "b%d" i, 0, 1))
    in
    let nv = (2 * n) + 1 in
    let store = mk_store decls in
    (* which variable each position reads: its own, or (aliased) x0's or y's *)
    let alias = regular_rnd 8 in
    let pos_var =
      Array.init n (fun i ->
          if i = 1 && alias = 0 then 0 else if i = 1 && alias = 1 then n else i)
    in
    let fixed =
      Array.init n (fun _ -> if regular_rnd 6 = 0 then Some (1 + regular_rnd 4) else None)
    in
    let aliased = alias <= 1 && fixed.(1) = None in
    if aliased then incr aliased_scenes;
    let name_of k = Store.name store (var k) in
    let xs =
      Array.init n (fun i ->
          match fixed.(i) with
          | Some c -> Member.Fixed c
          | None ->
              let k = pos_var.(i) in
              Member.Cell { var = var k; name = name_of k; dlo = 1; dhi = 4 })
    in
    let y = Member.Cell { var = var n; name = "y"; dlo = 1; dhi = 4 } in
    let sels = Array.init n (fun i -> var (n + 1 + i)) in
    let p = Member.make store ~xs ~y ~sels ~or_row:0 in
    let holes = ref [] and by_scene = Hashtbl.create 4 in
    for k = 0 to n do
      let d = Store.get store (var k) in
      if regular_rnd 3 = 0 then
        ignore (Store.set_lo store (var k) (Domain.lo d + 1) placeholder_pruning);
      if regular_rnd 3 = 0 then
        ignore (Store.set_hi store (var k) (Domain.hi d - 1) placeholder_pruning);
      let d = Store.get store (var k) in
      if regular_rnd 2 = 0 && Domain.hi d - Domain.lo d >= 2 then (
        let h = Domain.lo d + 1 + regular_rnd (Domain.hi d - Domain.lo d - 1) in
        holes := (k, h) :: !holes;
        ignore (Store.remove store (var k) h placeholder_pruning))
    done;
    for i = 0 to n - 1 do
      match regular_rnd 8 with
      | 0 ->
          Hashtbl.replace by_scene (Printf.sprintf "b%d" i) ();
          ignore (Store.set_hi store (var (n + 1 + i)) 0 placeholder_pruning)
      | 1 ->
          Hashtbl.replace by_scene (Printf.sprintf "b%d" i) ();
          ignore (Store.set_lo store (var (n + 1 + i)) 1 placeholder_pruning)
      | _ -> ()
    done;
    (* every solution over the DECLARED domains: an assignment of all nv variables *)
    let declared k = if k <= n then (1, 4) else (0, 1) in
    let rec words k =
      if k = nv then [ [] ]
      else
        let lo, hi = declared k in
        List.concat_map
          (fun v -> List.map (fun w -> v :: w) (words (k + 1)))
          (List.init (hi - lo + 1) (fun d -> lo + d))
    in
    let xval a i = match fixed.(i) with Some c -> c | None -> a.(pos_var.(i)) in
    let sols =
      List.filter_map
        (fun w ->
          let a = Array.of_list w in
          let sel i = a.(n + 1 + i) = 1 in
          if
            List.exists sel (List.init n Fun.id)
            && List.for_all
                 (fun i -> (not (sel i)) || xval a i = a.(n))
                 (List.init n Fun.id)
          then Some a
          else None)
        (words 0)
    in
    let used k =
      k >= n
      || List.exists (fun i -> fixed.(i) = None && pos_var.(i) = k) (List.init n Fun.id)
    in
    let inside a =
      List.for_all
        (fun k -> (not (used k)) || Domain.mem (Store.get store (var k)) a.(k))
        (List.init nv Fun.id)
    in
    let on_holes a = List.for_all (fun (k, v) -> a.(k) <> v) !holes in
    let live0 = List.filter inside sols in
    let index_of nm =
      match Store.var_named store nm with Some v -> Var.to_int v | None -> -1
    in
    let holds a (fct : Reason.fact) =
      let v = a.(index_of (Reason.fact_owner fct)) in
      if Reason.fact_is_lower fct then v >= Reason.fact_value fct
      else v <= Reason.fact_value fct
    in
    let lit_holds a (l : Lit.t) =
      match l.Lit.v with
      | Lit.Ge (nm, v) -> a.(index_of nm) >= v = l.Lit.positive
      | _ -> false
    in
    let audit what facts claim_ok =
      incr reasons;
      List.iter
        (fun f ->
          let nm = Reason.fact_owner f in
          if nm.[0] = 'b' then (
            incr sel_facts;
            if not (Hashtbl.mem by_scene nm) then
              flag
                (Printf.sprintf "%s cites the selector %s, which it moved itself" what nm)))
        facts;
      List.iter
        (fun a ->
          if on_holes a && List.for_all (holds a) facts && not (claim_ok a) then
            flag
              (Printf.sprintf "%s: a solution satisfies its facts [%s]" what
                 (Reason.to_string_facts facts)))
        sols
    in
    let from = Store.trail_length store in
    let before = Store.For_tests.snapshot store in
    let outcome = Member.propagate p store in
    for pos = from to Store.trail_length store - 1 do
      let e = Store.trail_entry store pos in
      let k = Var.to_int e.Store.var in
      let nm = Store.name store e.Store.var in
      let removed =
        List.filter (fun v -> not (Domain.mem e.Store.now v)) (Domain.to_list e.Store.old)
      in
      audit ("the pruning of " ^ nm) (Reason.facts e.Store.reason) (fun a ->
          not (List.mem a.(k) removed));
      if e.Store.ahead then (
        incr ahead;
        match Explanation.force (Store.explanation store e) with
        | Explanation.Combine { divisor = m; _ } as c_ ->
            let summands = Explanation.summands_list c_ in
            (* M7-T34: [pre], the threshold lemmas, each a [Clause] followed by the
               [Weaken] that cancels it; then the line's own summands, every coefficient
               [k] = 1 + the degree the weakening costs, divided by [k] times their
               lemma count (the line alone: one [Clause]; the gap shape: the OR row and
               one [Clause] per position). *)
            let true_on_sols what lits =
              incr lemmas;
              List.iter
                (fun a ->
                  if on_holes a && not (List.exists (lit_holds a) lits) then
                    flag (Printf.sprintf "%s for %s is false on a solution" what nm))
                sols
            in
            let rec pre s acc =
              match acc with
              | Explanation.Term (1, Explanation.Clause { lits = l; _ })
                :: Explanation.Weaken w
                :: rest
                when List.length w = List.length l
                     && List.for_all2
                          (fun x (c, y) -> c = 1 && Lit.equal y (Lit.negate x))
                          l w ->
                  true_on_sols "a threshold lemma" l;
                  incr thresholds;
                  pre (s + List.length l - 1) rest
              | rest -> (s, rest)
            in
            let s, rest = pre 0 summands in
            let k = s + 1 in
            let clauses = ref 0 and rows = ref 0 in
            List.iter
              (function
                | Explanation.Term (c, Explanation.Clause { lits; _ }) when c = k ->
                    incr clauses;
                    true_on_sols "a lemma" lits
                | Explanation.Term (c, Explanation.Model_row _) when c = k -> incr rows
                | _ ->
                    flag
                      "a derivation ahead holds a summand that is not a lemma, the line \
                       or the OR row at the scaled coefficient")
              rest;
            if m <> k * !clauses || !rows > 1 || (!rows = 1 && !clauses < 2) then
              flag "a derivation ahead's divisor is not k times its lemma count"
        | _ -> flag "a removal made ahead whose derivation is not a Combine")
    done;
    match outcome with
    | Propagator.Conflict c ->
        incr conflicts;
        audit "a conflict" (Reason.facts c.Store.c_reason) (fun _ -> false);
        if live0 <> [] then flag "a conflict on a scene with a solution"
    | Propagator.Fixpoint -> (
        if not (Store.For_tests.same_domains store before) then incr changed;
        if not (List.for_all inside live0) then flag "a solution was removed";
        let live = List.filter inside sols in
        if not aliased then
          List.iter
            (fun k ->
              if used k then
                Domain.iter
                  (fun v ->
                    if not (List.exists (fun a -> a.(k) = v) live) then
                      flag
                        (Printf.sprintf "%s keeps %d, which no solution inside uses"
                           (name_of k) v))
                  (Store.get store (var k)))
            (List.init nv Fun.id);
        let snap = Store.For_tests.snapshot store in
        match Member.propagate p store with
        | Propagator.Conflict _ -> flag "the second call conflicts"
        | Propagator.Fixpoint ->
            if not (Store.For_tests.same_domains store snap) then
              flag "the second call prunes")
  done;
  if !first_bad <> "" then Printf.printf "     first violation: %s\n" !first_bad;
  check
    (Printf.sprintf
       "member (D-0159): I-P1, domain consistency, I-P2 and every reason SOUND over the \
        declared domains, %d scenes (%d aliased, %d pruned, %d conflicts, %d reasons, %d \
        selector facts all the scene's, %d changes ahead with %d lemmas, %d of them \
        threshold lemmas, each true on every solution): no violation"
       !scenes !aliased_scenes !changed !conflicts !reasons !sel_facts !ahead !lemmas
       !thresholds)
    (!bad = 0 && !changed > 300 && !conflicts > 50 && !reasons > 1000 && !ahead > 5)

(* member end to end on the checker. Three scenes, each one shape of the header:

   - member_gap: x1, x2 over {1, 3} (declared holes), x3 and y over 1..3, w1 w2 w3 a
     pigeonhole only while x3 = 3 (w3 <= 5 - x3). Largest-first on x3: x3 = 3 leaves y's
     2 to x1 and x2, which exclude it by a HOLE only -- the removal made AHEAD -- then the
     w branch fails, so that line and its derivation are on the page; x3 = 2 solves.
   - member_parity: y = x1 + x2 over odd x (sets {1, 3, 5}): UNSAT, by search, every
     branch through the selector deaths across holes the bound-form rows exist for.
   - member_bool: over var bool. p1 = p2 = 1 forces q = 0 (q -> ~p2) with p3 = 1: no
     position holds 0, a member conflict under decisions; p2 = 0 then solves.

   Each proof verifies, and the gap scene's must hold a pol ahead of the line. *)
let member_gap_src =
  {|var {1,3}: x1 :: output_var;
var {1,3}: x2 :: output_var;
var 1..3: x3 :: output_var;
var 1..3: y :: output_var;
var bool: b1;
var bool: b2;
var bool: b3;
var 1..2: w1 :: output_var;
var 1..2: w2 :: output_var;
var 1..3: w3 :: output_var;
constraint baguette_member([x1, x2, x3], y, [b1, b2, b3]);
constraint int_ne(w1, w2);
constraint int_ne(w1, w3);
constraint int_ne(w2, w3);
constraint int_lin_le([1, 1], [w3, x3], 5);
solve :: int_search([x3, w1, w2, w3, y, x1, x2], input_order, indomain_max, complete) satisfy;
|}

let member_parity_src =
  {|var {1,3,5}: x1 :: output_var;
var {1,3,5}: x2 :: output_var;
var {1,3,5}: x3 :: output_var;
var 1..6: y :: output_var;
var bool: b1;
var bool: b2;
var bool: b3;
constraint baguette_member([x1, x2, x3], y, [b1, b2, b3]);
constraint int_lin_eq([1, 1, -1], [x1, x2, y], 0);
solve satisfy;
|}

let member_bool_src =
  {|var bool: p1 :: output_var;
var bool: p2 :: output_var;
var bool: p3 :: output_var;
var bool: q :: output_var;
var bool: b1;
var bool: b2;
var bool: b3;
constraint baguette_member_bool([p1, p2, p3], q, [b1, b2, b3]);
constraint bool_clause([], [q, p2]);
constraint bool_clause([p3], []);
solve :: int_search([p1, p2, q, p3], input_order, indomain_max, complete) satisfy;
|}

let test_member_veripb () =
  let dir = Filename.temp_file "baguette_member" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let solve file src = regular_solve dir ~file src in
  let _, outcome, opb, pbp = solve "member_gap" member_gap_src in
  check "member: the gap scene is SAT (x3 = 2), its oracle accepts the solution"
    (match outcome with Search.Sat _ -> true | _ -> false);
  let lines = String.split_on_char '\n' (read_file pbp) in
  let line = "rup +1 ~y_ge_2 +1 y_ge_3 +1 ~x3_ge_3 >= 1 ;" in
  let rec find i = function
    | [] -> None
    | l :: rest -> if contains_sub ~needle:line l then Some i else find (i + 1) rest
  in
  (match find 0 lines with
  | None -> check (Printf.sprintf "member: the gap scene writes `%s`" line) false
  | Some i ->
      let pol_before =
        List.exists
          (fun l -> contains_sub ~needle:" pol " l)
          (List.filteri (fun j _ -> j < i && j >= i - 6) lines)
      in
      check
        (Printf.sprintf "member: the gap removal `%s` is written, its pol just ahead" line)
        pol_before);
  run_veripb
    ~name:"member: the gap scene's proof, the derivation ahead included, verifies"
    ~build:(fun _ -> (opb, pbp));
  let _, outcome, opb, pbp = solve "member_parity" member_parity_src in
  check "member: the parity scene is UNSAT" (outcome = Search.Unsat);
  run_veripb ~name:"member: the parity scene's refutation verifies" ~build:(fun _ ->
      (opb, pbp));
  let _, outcome, opb, pbp = solve "member_bool" member_bool_src in
  check "member: the Boolean scene is SAT, its oracle accepts the solution"
    (match outcome with Search.Sat _ -> true | _ -> false);
  run_veripb ~name:"member: the Boolean scene's proof verifies" ~build:(fun _ ->
      (opb, pbp))

(* M7-T35 (D-0189). Six of the seven test/models/member_*.fzn stopped under
   BAGUETTE_DEBUG on D-0026's reverse arm: a line with threshold lemmas (member.ml's
   [ahead_combine]) puts each lemma in its [pol] as [Term (1, Clause l)] and then weakens
   it back out with [Weaken] of every [~l_j], and the arm read that [Weaken] as variables
   the derivation used, so it asked the reason to name the selector (the very one a K line
   kills), x_k and y. The pair sums to a constant; the reason was right and the predicate
   over-read, D-0091's shape. [Store.reverse_owners] now drops such a pair, on the exact
   shape only.

   Two halves. The predicate, on a hand-made pruning: the lemma pair passes with a reason
   that names neither b nor x, and three near misses still disagree (the [Weaken] alone,
   one coefficient off, one literal off). The wiring, on the real models: this binary
   re-runs itself with BAGUETTE_DEBUG=1 on each member model ([member_debug_child]
   below), so a regression stops the child at the check and fails here, which is what
   the unit suite could not see before (it runs without BAGUETTE_DEBUG, and no
   bench/diff instance has a member). *)
let test_member_page_only_lemma () =
  let store =
    Store.create ~names:[| "b"; "x"; "y" |]
      ~domains:[| Domain.make 0 1; Domain.make 1 5; Domain.make 1 5 |]
  in
  let nb = Lit.negate (Lit.ge "b" 1) in
  (* R+(b, 3): ~b \/ ~[y >= 3] \/ [x >= 3]; the line: y <> 3 because y >= 3, x <= 2. *)
  let lemma = [ nb; Lit.negate (Lit.ge "y" 3); Lit.ge "x" 3 ] in
  let line = [ Lit.negate (Lit.ge "y" 3); Lit.ge "y" 4 ] in
  let cancel c l = List.map (fun x -> (c, Lit.negate x)) l in
  let pruning ws =
    Reason.because ~concludes:None
      [ Reason.at_least ~name:"y" ~decl:1 3 ]
      (Explanation.combine
         ([ Explanation.term 1 (Explanation.clause lemma); Explanation.weaken ws ]
         @ [ Explanation.term 3 (Explanation.clause line) ])
         3)
  in
  check
    "M7-T35: a page-only lemma (Term clause + Weaken of its every negation) asks the \
     reason for nothing"
    (Store.For_tests.agreement_holds store (pruning (cancel 1 lemma)));
  check "M7-T35: ... and the reason it passes with names neither b nor x"
    (not (List.mem "b" (Reason.owners (pruning (cancel 1 lemma)).Reason.reason)));
  let alone =
    Reason.because ~concludes:None
      [ Reason.at_least ~name:"y" ~decl:1 3 ]
      (Explanation.combine
         [
           Explanation.weaken (cancel 1 lemma);
           Explanation.term 3 (Explanation.clause line);
         ]
         3)
  in
  check "M7-T35: the same Weaken with no lemma before it still asks for b and x"
    (not (Store.For_tests.agreement_holds store alone));
  check "M7-T35: one Weaken coefficient off: no longer a constant, still asks"
    (not
       (Store.For_tests.agreement_holds store
          (pruning ((2, Lit.ge "b" 1) :: List.tl (cancel 1 lemma)))));
  check "M7-T35: one literal short: the pair is no constant, b is still asked for"
    (not
       (Store.For_tests.agreement_holds store
          (pruning (List.filteri (fun i _ -> i < 2) (cancel 1 lemma)))))

let member_debug_child file =
  if not Baguette_core.Debug.enabled then exit 3;
  let dir = Filename.temp_file "baguette_member_debug" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let src = read_file file in
  let _, outcome, opb, pbp =
    regular_solve dir ~file:(Filename.remove_extension (Filename.basename file)) src
  in
  List.iter (fun f -> try Sys.remove f with _ -> ()) [ opb; pbp ];
  (try Sys.rmdir dir with _ -> ());
  exit (match outcome with Search.Sat _ | Search.Unsat -> 0)

let () =
  match Sys.argv with
  | [| _; "--member-debug"; file |] -> member_debug_child file
  | _ -> ()

let test_member_debug_models () =
  match bool_models_dir with
  | None -> check "M7-T35: test/models/ found (the member debug lane ran)" false
  | Some d ->
      let models =
        List.sort compare
          (List.filter
             (fun f ->
               String.length f > 7
               && String.sub f 0 7 = "member_"
               && Filename.check_suffix f ".fzn")
             (Array.to_list (Sys.readdir d)))
      in
      check "M7-T35: the seven member models are there" (List.length models >= 7);
      List.iter
        (fun f ->
          let rc =
            Sys.command
              (Printf.sprintf "BAGUETTE_DEBUG=1 %s --member-debug %s >/dev/null 2>&1"
                 (Filename.quote Sys.executable_name)
                 (Filename.quote (Filename.concat d f)))
          in
          check
            (Printf.sprintf
               "M7-T35: %s solves under BAGUETTE_DEBUG=1, every D-0026 check passing (rc \
                %d)"
               f rc)
            (rc = 0))
        models

(* ===================================================== M18-coverage-T1: table

   D-0206. table, by brute force over random small scenes: n in 2..3 positions over 1..4
   (sometimes a constant, and now and then one variable twice: the [Aliased] packing),
   2..7 random tuples over 0..5 (so some leave the declared hull), one selector each;
   random bound narrowings, holes punched with no facts (a ROOT hole), and selectors fixed
   by the scene. The claims of lib/core/prop/table.ml's header:

   - I-P1: no solution (x and the selectors) inside the current domains is removed, and a
     conflict only where there is none;
   - DOMAIN consistency over (x, s) after a fixpoint, when nothing is aliased;
   - I-P2: a second call changes nothing (aliased scenes too: the call loops to its own
     fixpoint);
   - every reason SOUND on its own facts over the DECLARED domains and the scene's holes,
     and no fact names a selector the propagator moved itself (the reasons are on the
     letters). *)
module Table = Baguette_core.Table

let test_table_brute_force () =
  regular_rng := 2206;
  let bad = ref 0 and scenes = ref 0 and changed = ref 0 and conflicts = ref 0 in
  let reasons = ref 0 and first_bad = ref "" and aliased_scenes = ref 0 in
  let flag what =
    incr bad;
    if !first_bad = "" then first_bad := what
  in
  for _ = 1 to 1500 do
    incr scenes;
    let n = 2 + regular_rnd 2 and nt = 2 + regular_rnd 6 in
    (* var k < n: x_k; n + t: s_t *)
    let decls =
      List.init n (fun k -> (Printf.sprintf "x%d" k, 1, 4))
      @ List.init nt (fun t -> (Printf.sprintf "s%d" t, 0, 1))
    in
    let nv = n + nt in
    let store = mk_store decls in
    let alias = regular_rnd 6 = 0 in
    let pos_var = Array.init n (fun i -> if i = 1 && alias then 0 else i) in
    let fixed =
      Array.init n (fun _ -> if regular_rnd 7 = 0 then Some (1 + regular_rnd 4) else None)
    in
    let aliased = alias && fixed.(0) = None && fixed.(1) = None in
    if aliased then incr aliased_scenes;
    let name_of k = Store.name store (var k) in
    let xs =
      Array.init n (fun i ->
          match fixed.(i) with
          | Some c -> Table.Fixed c
          | None ->
              let k = pos_var.(i) in
              Table.Cell { var = var k; name = name_of k; dlo = 1; dhi = 4 })
    in
    let tuples = Array.init (nt * n) (fun _ -> regular_rnd 6) in
    let sels = Array.init nt (fun t -> var (n + t)) in
    let p = Table.make store ~xs ~tuples ~sels in
    let holes = ref [] and by_scene = Hashtbl.create 4 in
    for k = 0 to n - 1 do
      let d = Store.get store (var k) in
      if regular_rnd 3 = 0 then
        ignore (Store.set_lo store (var k) (Domain.lo d + 1) placeholder_pruning);
      if regular_rnd 3 = 0 then
        ignore (Store.set_hi store (var k) (Domain.hi d - 1) placeholder_pruning);
      let d = Store.get store (var k) in
      if regular_rnd 2 = 0 && Domain.hi d - Domain.lo d >= 2 then (
        let h = Domain.lo d + 1 + regular_rnd (Domain.hi d - Domain.lo d - 1) in
        holes := (k, h) :: !holes;
        ignore (Store.remove store (var k) h placeholder_pruning))
    done;
    for t = 0 to nt - 1 do
      match regular_rnd 10 with
      | 0 ->
          Hashtbl.replace by_scene (Printf.sprintf "s%d" t) ();
          ignore (Store.set_hi store (var (n + t)) 0 placeholder_pruning)
      | 1 ->
          Hashtbl.replace by_scene (Printf.sprintf "s%d" t) ();
          ignore (Store.set_lo store (var (n + t)) 1 placeholder_pruning)
      | _ -> ()
    done;
    let declared k = if k < n then (1, 4) else (0, 1) in
    let rec words k =
      if k = nv then [ [] ]
      else
        let lo, hi = declared k in
        List.concat_map
          (fun v -> List.map (fun w -> v :: w) (words (k + 1)))
          (List.init (hi - lo + 1) (fun d -> lo + d))
    in
    let xval a i = match fixed.(i) with Some c -> c | None -> a.(pos_var.(i)) in
    let sols =
      List.filter_map
        (fun w ->
          let a = Array.of_list w in
          let sel t = a.(n + t) = 1 in
          if
            List.exists sel (List.init nt Fun.id)
            && List.for_all
                 (fun t ->
                   (not (sel t))
                   || List.for_all
                        (fun i -> xval a i = tuples.((t * n) + i))
                        (List.init n Fun.id))
                 (List.init nt Fun.id)
          then Some a
          else None)
        (words 0)
    in
    let used k =
      k >= n
      || List.exists (fun i -> fixed.(i) = None && pos_var.(i) = k) (List.init n Fun.id)
    in
    let inside a =
      List.for_all
        (fun k -> (not (used k)) || Domain.mem (Store.get store (var k)) a.(k))
        (List.init nv Fun.id)
    in
    let on_holes a = List.for_all (fun (k, v) -> a.(k) <> v) !holes in
    let live0 = List.filter inside sols in
    let index_of nm =
      match Store.var_named store nm with Some v -> Var.to_int v | None -> -1
    in
    let holds a (fct : Reason.fact) =
      let v = a.(index_of (Reason.fact_owner fct)) in
      if Reason.fact_is_lower fct then v >= Reason.fact_value fct
      else v <= Reason.fact_value fct
    in
    let audit what facts claim_ok =
      incr reasons;
      List.iter
        (fun f ->
          let nm = Reason.fact_owner f in
          if nm.[0] = 's' && not (Hashtbl.mem by_scene nm) then
            flag
              (Printf.sprintf "%s cites the selector %s, which it moved itself" what nm))
        facts;
      List.iter
        (fun a ->
          if on_holes a && List.for_all (holds a) facts && not (claim_ok a) then
            flag
              (Printf.sprintf "%s: a solution satisfies its facts [%s]" what
                 (Reason.to_string_facts facts)))
        sols
    in
    let from = Store.trail_length store in
    let before = Store.For_tests.snapshot store in
    let outcome = Table.propagate p store in
    for pos = from to Store.trail_length store - 1 do
      let e = Store.trail_entry store pos in
      let k = Var.to_int e.Store.var in
      let removed =
        List.filter (fun v -> not (Domain.mem e.Store.now v)) (Domain.to_list e.Store.old)
      in
      audit
        ("the pruning of " ^ Store.name store e.Store.var)
        (Reason.facts e.Store.reason)
        (fun a -> not (List.mem a.(k) removed))
    done;
    match outcome with
    | Propagator.Conflict c ->
        incr conflicts;
        audit "a conflict" (Reason.facts c.Store.c_reason) (fun _ -> false);
        if live0 <> [] then flag "a conflict on a scene with a solution"
    | Propagator.Fixpoint -> (
        if not (Store.For_tests.same_domains store before) then incr changed;
        if not (List.for_all inside live0) then flag "a solution was removed";
        let live = List.filter inside sols in
        if not aliased then
          List.iter
            (fun k ->
              if used k then
                Domain.iter
                  (fun v ->
                    if not (List.exists (fun a -> a.(k) = v) live) then
                      flag
                        (Printf.sprintf "%s keeps %d, which no solution inside uses"
                           (name_of k) v))
                  (Store.get store (var k)))
            (List.init nv Fun.id);
        let snap = Store.For_tests.snapshot store in
        match Table.propagate p store with
        | Propagator.Conflict _ -> flag "the second call conflicts"
        | Propagator.Fixpoint ->
            if not (Store.For_tests.same_domains store snap) then
              flag "the second call prunes")
  done;
  if !first_bad <> "" then Printf.printf "     first violation: %s\n" !first_bad;
  check
    (Printf.sprintf
       "table (D-0206): I-P1, domain consistency, I-P2 and every reason SOUND over the \
        declared domains, %d scenes (%d aliased, %d pruned, %d conflicts, %d reasons, \
        selector facts all the scene's): no violation"
       !scenes !aliased_scenes !changed !conflicts !reasons)
    (!bad = 0 && !changed > 300 && !conflicts > 50 && !reasons > 1000)

(* table end to end on the checker, both encodings. One scene per shape of the header:
   - table_holes: x1 <> x2 punches holes under decisions, so tuples die by a HOLE (K
     citing the remover's facts), and indomain_max walks a fall-back: SAT;
   - table_set: a selector set by C fixes x through E, under a decision: SAT;
   - table_unsat: two tables chained through y, the sum out of reach (9 at most): UNSAT. *)
let table_holes_src =
  {|var 1..4: x1 :: output_var;
var 1..4: x2 :: output_var;
var 1..4: x3 :: output_var;
var bool: s1;
var bool: s2;
var bool: s3;
var bool: s4;
var bool: s5;
constraint baguette_table([x1, x2, x3], [4, 4, 1, 3, 4, 2, 4, 3, 3, 2, 1, 4, 1, 2, 2], [s1, s2, s3, s4, s5]);
constraint int_ne(x1, x2);
constraint int_ne(x2, x3);
solve :: int_search([x2, x1, x3], input_order, indomain_max, complete) satisfy;
|}

let table_set_src =
  {|var 1..3: x1 :: output_var;
var 1..3: x2 :: output_var;
var bool: s1;
var bool: s2;
var bool: s3;
constraint baguette_table([x1, x2], [1, 2, 2, 3, 3, 1], [s1, s2, s3]);
constraint int_le(2, x1);
solve :: int_search([s3, x1, x2], input_order, indomain_min, complete) satisfy;
|}

let table_unsat_src =
  {|var 1..4: x :: output_var;
var 1..4: y :: output_var;
var 1..4: z :: output_var;
var bool: a1;
var bool: a2;
var bool: a3;
var bool: b1;
var bool: b2;
var bool: b3;
constraint baguette_table([x, y], [1, 2, 2, 3, 3, 4], [a1, a2, a3]);
constraint baguette_table([y, z], [2, 1, 3, 1, 4, 2], [b1, b2, b3]);
constraint int_lin_le([-1, -1, -1], [x, y, z], -10);
solve satisfy;
|}

let test_table_veripb () =
  let dir = Filename.temp_file "baguette_table" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let saved =
    (Baguette_proof.Encoding.For_tests.default ()).Baguette_proof.Encoding.bits_above
  in
  List.iter
    (fun (enc, bits) ->
      Baguette_proof.Encoding.For_tests.update_default (fun c ->
          { c with Baguette_proof.Encoding.bits_above = bits });
      let solve file src = regular_solve dir ~file:(file ^ "_" ^ enc) src in
      let _, outcome, opb, pbp = solve "table_holes" table_holes_src in
      check
        (Printf.sprintf "table (%s): the holes scene is SAT, its oracle accepts it" enc)
        (match outcome with Search.Sat _ -> true | _ -> false);
      run_veripb ~name:(Printf.sprintf "table (%s): the holes scene's proof verifies" enc)
        ~build:(fun _ -> (opb, pbp));
      let _, outcome, opb, pbp = solve "table_set" table_set_src in
      check
        (Printf.sprintf "table (%s): the set-selector scene is SAT" enc)
        (match outcome with Search.Sat _ -> true | _ -> false);
      run_veripb
        ~name:(Printf.sprintf "table (%s): the set-selector scene's proof verifies" enc)
        ~build:(fun _ -> (opb, pbp));
      let _, outcome, opb, pbp = solve "table_unsat" table_unsat_src in
      check
        (Printf.sprintf "table (%s): the chained scene is UNSAT" enc)
        (outcome = Search.Unsat);
      run_veripb
        ~name:(Printf.sprintf "table (%s): the chained scene's refutation verifies" enc)
        ~build:(fun _ -> (opb, pbp)))
    [ ("order", None); ("bits", Some 0) ];
  Baguette_proof.Encoding.For_tests.update_default (fun c ->
      { c with Baguette_proof.Encoding.bits_above = saved })

(* ------------------------------------------------------------------------------
   D-0314 (M11-complexity-T24): the RUNG FORM of a reification

   A reification of ONE order variable against a constant is written in the .opb as two
   or three clauses over the rungs of the comparison (BAGUETTE_REIF_ROWS=clauses) in
   place of big-M rows over the whole ladder (`bigm`), and propagated by rung pieces
   inside the same dispatcher (lib/core/prop/reif.ml, "the rung piece";
   lib/flatzinc/compile.ml, "the rung form"). A piece records [Linear]'s reason
   (BAGUETTE_REIF_REASON=bound) or the rung itself (`rung`). Checked here, under every
   setting whatever the defaults are:

     (a) the rows are the rule's: clauses of three literals at most, where the big-M
         form has a row over the whole ladder;
     (b) the rows DEFINE THE SAME BOOLEAN: an assignment of (x, b) extends to a model of
         the .opb exactly when b says whether the condition holds of x, read off the
         rows themselves and not off the propagator;
     (c) the fixpoint is the same from every box of x (with and without an interior
         hole) and every state of b, conflicts included: 'same pruning' is measured;
     (c') under `bound` the TRAIL is the same too, entry for entry: the variable, the
         domain it gets and the facts recorded, and a conflict's facts. That is what
         makes the search the big-M form's. Under `rung` some scene must differ, or the
         switch does nothing;
     (d) the six test/models/reif_rung_* scenes solve to the same outcome and veripb
         accepts every proof.

   Layout: x = var 0 over 0..4, b = var 1.
   ------------------------------------------------------------------------------ *)

let with_reif ?(reason = Reif.Bound) r f =
  let saved = !Compile.reif_rows and saved_reason = !Compile.reif_reason in
  Compile.reif_rows := Some r;
  Compile.reif_reason := Some reason;
  Fun.protect
    ~finally:(fun () ->
      Compile.reif_rows := saved;
      Compile.reif_reason := saved_reason)
    f

(* The three settings: the name, the rows, the reason. *)
let d0314_settings =
  [
    ("bigm", Compile.Bigm, Reif.Bound);
    ("clauses", Compile.Clauses, Reif.Bound);
    ("clauses with rung reasons", Compile.Clauses, Reif.Rung);
  ]

(* The condition as FlatZinc and as a predicate on x, the one the rows must define. *)
let d0314_conditions =
  [
    ("int_le_reif(x, 2, b)", fun v -> v <= 2);
    ("int_le_reif(x, 0, b)", fun v -> v <= 0);
    ("int_le_reif(x, 3, b)", fun v -> v <= 3);
    ("int_le_reif(2, x, b)", fun v -> 2 <= v);
    ("int_lin_le_reif([2], [x], 5, b)", fun v -> 2 * v <= 5);
    ("int_lin_le_reif([-3], [x], -10, b)", fun v -> -3 * v <= -10);
    ("int_eq_reif(x, 0, b)", fun v -> v = 0);
    ("int_eq_reif(x, 2, b)", fun v -> v = 2);
    ("int_eq_reif(2, x, b)", fun v -> v = 2);
    ("int_eq_reif(x, 4, b)", fun v -> v = 4);
    ("int_ne_reif(x, 0, b)", fun v -> v <> 0);
    ("int_ne_reif(x, 3, b)", fun v -> v <> 3);
    ("int_ne_reif(x, 4, b)", fun v -> v <> 4);
  ]

let d0314_src cond =
  Printf.sprintf
    "var 0..4: x :: output_var;\n\
     var bool: b :: output_var;\n\
     constraint %s;\n\
     solve satisfy;\n"
    cond

(* Does (x = v, b = bv) extend to a model of [rows]? The only other variable a row may
   name is the big-M form's selector, so both of its values are tried. *)
let d0314_extends rows v bv =
  let holds aux (l : Lit.t) =
    match l.Lit.v with
    | Lit.Ge (nm, k) ->
        let value = if nm = "x" then v else if nm = "b" then bv else aux in
        value >= k = l.Lit.positive
    | Lit.Eq _ | Lit.Bit _ -> failwith "d0314: a literal that is not an order literal"
  in
  List.exists
    (fun aux ->
      List.for_all
        (fun c ->
          List.fold_left
            (fun acc (a, l) -> if holds aux l then acc + a else acc)
            0 (Opb.terms c)
          >= Opb.rhs c)
        rows)
    [ 0; 1 ]

(* What one scene leaves: the fixpoint ([None] is a conflict), and the trail the engine
   wrote after the seeds, as text: each entry's variable, new domain and facts, and a
   conflict's facts. *)
let d0314_scene (_, rows, reason) cond ~lo ~hi ~hole ~b =
  with_reif ~reason rows (fun () ->
      let t = compile_src (d0314_src cond) in
      let st = t.Compile.store in
      let x = var 0 and bv = var 1 in
      ignore (Store.set_lo st x lo placeholder_pruning);
      ignore (Store.set_hi st x hi placeholder_pruning);
      (match hole with
      | Some h -> ignore (Store.remove st x h placeholder_pruning)
      | None -> ());
      (match b with
      | Some v ->
          ignore (Store.set_lo st bv v placeholder_pruning);
          ignore (Store.set_hi st bv v placeholder_pruning)
      | None -> ());
      let seeded = Store.trail_length st in
      let outcome = Engine.propagate t.Compile.engine st in
      let entries =
        List.filter
          (fun (e : Store.entry) -> e.Store.pos >= seeded)
          (Store.For_tests.trail_entries st)
        |> List.sort (fun (a : Store.entry) (b : Store.entry) ->
               compare a.Store.pos b.Store.pos)
        |> List.map (fun (e : Store.entry) ->
               Printf.sprintf "%s -> %s because %s" (Store.name st e.Store.var)
                 (Domain.to_string e.Store.now)
                 (Reason.to_string e.Store.reason))
      in
      match outcome with
      | Engine.Conflict c ->
          (None, entries @ [ "conflict because " ^ Reason.to_string c.Store.c_reason ])
      | Engine.Fixpoint ->
          let dx = Store.get st x and db = Store.get st bv in
          ( Some
              (List.filter (Domain.mem dx) [ 0; 1; 2; 3; 4 ], Domain.lo db, Domain.hi db),
            entries ))

let test_d0314_rung_form () =
  let bigm = List.nth d0314_settings 0
  and bound = List.nth d0314_settings 1
  and rung = List.nth d0314_settings 2 in
  let rung_trails_differ = ref 0 in
  List.iter
    (fun (cond, pred) ->
      let rows_of (_, r, reason) =
        with_reif ~reason r (fun () ->
            Encoding.For_tests.constraints (compile_src (d0314_src cond)).Compile.encoding)
      in
      let width c = List.length (Opb.terms c) in
      let big = rows_of bigm and cl = rows_of bound in
      check
        (Printf.sprintf "D-0314 (a) %s: under `clauses` every row has 3 literals at most"
           cond)
        (List.for_all (fun c -> width c <= 3 && Opb.rhs c = 1) cl);
      check
        (Printf.sprintf "D-0314 (a) %s: under `bigm` a row spans the whole ladder" cond)
        (List.exists (fun c -> width c >= 5) big);
      check
        (Printf.sprintf "D-0314 (a) %s: the reason setting does not change the rows" cond)
        (List.map Opb.constr_to_string cl = List.map Opb.constr_to_string (rows_of rung));
      List.iter
        (fun (what, rows) ->
          check
            (Printf.sprintf "D-0314 (b) %s: the `%s` rows define b <-> the condition" cond
               what)
            (List.for_all
               (fun v ->
                 List.for_all
                   (fun bv -> d0314_extends rows v bv = (bv = 1 = pred v))
                   [ 0; 1 ])
               [ 0; 1; 2; 3; 4 ]))
        [ ("bigm", big); ("clauses", cl) ];
      let scenes = ref 0
      and differ = ref 0
      and trail_differ = ref 0
      and conflicts = ref 0
      and moved = ref 0 in
      for lo = 0 to 4 do
        for hi = lo to 4 do
          let holes =
            None
            :: List.filter_map
                 (fun h -> if lo < h && h < hi then Some (Some h) else None)
                 [ 1; 2; 3 ]
          in
          List.iter
            (fun hole ->
              List.iter
                (fun b ->
                  incr scenes;
                  let f s = d0314_scene s cond ~lo ~hi ~hole ~b in
                  let fb, tb = f bigm and fc, tc = f bound and fr, tr = f rung in
                  if fb <> fc || fb <> fr then incr differ;
                  if tb <> tc then incr trail_differ;
                  if tb <> tr then incr rung_trails_differ;
                  match fc with
                  | None -> incr conflicts
                  | Some (xs, blo, bhi) ->
                      if
                        (List.length xs < hi - lo + 1 - if hole = None then 0 else 1)
                        || (b = None && blo = bhi)
                      then incr moved)
                [ None; Some 0; Some 1 ])
            holes
        done
      done;
      check
        (Printf.sprintf
           "D-0314 (c) %s: the same fixpoint under the three settings on %d scenes (%d \
            differ)"
           cond !scenes !differ)
        (!differ = 0);
      check
        (Printf.sprintf
           "D-0314 (c') %s: `clauses` writes the trail `bigm` writes, facts included (%d \
            scenes differ)"
           cond !trail_differ)
        (!trail_differ = 0);
      check
        (Printf.sprintf
           "D-0314 (c) %s: and the scenes reach the cases (%d conflicts, %d prunings)"
           cond !conflicts !moved)
        (!conflicts > 0 && !moved > 0))
    d0314_conditions;
  check
    (Printf.sprintf
       "D-0314 (c'): rung reasons record other facts than `bigm` somewhere (%d scenes), \
        so the reason switch is live"
       !rung_trails_differ)
    (!rung_trails_differ > 0);
  (* A variable on the BITS encoding keeps the big-M rows under both settings. *)
  let saved =
    (Baguette_proof.Encoding.For_tests.default ()).Baguette_proof.Encoding.bits_above
  in
  Baguette_proof.Encoding.For_tests.update_default (fun c ->
      { c with Baguette_proof.Encoding.bits_above = Some 0 });
  let text r =
    with_reif r (fun () ->
        List.map Opb.constr_to_string
          (Encoding.For_tests.constraints
             (compile_src (d0314_src "int_eq_reif(x, 2, b)")).Compile.encoding))
  in
  let tb = text Compile.Bigm and tc = text Compile.Clauses in
  Baguette_proof.Encoding.For_tests.update_default (fun c ->
      { c with Baguette_proof.Encoding.bits_above = saved });
  check "D-0314: over a bits variable `clauses` writes the rows `bigm` writes" (tb = tc);
  check "D-0314: and those rows are over the bits"
    (List.exists (fun s -> contains_sub ~needle:"x_bit_" s) tc);
  (* (d) the model scenes, solved and checked under the three settings. *)
  match bool_models_dir with
  | None ->
      incr failures;
      Printf.printf
        "FAIL D-0314 (d): test/models was not found, so the rung scenes did NOT run. Do \
         not treat this as a pass.\n"
  | Some dir_models ->
      let dir = Filename.temp_file "baguette_d0314" "" in
      Sys.remove dir;
      Sys.mkdir dir 0o700;
      List.iter
        (fun model ->
          let src = read_file (Filename.concat dir_models (model ^ ".fzn")) in
          let run k (what, r, reason) =
            with_reif ~reason r (fun () ->
                let t, outcome, opb, pbp =
                  regular_solve dir ~file:(Printf.sprintf "%s_%d" model k) src
                in
                let proof = read_file pbp in
                run_veripb
                  ~name:
                    (Printf.sprintf "D-0314 (d) %s under `%s`: the proof verifies" model
                       what) ~build:(fun _ -> (opb, pbp));
                ( (match outcome with
                  | Search.Sat a -> Some (List.sort compare a)
                  | _ -> None),
                  List.fold_left
                    (fun n c -> n + List.length (Opb.terms c))
                    0
                    (Encoding.For_tests.constraints t.Compile.encoding),
                  proof ))
          in
          let ob, nb, pb = run 0 bigm
          and oc, nc, pc = run 1 bound
          and orr, _, _ = run 2 rung in
          check
            (Printf.sprintf "D-0314 (d) %s: the same outcome under the three settings"
               model)
            (ob = oc && ob = orr);
          check
            (Printf.sprintf
               "D-0314 (d) %s: the model is smaller under `clauses` (%d terms, %d under \
                `bigm`)"
               model nc nb)
            (nc < nb);
          (* The same search writes the same number of proof lines of each kind but for
             the `pol` lines, which cite rows and so are not compared. *)
          let count needle text =
            List.length
              (List.filter
                 (fun l -> contains_sub ~needle l)
                 (String.split_on_char '\n' text))
          in
          check
            (Printf.sprintf
               "D-0314 (d) %s: `clauses` writes as many rup lines as `bigm` (%d), the \
                same search"
               model (count " rup " pb))
            (count " rup " pb = count " rup " pc))
        [
          "reif_rung_le_hold_unsat";
          "reif_rung_le_entail_sat";
          "reif_rung_le_nothold_sat";
          "reif_rung_eq_branch_unsat";
          "reif_rung_eq_edges_sat";
          "reif_rung_eq_entail_unsat";
        ]

(* The test/models/table_*.fzn under BAGUETTE_DEBUG=1, through member's child (it solves
   any file): every D-0026 agreement check, every honoured idempotence claim. *)
let test_table_debug_models () =
  match bool_models_dir with
  | None -> check "M18-coverage-T1: test/models/ found (the table debug lane ran)" false
  | Some d ->
      let models =
        List.sort compare
          (List.filter
             (fun f ->
               String.length f > 6
               && String.sub f 0 6 = "table_"
               && Filename.check_suffix f ".fzn")
             (Array.to_list (Sys.readdir d)))
      in
      check "M18-coverage-T1: the five table models are there" (List.length models >= 5);
      List.iter
        (fun f ->
          let rc =
            Sys.command
              (Printf.sprintf "BAGUETTE_DEBUG=1 %s --member-debug %s >/dev/null 2>&1"
                 (Filename.quote Sys.executable_name)
                 (Filename.quote (Filename.concat d f)))
          in
          check
            (Printf.sprintf
               "M18-coverage-T1: %s solves under BAGUETTE_DEBUG=1, every check passing \
                (rc %d)"
               f rc)
            (rc = 0))
        models

(* ===================================================== M18-coverage-T3: circuit

   D-0217. circuit, by brute force over random small scenes: n in 3..4 nodes, root 1,
   successors declared 1..n (so R's unit rows are exercised: the self-loop and nothing
   outside S), now and then a constant successor, positions 1..n-1; random bound
   narrowings, holes punched with no facts (ROOT holes) and variables fixed by the scene,
   so that chains of fixed arcs form. The oracle is the .opb's relation written apart
   from lib/core/prop/circuit.ml: every successor in S and not its own node, and along
   every arc pos_v = pos_u + 1, pos_v = 1 out of the root, pos_u = n - 1 into it (the
   root's position 0). all_different is NOT part of it: the instance's own constraint is
   the rows. The claims of the header:

   - I-P1: no solution inside the current domains is removed, a conflict only where there
     is none;
   - CHECKING: a fixpoint with every variable of the scope fixed is a solution;
   - I-P2: a second call changes nothing;
   - every reason SOUND on its own facts over the DECLARED domains and the scene's holes;
   - P fires: some successor loses a value on two or more facts (a chain). *)
module Circuit = Baguette_core.Circuit

let test_circuit_brute_force () =
  regular_rng := 2217;
  let bad = ref 0 and scenes = ref 0 and changed = ref 0 and conflicts = ref 0 in
  let reasons = ref 0 and first_bad = ref "" and chains = ref 0 and checked = ref 0 in
  let flag what =
    incr bad;
    if !first_bad = "" then first_bad := what
  in
  for _ = 1 to 1500 do
    incr scenes;
    let n = 3 + regular_rnd 2 in
    (* var k < n: the successor of node k + 1; n + k - 1 (k >= 1): its position *)
    let decls =
      List.init n (fun k -> (Printf.sprintf "s%d" (k + 1), 1, n))
      @ List.init (n - 1) (fun k -> (Printf.sprintf "p%d" (k + 2), 1, n - 1))
    in
    let nv = (2 * n) - 1 in
    let store = mk_store decls in
    let fixed =
      Array.init n (fun _ ->
          if regular_rnd 12 = 0 then Some (1 + regular_rnd n) else None)
    in
    let name_of k = Store.name store (var k) in
    let succ =
      Array.init n (fun k ->
          match fixed.(k) with
          | Some c -> Circuit.Fixed c
          | None -> Circuit.Cell { var = var k; name = name_of k; dlo = 1; dhi = n })
    in
    let pos =
      Array.init (n - 1) (fun k ->
          Circuit.Cell { var = var (n + k); name = name_of (n + k); dlo = 1; dhi = n - 1 })
    in
    (* No proof here: any id >= 0 stands for a declared arc's row. *)
    let ge = Array.make (n * n) 0 and le = Array.make (n * n) 0 in
    let p = Circuit.make ~root:1 ~succ ~pos ~ge ~le in
    let holes = ref [] in
    for k = 0 to nv - 1 do
      let d = Store.get store (var k) in
      (match regular_rnd 8 with
      | 0 -> ignore (Store.set_lo store (var k) (Domain.lo d + 1) placeholder_pruning)
      | 1 -> ignore (Store.set_hi store (var k) (Domain.hi d - 1) placeholder_pruning)
      | (2 | 3 | 4) when k < n || regular_rnd 3 = 0 ->
          let v = Domain.lo d + regular_rnd (Domain.hi d - Domain.lo d + 1) in
          ignore (Store.set_lo store (var k) v placeholder_pruning);
          ignore (Store.set_hi store (var k) v placeholder_pruning)
      | _ -> ());
      let d = Store.get store (var k) in
      if regular_rnd 4 = 0 && Domain.hi d - Domain.lo d >= 2 then (
        let h = Domain.lo d + 1 + regular_rnd (Domain.hi d - Domain.lo d - 1) in
        holes := (k, h) :: !holes;
        ignore (Store.remove store (var k) h placeholder_pruning))
    done;
    let declared k = if k < n then (1, n) else (1, n - 1) in
    let rec words k =
      if k = nv then [ [] ]
      else
        let lo, hi = declared k in
        List.concat_map
          (fun v -> List.map (fun w -> v :: w) (words (k + 1)))
          (List.init (hi - lo + 1) (fun d -> lo + d))
    in
    let sval a k = match fixed.(k) with Some c -> c | None -> a.(k) in
    let pval a node = if node = 1 then 0 else a.(n + node - 2) in
    let sols =
      List.filter
        (fun a ->
          List.for_all
            (fun k ->
              let u = k + 1 and v = sval a k in
              v >= 1 && v <= n && v <> u
              &&
              if v = 1 then pval a u = n - 1
              else if u = 1 then pval a v = 1
              else pval a v = pval a u + 1)
            (List.init n Fun.id))
        (List.map Array.of_list (words 0))
    in
    let used k = k >= n || fixed.(k) = None in
    let inside a =
      List.for_all
        (fun k -> (not (used k)) || Domain.mem (Store.get store (var k)) a.(k))
        (List.init nv Fun.id)
    in
    let on_holes a = List.for_all (fun (k, v) -> a.(k) <> v) !holes in
    let live0 = List.filter inside sols in
    let index_of nm =
      match Store.var_named store nm with Some v -> Var.to_int v | None -> -1
    in
    let holds a (fct : Reason.fact) =
      let v = a.(index_of (Reason.fact_owner fct)) in
      if Reason.fact_is_lower fct then v >= Reason.fact_value fct
      else v <= Reason.fact_value fct
    in
    let audit what facts claim_ok =
      incr reasons;
      List.iter
        (fun a ->
          if on_holes a && List.for_all (holds a) facts && not (claim_ok a) then
            flag
              (Printf.sprintf "%s: a solution satisfies its facts [%s]" what
                 (Reason.to_string_facts facts)))
        sols
    in
    let from = Store.trail_length store in
    let before = Store.For_tests.snapshot store in
    let outcome = Circuit.propagate p store in
    for at = from to Store.trail_length store - 1 do
      let e = Store.trail_entry store at in
      let k = Var.to_int e.Store.var in
      let removed =
        List.filter (fun v -> not (Domain.mem e.Store.now v)) (Domain.to_list e.Store.old)
      in
      let facts = Reason.facts e.Store.reason in
      if k < n && List.length facts >= 2 then incr chains;
      audit
        ("the pruning of " ^ Store.name store e.Store.var)
        facts
        (fun a -> not (List.mem a.(k) removed))
    done;
    match outcome with
    | Propagator.Conflict c ->
        incr conflicts;
        audit "a conflict" (Reason.facts c.Store.c_reason) (fun _ -> false);
        if live0 <> [] then flag "a conflict on a scene with a solution"
    | Propagator.Fixpoint -> (
        if not (Store.For_tests.same_domains store before) then incr changed;
        if not (List.for_all inside live0) then flag "a solution was removed";
        if
          List.for_all
            (fun k -> (not (used k)) || Domain.is_fixed (Store.get store (var k)))
            (List.init nv Fun.id)
        then (
          incr checked;
          if List.filter inside sols = [] then flag "a fixed scope that is no solution");
        let snap = Store.For_tests.snapshot store in
        match Circuit.propagate p store with
        | Propagator.Conflict _ -> flag "the second call conflicts"
        | Propagator.Fixpoint ->
            if not (Store.For_tests.same_domains store snap) then
              flag "the second call prunes")
  done;
  if !first_bad <> "" then Printf.printf "     first violation: %s\n" !first_bad;
  check
    (Printf.sprintf
       "circuit (D-0217): I-P1, checking, I-P2 and every reason SOUND over the declared \
        domains, %d scenes (%d pruned, %d conflicts, %d reasons, %d chain prunings, %d \
        fixed scopes): no violation"
       !scenes !changed !conflicts !reasons !chains !checked)
    (!bad = 0 && !changed > 300 && !conflicts > 50 && !reasons > 1000 && !chains > 50
   && !checked > 10)

(* circuit end to end on the checker, both encodings, with all_different beside it as
   mznlib posts it. The successors are declared 1..n, so R's unit rows are on the page.
   - circuit_sat: input order, indomain_min, so every successor first tries the start of
     its chain, which P has removed (a prevent line under a decision each): SAT;
   - circuit_root_unsat: nodes 1, 2, 3 can only point among themselves, a cycle THROUGH
     the root (LE and END summed): UNSAT;
   - circuit_noroot_unsat: nodes 4, 5, 6 likewise, a cycle that avoids it (GE): UNSAT;
   - circuit_tour: below. The two UNSAT scenes close their cycle by the position rows
     (H) and all_different before any prevent line is needed; the tour is the scene
     whose trace carries the cuts. *)
let circuit_sat_src =
  {|var 1..5: s1 :: output_var;
var 1..5: s2 :: output_var;
var 1..5: s3 :: output_var;
var 1..5: s4 :: output_var;
var 1..5: s5 :: output_var;
var 1..4: p2;
var 1..4: p3;
var 1..4: p4;
var 1..4: p5;
constraint all_different_int([s1, s2, s3, s4, s5]);
constraint baguette_circuit([s1, s2, s3, s4, s5], [p2, p3, p4, p5], 1);
solve :: int_search([s1, s2, s3, s4, s5], input_order, indomain_min, complete) satisfy;
|}

let circuit_unsat_src ~closed =
  let dom k =
    if List.mem k closed then
      Printf.sprintf "{%s}"
        (String.concat "," (List.map string_of_int (List.filter (( <> ) k) closed)))
    else "1..6"
  in
  String.concat ""
    (List.init 6 (fun i ->
         Printf.sprintf "var %s: s%d :: output_var;\n" (dom (i + 1)) (i + 1))
    @ List.init 5 (fun i -> Printf.sprintf "var 1..5: p%d;\n" (i + 2))
    @ [
        "constraint all_different_int([s1, s2, s3, s4, s5, s6]);\n";
        "constraint baguette_circuit([s1, s2, s3, s4, s5, s6], [p2, p3, p4, p5, p6], 1);\n";
        "solve :: int_search([s1, s2, s3, s4, s5, s6], input_order, indomain_min, \
         complete) satisfy;\n";
      ])

(* An eight-city tour whose cost may not exceed the optimum, as satisfaction: the search
   meets conflicts, so its trace carries prevent lines and the cuts ahead of them (test_
   mutation.ml's circuit lanes use the same scene). *)
let circuit_tour_src =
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

let test_circuit_veripb () =
  let dir = Filename.temp_file "baguette_circuit" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let saved =
    (Baguette_proof.Encoding.For_tests.default ()).Baguette_proof.Encoding.bits_above
  in
  List.iter
    (fun (enc, bits) ->
      Baguette_proof.Encoding.For_tests.update_default (fun c ->
          { c with Baguette_proof.Encoding.bits_above = bits });
      let solve file src = regular_solve dir ~file:(file ^ "_" ^ enc) src in
      let _, outcome, opb, pbp = solve "circuit_sat" circuit_sat_src in
      check
        (Printf.sprintf "circuit (%s): the chain scene is SAT, its oracle accepts it" enc)
        (match outcome with Search.Sat _ -> true | _ -> false);
      run_veripb
        ~name:(Printf.sprintf "circuit (%s): the chain scene's proof verifies" enc)
        ~build:(fun _ -> (opb, pbp));
      let _, outcome, opb, pbp = solve "circuit_tour" circuit_tour_src in
      check
        (Printf.sprintf "circuit (%s): the bounded tour scene is SAT" enc)
        (match outcome with Search.Sat _ -> true | _ -> false);
      check
        (Printf.sprintf "circuit (%s): its proof carries cuts (a pol divided by 8)" enc)
        (contains_sub ~needle:" 8 d ;" (read_file pbp));
      run_veripb
        ~name:(Printf.sprintf "circuit (%s): the bounded tour scene's proof verifies" enc)
        ~build:(fun _ -> (opb, pbp));
      List.iter
        (fun (what, closed) ->
          let _, outcome, opb, pbp =
            solve ("circuit_" ^ what) (circuit_unsat_src ~closed)
          in
          check
            (Printf.sprintf "circuit (%s): the %s scene is UNSAT" enc what)
            (outcome = Search.Unsat);
          run_veripb
            ~name:
              (Printf.sprintf "circuit (%s): the %s scene's refutation verifies" enc what)
            ~build:(fun _ -> (opb, pbp)))
        [ ("root_unsat", [ 1; 2; 3 ]); ("noroot_unsat", [ 4; 5; 6 ]) ])
    [ ("order", None); ("bits", Some 0) ];
  Baguette_proof.Encoding.For_tests.update_default (fun c ->
      { c with Baguette_proof.Encoding.bits_above = saved })

(* The test/models/circuit_*.fzn under BAGUETTE_DEBUG=1, through member's child (it
   solves any file): every D-0026 agreement check, every advisor answer (I-P7). *)
let test_circuit_debug_models () =
  match bool_models_dir with
  | None -> check "M18-coverage-T3: test/models/ found (the circuit debug lane ran)" false
  | Some d ->
      let models =
        List.sort compare
          (List.filter
             (fun f ->
               String.length f > 8
               && String.sub f 0 8 = "circuit_"
               && Filename.check_suffix f ".fzn")
             (Array.to_list (Sys.readdir d)))
      in
      check "M18-coverage-T3: the four circuit models are there" (List.length models >= 4);
      List.iter
        (fun f ->
          let rc =
            Sys.command
              (Printf.sprintf "BAGUETTE_DEBUG=1 %s --member-debug %s >/dev/null 2>&1"
                 (Filename.quote Sys.executable_name)
                 (Filename.quote (Filename.concat d f)))
          in
          check
            (Printf.sprintf
               "M18-coverage-T3: %s solves under BAGUETTE_DEBUG=1, every check passing \
                (rc %d)"
               f rc)
            (rc = 0))
        models

(* ===================================================== M7-T33: alldiff conflicts learn

   D-0156. Until M7-T33 both of all_different's pigeonholes -- stage 1's Hall interval
   holding one variable too many, and stage 2's matching that cannot saturate -- reached
   the store as a push that must fail, and [Store.apply]'s [Failed] arm paired the
   derivation with [Reason.none] at every depth, so [Learn.at_conflict] saw an empty cut
   (2015_p1f_13 learned 0 clauses, D-0151 section 2). Under a decision they now carry
   their facts and their derivation is written ahead of `rup ~facts >= 1`, cumulative's
   arrangement (D-0096). At the root nothing changed.

   The two scenes are test/models/alldiff_conflict_learn_sat.fzn and
   alldiff_regin_conflict_learn_sat.fzn, inline. In each, a decision on [k] confines or
   holes x1..x3 through THREE single-variable propagators (int_le / int_ne) that all
   watch [k] and none of which watches another x, so the engine's FIFO runs all three
   before the all_different they wake: the conflict is all_different's by construction.
   Domains stay in single digits (D-0028). *)

module Learn = Baguette_core.Learn
module Learned = Baguette_core.Learned

(* Stage 1. k = 1 fixes every x to 1 (a one-value pigeonhole, RUP on one pairwise row);
   k = 2 confines three variables to {1, 2}, which no pairwise row refutes alone; k = 3
   is SAT. *)
let m7t33_stage1_src =
  "var 1..4: k :: output_var;\n\
   var 1..4: x1 :: output_var;\n\
   var 1..4: x2 :: output_var;\n\
   var 1..4: x3 :: output_var;\n\
   constraint int_le(x1,k);\n\
   constraint int_le(x2,k);\n\
   constraint int_le(x3,k);\n\
   constraint all_different_int([x1,x2,x3]);\n\
   solve :: int_search([k,x1,x2,x3], input_order, indomain_min, complete) satisfy;\n"

(* Stage 2. k = 2 punches the hole 2 in x1..x3 (int_ne, tail k <= 2): every window is
   still 1..3, so stage 1 sees a Hall interval and nothing to push, and the matching over
   {1, 3} fails -- a Regin conflict whose only facts are the holes' REMOVER's. k = 3
   moves every upper bound to 2 (a stage-1 conflict); k = 4 is SAT. *)
let m7t33_regin_src =
  "var 2..4: k :: output_var;\n\
   var 1..3: x1 :: output_var;\n\
   var 1..3: x2 :: output_var;\n\
   var 1..3: x3 :: output_var;\n\
   constraint int_ne(x1,k);\n\
   constraint int_ne(x2,k);\n\
   constraint int_ne(x3,k);\n\
   constraint all_different_int([x1,x2,x3]);\n\
   solve :: int_search([k,x1,x2,x3], input_order, indomain_min, complete) satisfy;\n"

(* (a) The conflicts themselves, driven by hand: decide k <= [at] at level 1 and look at
   what the engine hands back. *)
let m7t33_conflict_at ~title ~src ~at ~want_lit =
  let c = compile_src src in
  let store = c.Compile.store and engine = c.Compile.engine in
  let path = Filename.temp_file "baguette_m7t33" ".pbp" in
  let oc = open_out path in
  Encoding.start_proof c.Compile.encoding (Writer.create oc);
  check
    (title ^ ": the root is a fixpoint")
    (Engine.propagate engine store = Engine.Fixpoint);
  let k = Option.get (Store.var_named store "k") in
  Store.new_level store;
  ignore
    (Store.set_hi store k at
       (Reason.because ~concludes:None Reason.none (Explanation.decision (Lit.le "k" at)))
      : Store.outcome);
  (match Engine.propagate engine store with
  | Engine.Fixpoint -> check (title ^ ": the decision reaches a conflict") false
  | Engine.Conflict cf ->
      check
        (title ^ ": the conflict is all_different's (the scene is what we think it is)")
        (Engine.name_of engine cf.Store.c_prop = Alldiff.name);
      check
        (title ^ ": it is made under deriving_ahead (store.ml's c_ahead)")
        cf.Store.c_ahead;
      let lits = Reason.lits cf.Store.c_reason in
      check
        (title ^ ": it carries facts (it used to be Reason.none at every depth)")
        (lits <> []);
      check
        (Printf.sprintf "%s: the facts include %s (got %s)" title (Lit.to_string want_lit)
           (String.concat " " (List.map Lit.to_string lits)))
        (List.mem want_lit lits);
      check
        (title ^ ": no fact is listed twice")
        (List.length (List.sort_uniq compare (Reason.facts cf.Store.c_reason))
        = List.length (Reason.facts cf.Store.c_reason));
      check
        (title ^ ": the reason and the justification agree (D-0026)")
        (Store.For_tests.agreement_holds store
           (Reason.because ~concludes:None
              (Reason.facts cf.Store.c_reason)
              cf.Store.c_why));
      check
        (title ^ ": Learn.at_conflict returns Some")
        (Option.is_some
           (Learn.at_conflict store cf ~scope_of:(Engine.scope engine)
              ~decl:(Learned.decl_of_encoding c.Compile.encoding))));
  close_out oc;
  try Sys.remove path with _ -> ()

(* And the root, which must NOT change: a pigeonhole at level 0 is still factless, so
   search.ml's root arm writes the derivation that closes to [0 >= 1] and every root
   refutation stays byte-identical (D-0101's split). *)
let m7t33_root_is_factless () =
  let c =
    compile_src
      "var 1..2: x1;\n\
       var 1..2: x2;\n\
       var 1..2: x3;\n\
       constraint all_different_int([x1,x2,x3]);\n\
       solve satisfy;\n"
  in
  let path = Filename.temp_file "baguette_m7t33_root" ".pbp" in
  let oc = open_out path in
  Encoding.start_proof c.Compile.encoding (Writer.create oc);
  (match Engine.propagate c.Compile.engine c.Compile.store with
  | Engine.Fixpoint -> check "M7-T33 root: the three-into-two pigeonhole conflicts" false
  | Engine.Conflict cf ->
      check "M7-T33 root: the root pigeonhole is still factless (byte-identical root)"
        (Reason.is_empty cf.Store.c_reason));
  close_out oc;
  try Sys.remove path with _ -> ()

let test_m7t33_conflict_facts () =
  m7t33_conflict_at ~title:"M7-T33 a stage 1 (k <= 2)" ~src:m7t33_stage1_src ~at:2
    ~want_lit:(Lit.le "x3" 2);
  m7t33_conflict_at ~title:"M7-T33 a regin (k <= 2)" ~src:m7t33_regin_src ~at:2
    ~want_lit:(Lit.le "k" 2);
  m7t33_root_is_factless ()

(* (b) THE LANES, on each scene's own proof. Solved under search as the CLI does (the
   model's own order), with the audit on. SAT, so the database is not contradictory
   (D-0053), and every lane is pinned to ONE line (D-0066/D-0073: a rup is checked by
   being load-bearing, not by the model's answer):

     control    the honest proof verifies, and the run learned from the conflicts;
     standalone the conflict line stated alone against the .opb is REFUSED (I-X10: it is
                the counting argument, not reverse unit propagation) -- cumulative's lane;
     no-pol     the honest proof with the derivation ahead of that line deleted is
                refused AT that line, so the derivation is what carries it in sequence too;
     no-crossed the line without the pushed variable's UPPER bound -- the crossed opposing
                bound, which the pruning's own reason does not carry and [Store.apply]'s
                [Failed] arm warns a conflict line needs -- is refused at that line;
     no-fact    the line with its last fact (a Hall member's bound) dropped is refused at
                that line: every fact is one the derivation leaves in its row.

   Each refusal is asserted on the checker's WORDING at full strength ([rup_wording]) and
   on the line it names ("Checking error at <path>:<n>"): an exit status cannot tell a
   judgement from a parse error, and any other RUP failure in the file would match the
   wording alone. *)
let m7t33_veripb ~opb ~pbp =
  match veripb_path () with
  | None -> None
  | Some veripb ->
      let log = pbp ^ ".log" in
      let rc =
        Sys.command
          (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote veripb)
             (Filename.quote opb) (Filename.quote pbp) (Filename.quote log))
      in
      let out = read_file log in
      (try Sys.remove log with _ -> ());
      Some (rc = 0, out)

(* The line number in "Checking error at <path>:<n>" (or the June build's "Verification
   error at", D-0100). *)
let m7t33_error_line out =
  let find marker =
    let n = String.length out and m = String.length marker in
    let rec go i =
      if i + m > n then None
      else if String.sub out i m = marker then Some (i + m)
      else go (i + 1)
    in
    go 0
  in
  match
    match find "Checking error at " with
    | Some _ as r -> r
    | None -> find "Verification error at "
  with
  | None -> None
  | Some start -> (
      let stop = ref start in
      while !stop < String.length out && out.[!stop] <> '\n' do
        incr stop
      done;
      let tail = String.sub out start (!stop - start) in
      match String.rindex_opt tail ':' with
      | None -> None
      | Some c -> int_of_string_opt (String.sub tail (c + 1) (String.length tail - c - 1))
      )

let m7t33_write path lines =
  let oc = open_out path in
  List.iter
    (fun l ->
      output_string oc l;
      output_char oc '\n')
    lines;
  close_out oc

(* A refusal lane: [lines] written as a proof, refused at the RUP wording AT [at] (1-based). *)
let m7t33_refused ~name ~opb ~pbp ~at lines =
  m7t33_write pbp lines;
  match m7t33_veripb ~opb ~pbp with
  | None -> check (name ^ ": veripb is available (a missing checker is a FAILURE)") false
  | Some (true, _) -> check (name ^ ": REFUSED (veripb accepted the mutated proof)") false
  | Some (false, out) ->
      let ok_word = contains_sub ~needle:rup_wording out in
      let line = m7t33_error_line out in
      check
        (Printf.sprintf "%s: REFUSED at the RUP wording, at line %d (got %s)" name at
           (match line with Some n -> string_of_int n | None -> "no line"))
        (ok_word && line = Some at);
      if not (ok_word && line = Some at) then Printf.printf "     veripb said: %s\n" out

let m7t33_lane ~title ~src ~min_learned ~line ~mutants =
  let c = compile_src src in
  let dir = Filename.temp_file "baguette_m7t33_lane" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "m.opb" and pbp = Filename.concat dir "m.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "M7-T33" ] c.Compile.encoding oc;
  close_out oc;
  let n_model = Encoding.For_tests.n_constraints c.Compile.encoding in
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof c.Compile.encoding writer;
  let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
  let stats = Search.stats_create () in
  let outcome =
    Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
      ~check:(fun _ -> true)
      ~stats ?order:c.Compile.order ()
  in
  close_out oc;
  check (title ^ ": SAT") (match outcome with Search.Sat _ -> true | _ -> false);
  check
    (Printf.sprintf "%s: learned %d >= %d (0 before M7-T33)" title stats.Search.n_learned
       min_learned)
    (stats.Search.n_learned >= min_learned);
  let honest = String.split_on_char '\n' (read_file pbp) in
  (match m7t33_veripb ~opb ~pbp with
  | Some (true, _) -> check (title ^ " control: the honest proof verifies (I-X1)") true
  | Some (false, out) ->
      Printf.printf "     veripb said: %s\n" out;
      check (title ^ " control: the honest proof verifies (I-X1)") false
  | None -> check (title ^ ": veripb is available (a missing checker is a FAILURE)") false);
  let arr = Array.of_list honest in
  let idx = ref (-1) in
  Array.iteri
    (fun i l ->
      if !idx < 0 && String.equal (Writer.For_tests.strip_label l) line then idx := i)
    arr;
  if !idx < 0 then (
    check (Printf.sprintf "%s: the conflict line `%s` is on the page" title line) false;
    (* What a re-pin needs: every rup the derive-ahead path wrote. *)
    Array.iteri
      (fun i l ->
        if
          i > 0
          && starts_with_str "rup " (Writer.For_tests.strip_label l)
          && starts_with_str "pol " (Writer.For_tests.strip_label arr.(i - 1))
        then
          Printf.printf "     after a pol, line %d: %s\n" (i + 1)
            (Writer.For_tests.strip_label l))
      arr)
  else
    let i = !idx in
    check (Printf.sprintf "%s: the conflict line `%s` is on the page" title line) true;
    check
      (title ^ ": a pol is written immediately ahead of it (c_ahead)")
      (i > 0 && starts_with_str "pol " (Writer.For_tests.strip_label arr.(i - 1)));
    (match cumul_standalone ~dir ~opb ~n:n_model line with
    | Some (false, log) ->
        check
          (title ^ " standalone: REFUSED at the RUP wording (I-X10)")
          (contains_sub ~needle:rup_wording log)
    | Some (true, _) ->
        check
          (title ^ " standalone: REFUSED (it verified alone: no I-X10 obligation)")
          false
    | None -> check (title ^ ": veripb is available for the standalone lane") false);
    let mutated = Filename.concat dir "mutated.pbp" in
    (* no-pol: line [i] (0-based) moves up to line [i] (1-based) once [i - 1] is gone. *)
    m7t33_refused ~name:(title ^ " no-pol") ~opb ~pbp:mutated ~at:i
      (List.filteri (fun j _ -> j <> i - 1) honest);
    (* Each mutant replaces the pinned line's body, its label kept, so nothing that
       cites the line stops parsing and the checker has to judge it. *)
    let label = String.sub arr.(i) 0 (String.length arr.(i) - String.length line) in
    List.iter
      (fun (name, body) ->
        m7t33_refused
          ~name:(title ^ " " ^ name)
          ~opb ~pbp:mutated ~at:(i + 1)
          (List.mapi (fun j x -> if j = i then label ^ body else x) honest))
      mutants;
    List.iter
      (fun f -> try Sys.remove f with _ -> ())
      [
        opb;
        pbp;
        mutated;
        Filename.concat dir "standalone.pbp";
        Filename.concat dir "standalone.log";
      ];
    try Sys.rmdir dir with _ -> ()

let test_m7t33_lanes () =
  m7t33_lane ~title:"M7-T33 b stage 1" ~src:m7t33_stage1_src ~min_learned:2
    ~line:"rup +1 x3_ge_3 +1 x1_ge_3 +1 x2_ge_3 >= 1 ;"
    ~mutants:
      [
        ("no-crossed", "rup +1 x1_ge_3 +1 x2_ge_3 >= 1 ;");
        ("no-fact", "rup +1 x3_ge_3 +1 x1_ge_3 >= 1 ;");
      ];
  (* One fact only (k <= 2, listed once), so no fact can be dropped without corrupting
     the claim itself rather than its reason (test_mutation.ml's trap 3). *)
  m7t33_lane ~title:"M7-T33 b regin" ~src:m7t33_regin_src ~min_learned:2
    ~line:"rup +1 k_ge_3 >= 1 ;" ~mutants:[]

let () =
  test_m7t33_conflict_facts ();
  test_m7t33_lanes ()

(* ============================================ M18-coverage-T11: gcc conflicts learn

   D-0234. Until M18-coverage-T11 every global_cardinality conflict -- rule A's pigeonhole
   and rule C's shortfall/surplus -- reached the store as a push that must fail, paired with
   [Reason.none] at every depth, so [Learn.at_conflict] saw an empty cut (rotating-workforce:
   82 to 99.9 % of conflicts unlearned, D-0232). Under a decision the push is now the
   conflict, with its facts plus the crossed bound, derived ahead. And the facts are TIGHT:
   a variable whose terms the counting clears for free is named with no literal.

   The scenes are test/models/gcc_conflict_learn_sat.fzn (rule A) and
   gcc_count_conflict_learn_sat.fzn (rule C), inline (their comments say why each line is
   there). Domains stay in single digits (D-0028). *)

module Gcc = Baguette_core.Gcc

let t11_rule_a_src =
  "var 1..4: k :: output_var;\n\
   var 1..4: x1 :: output_var;\n\
   var 1..4: x2 :: output_var;\n\
   var 1..4: x3 :: output_var;\n\
   var 1..4: t :: output_var;\n\
   var 0..1: c1;\n\
   var 0..1: c2;\n\
   constraint int_le(x1,k);\n\
   constraint int_le(x2,k);\n\
   constraint int_le(x3,k);\n\
   constraint int_le(t,3);\n\
   constraint fzn_global_cardinality([x1,x2,x3,t],[1,2],[c1,c2]);\n\
   solve :: int_search([k,x1,x2,x3,t], input_order, indomain_min, complete) satisfy;\n"

let t11_rule_c_src =
  "var 1..4: k :: output_var;\n\
   var 1..3: x1 :: output_var;\n\
   var 1..3: x2 :: output_var;\n\
   var 1..3: x3 :: output_var;\n\
   var 0..3: c3 :: output_var;\n\
   constraint int_le(x1,k);\n\
   constraint int_le(x2,k);\n\
   constraint int_lin_le([-1,-1],[c3,k],-4);\n\
   constraint fzn_global_cardinality([x1,x2,x3],[3],[c3]);\n\
   solve :: int_search([k,x1,x2,x3,c3], input_order, indomain_min, complete) satisfy;\n"

(* (a) Driven by hand: decide k <= [at] at level 1 and look at the conflict. *)
let t11_conflict_at ~title ~src ~at ~want ~absent =
  let c = compile_src src in
  let store = c.Compile.store and engine = c.Compile.engine in
  let path = Filename.temp_file "baguette_t11" ".pbp" in
  let oc = open_out path in
  Encoding.start_proof c.Compile.encoding (Writer.create oc);
  check
    (title ^ ": the root is a fixpoint")
    (Engine.propagate engine store = Engine.Fixpoint);
  let k = Option.get (Store.var_named store "k") in
  Store.new_level store;
  ignore
    (Store.set_hi store k at
       (Reason.because ~concludes:None Reason.none (Explanation.decision (Lit.le "k" at)))
      : Store.outcome);
  (match Engine.propagate engine store with
  | Engine.Fixpoint -> check (title ^ ": the decision reaches a conflict") false
  | Engine.Conflict cf ->
      check
        (title
       ^ ": the conflict is global_cardinality's (the scene is what we think it is)")
        (Engine.name_of engine cf.Store.c_prop = Gcc.name);
      check (title ^ ": it is made under deriving_ahead (c_ahead)") cf.Store.c_ahead;
      let lits = Reason.lits cf.Store.c_reason in
      let shown = String.concat " " (List.map Lit.to_string lits) in
      check
        (title ^ ": it carries facts (it used to be Reason.none at every depth)")
        (lits <> []);
      List.iter
        (fun l ->
          check
            (Printf.sprintf "%s: the facts include %s (got %s)" title (Lit.to_string l)
               shown)
            (List.mem l lits))
        want;
      List.iter
        (fun name ->
          check
            (Printf.sprintf
               "%s: no literal of %s, which the counting does not read (got %s)" title
               name shown)
            (not (List.exists (fun l -> String.equal (Lit.owner l.Lit.v) name) lits)))
        absent;
      check
        (title ^ ": no fact is listed twice")
        (List.length (List.sort_uniq compare (Reason.facts cf.Store.c_reason))
        = List.length (Reason.facts cf.Store.c_reason));
      check
        (title ^ ": the reason and the justification agree (D-0026)")
        (Store.For_tests.agreement_holds store
           (Reason.because ~concludes:None
              (Reason.facts cf.Store.c_reason)
              cf.Store.c_why));
      check
        (title ^ ": Learn.at_conflict returns Some")
        (Option.is_some
           (Learn.at_conflict store cf ~scope_of:(Engine.scope engine)
              ~decl:(Learned.decl_of_encoding c.Compile.encoding))));
  close_out oc;
  try Sys.remove path with _ -> ()

(* The root must NOT change: gcc's pigeonhole at level 0 is still factless, so every root
   refutation stays byte-identical. *)
let t11_root_is_factless () =
  let c =
    compile_src
      "var 1..2: x1;\n\
       var 1..2: x2;\n\
       var 1..2: x3;\n\
       var 0..1: c1;\n\
       var 0..1: c2;\n\
       constraint fzn_global_cardinality([x1,x2,x3],[1,2],[c1,c2]);\n\
       solve satisfy;\n"
  in
  let path = Filename.temp_file "baguette_t11_root" ".pbp" in
  let oc = open_out path in
  Encoding.start_proof c.Compile.encoding (Writer.create oc);
  (match Engine.propagate c.Compile.engine c.Compile.store with
  | Engine.Fixpoint ->
      check "M18-coverage-T11 root: the three-into-two pigeonhole conflicts" false
  | Engine.Conflict cf ->
      check
        "M18-coverage-T11 root: the root pigeonhole is still factless (byte-identical \
         root)"
        (Reason.is_empty cf.Store.c_reason));
  close_out oc;
  try Sys.remove path with _ -> ()

(* (b) The lanes, on each scene's own proof, solved as the CLI does with the audit on.
   [counting] says whether the line is a counting argument (rule A: refused standalone and
   without its pol, I-X10) or RUP against one model row (rule C's upper push, whose line
   needs no derivation ahead and verifies alone -- the lane asserts that too, so a change
   that makes it need one is seen). *)
let t11_lane ~title ~src ~min_learned ~line ~counting ~mutants =
  let c = compile_src src in
  let dir = Filename.temp_file "baguette_t11_lane" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "m.opb" and pbp = Filename.concat dir "m.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "M18-coverage-T11" ] c.Compile.encoding oc;
  close_out oc;
  let n_model = Encoding.For_tests.n_constraints c.Compile.encoding in
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof c.Compile.encoding writer;
  let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
  let stats = Search.stats_create () in
  let outcome =
    Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
      ~check:(fun _ -> true)
      ~stats ?order:c.Compile.order ()
  in
  close_out oc;
  check (title ^ ": SAT") (match outcome with Search.Sat _ -> true | _ -> false);
  check
    (Printf.sprintf "%s: learned %d >= %d (0 before M18-coverage-T11)" title
       stats.Search.n_learned min_learned)
    (stats.Search.n_learned >= min_learned);
  let honest = String.split_on_char '\n' (read_file pbp) in
  (match m7t33_veripb ~opb ~pbp with
  | Some (true, _) -> check (title ^ " control: the honest proof verifies (I-X1)") true
  | Some (false, out) ->
      Printf.printf "     veripb said: %s\n" out;
      check (title ^ " control: the honest proof verifies (I-X1)") false
  | None -> check (title ^ ": veripb is available (a missing checker is a FAILURE)") false);
  let arr = Array.of_list honest in
  let idx = ref (-1) in
  Array.iteri
    (fun i l ->
      if !idx < 0 && String.equal (Writer.For_tests.strip_label l) line then idx := i)
    arr;
  (if !idx < 0 then (
     check (Printf.sprintf "%s: the conflict line `%s` is on the page" title line) false;
     Array.iteri
       (fun i l ->
         if
           i > 0
           && starts_with_str "rup " (Writer.For_tests.strip_label l)
           && starts_with_str "pol " (Writer.For_tests.strip_label arr.(i - 1))
         then
           Printf.printf "     after a pol, line %d: %s\n" (i + 1)
             (Writer.For_tests.strip_label l))
       arr)
   else
     let i = !idx in
     check (Printf.sprintf "%s: the conflict line `%s` is on the page" title line) true;
     check
       (title ^ ": a pol is written immediately ahead of it (c_ahead)")
       (i > 0 && starts_with_str "pol " (Writer.For_tests.strip_label arr.(i - 1)));
     let mutated = Filename.concat dir "mutated.pbp" in
     (match cumul_standalone ~dir ~opb ~n:n_model line with
     | Some (false, log) ->
         check
           (title ^ " standalone: REFUSED at the RUP wording (I-X10)")
           (counting && contains_sub ~needle:rup_wording log)
     | Some (true, _) ->
         check
           (title
           ^
           if counting then
             " standalone: REFUSED (it verified alone: no I-X10 obligation)"
           else " standalone: verifies alone (RUP against its one model row)")
           (not counting)
     | None -> check (title ^ ": veripb is available for the standalone lane") false);
     if counting then
       m7t33_refused ~name:(title ^ " no-pol") ~opb ~pbp:mutated ~at:i
         (List.filteri (fun j _ -> j <> i - 1) honest);
     let label = String.sub arr.(i) 0 (String.length arr.(i) - String.length line) in
     List.iter
       (fun (name, body) ->
         m7t33_refused
           ~name:(title ^ " " ^ name)
           ~opb ~pbp:mutated ~at:(i + 1)
           (List.mapi (fun j x -> if j = i then label ^ body else x) honest))
       mutants;
     try Sys.remove mutated with _ -> ());
  List.iter
    (fun f -> try Sys.remove f with _ -> ())
    [
      opb; pbp; Filename.concat dir "standalone.pbp"; Filename.concat dir "standalone.log";
    ];
  try Sys.rmdir dir with _ -> ()

let test_t11_gcc_conflicts () =
  let a = t11_rule_a_src and cc = t11_rule_c_src in
  t11_conflict_at ~title:"M18-coverage-T11 a rule A (k <= 2)" ~src:a ~at:2
    ~want:[ Lit.le "x1" 2; Lit.le "x2" 2; Lit.le "x3" 2 ]
    ~absent:[ "t" ];
  t11_conflict_at ~title:"M18-coverage-T11 a rule C (k <= 2)" ~src:cc ~at:2
    ~want:[ Lit.le "x1" 2; Lit.le "x2" 2; Lit.ge "c3" 2 ]
    ~absent:[ "x3" ];
  t11_root_is_factless ();
  t11_lane ~title:"M18-coverage-T11 b rule A" ~src:a ~min_learned:2
    ~line:"rup +1 x1_ge_3 +1 x2_ge_3 +1 x3_ge_3 >= 1 ;" ~counting:true
    ~mutants:
      [
        ("no-surplus", "rup +1 x1_ge_3 +1 x2_ge_3 >= 1 ;");
        ("no-fact", "rup +1 x2_ge_3 +1 x3_ge_3 >= 1 ;");
      ];
  t11_lane ~title:"M18-coverage-T11 b rule C" ~src:cc ~min_learned:2
    ~line:"rup +1 x1_ge_3 +1 x2_ge_3 +1 ~c3_ge_2 >= 1 ;" ~counting:false
    ~mutants:
      [
        ("no-crossed", "rup +1 x1_ge_3 +1 x2_ge_3 >= 1 ;");
        ("no-fact", "rup +1 x2_ge_3 +1 ~c3_ge_2 >= 1 ;");
      ]

let () = test_t11_gcc_conflicts ()

(* ============================================ M18-coverage-ne: int_lin_ne conflicts learn

   D-0238. Until M18-coverage-ne an all-fixed int_lin_ne / int_ne violation was reported
   with [Reason.none] at every depth, so [Learn.at_conflict] saw an empty cut
   (gcc-benchmark l42_3: 9 019 of 9 714 conflicts unlearned at 20 000 nodes, D-0234).
   Under a decision the conflict now carries every term's fixing facts; at the root it is
   still factless.

   The scene is test/models/ne_conflict_learn_sat.fzn, inline: x = k and y = k, both
   through int_lin_eq rows that watch k, so the decision k <= 1 fixes x and y in one
   engine pass and x + y <> 2 sees both fixed -- the conflict is int_lin_ne's by
   construction. Learning k >= 2 from it, the search lands on k = x = y = 2 (SAT, D-0053).
   Run over the ORDER encoding and over BITS (x, y, k all width 3, so on bits at 0). *)

let ne_conflict_src =
  "var 1..4: k :: output_var;\n\
   var 1..4: x :: output_var;\n\
   var 1..4: y :: output_var;\n\
   constraint int_lin_eq([1,-1],[x,k],0);\n\
   constraint int_lin_eq([1,-1],[y,k],0);\n\
   constraint int_lin_ne([1,1],[x,y],2);\n\
   solve :: int_search([k,x,y], input_order, indomain_min, complete) satisfy;\n"

let with_bits bits f =
  let saved =
    (Baguette_proof.Encoding.For_tests.default ()).Baguette_proof.Encoding.bits_above
  in
  Baguette_proof.Encoding.For_tests.update_default (fun c ->
      { c with Baguette_proof.Encoding.bits_above = bits });
  Fun.protect
    ~finally:(fun () ->
      Baguette_proof.Encoding.For_tests.update_default (fun c ->
          { c with Baguette_proof.Encoding.bits_above = saved }))
    f

(* (a) Driven by hand: decide k <= 1 at level 1 and look at the conflict. *)
let ne_conflict_at ~title =
  let c = compile_src ne_conflict_src in
  let store = c.Compile.store and engine = c.Compile.engine in
  let path = Filename.temp_file "baguette_ne_conflict" ".pbp" in
  let oc = open_out path in
  Encoding.start_proof c.Compile.encoding (Writer.create oc);
  check
    (title ^ ": the root is a fixpoint")
    (Engine.propagate engine store = Engine.Fixpoint);
  let k = Option.get (Store.var_named store "k") in
  Store.new_level store;
  ignore
    (Store.set_hi store k 1
       (Reason.because ~concludes:None Reason.none (Explanation.decision (Lit.le "k" 1)))
      : Store.outcome);
  (match Engine.propagate engine store with
  | Engine.Fixpoint -> check (title ^ ": the decision reaches a conflict") false
  | Engine.Conflict cf ->
      check
        (title ^ ": the conflict is int_lin_ne's (the scene is what we think it is)")
        (Engine.name_of engine cf.Store.c_prop = Ne.name);
      let lits = Reason.lits cf.Store.c_reason in
      let shown = String.concat " " (List.map Lit.to_string lits) in
      check
        (Printf.sprintf
           "%s: the facts are exactly x <= 1 and y <= 1 (x >= 1, y >= 1 are declared and \
            have no literal; got %s)"
           title shown)
        (List.sort compare lits = List.sort compare [ Lit.le "x" 1; Lit.le "y" 1 ]);
      check
        (title ^ ": no fact is listed twice")
        (List.length (List.sort_uniq compare (Reason.facts cf.Store.c_reason))
        = List.length (Reason.facts cf.Store.c_reason));
      check
        (title ^ ": the reason and the justification agree (D-0026)")
        (Store.For_tests.agreement_holds store
           (Reason.because ~concludes:None
              (Reason.facts cf.Store.c_reason)
              cf.Store.c_why));
      check
        (title ^ ": Learn.at_conflict returns Some")
        (Option.is_some
           (Learn.at_conflict store cf ~scope_of:(Engine.scope engine)
              ~decl:(Learned.decl_of_encoding c.Compile.encoding))));
  close_out oc;
  try Sys.remove path with _ -> ()

(* The root must NOT change: an all-fixed violation at level 0 is still factless. *)
let ne_root_is_factless ~title =
  let c =
    compile_src
      "var 1..1: x;\n\
       var 1..1: y;\n\
       constraint int_lin_ne([1,1],[x,y],2);\n\
       solve satisfy;\n"
  in
  let path = Filename.temp_file "baguette_ne_root" ".pbp" in
  let oc = open_out path in
  Encoding.start_proof c.Compile.encoding (Writer.create oc);
  (match Engine.propagate c.Compile.engine c.Compile.store with
  | Engine.Fixpoint -> check (title ^ ": x + y <> 2 at x = y = 1 conflicts") false
  | Engine.Conflict cf ->
      check
        (title ^ ": the root conflict is still factless (byte-identical root)")
        (Reason.is_empty cf.Store.c_reason));
  close_out oc;
  try Sys.remove path with _ -> ()

(* (b) Under search with the audit on, as the CLI solves it. Over the order encoding the
   conflict line is pinned: it is the nogood, RUP against the A/B pair alone (so it
   verifies standalone, with nothing ahead of it), and a line claiming a weaker total
   (x >= 3 \/ y >= 3, false at the solution x = y = 2) is refused at the RUP wording. *)
let ne_lane ~title ~order_line =
  let c = compile_src ne_conflict_src in
  let dir = Filename.temp_file "baguette_ne_lane" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let opb = Filename.concat dir "m.opb" and pbp = Filename.concat dir "m.pbp" in
  let oc = open_out opb in
  Encoding.write_opb ~comments:[ "M18-coverage-ne" ] c.Compile.encoding oc;
  close_out oc;
  let n_model = Encoding.For_tests.n_constraints c.Compile.encoding in
  let oc = open_out pbp in
  let writer = Writer.create ~audit:true oc in
  Encoding.start_proof c.Compile.encoding writer;
  let ctx = Justify.create ~writer ~encoding:c.Compile.encoding in
  let stats = Search.stats_create () in
  let outcome =
    Search.solve ~engine:c.Compile.engine ~store:c.Compile.store ~ctx
      ~check:(fun _ -> true)
      ~stats ?order:c.Compile.order ()
  in
  close_out oc;
  check (title ^ ": SAT") (match outcome with Search.Sat _ -> true | _ -> false);
  check
    (Printf.sprintf "%s: learned %d >= 1 (0 before M18-coverage-ne)" title
       stats.Search.n_learned)
    (stats.Search.n_learned >= 1);
  let honest = String.split_on_char '\n' (read_file pbp) in
  (match m7t33_veripb ~opb ~pbp with
  | Some (true, _) -> check (title ^ " control: the honest proof verifies (I-X1)") true
  | Some (false, out) ->
      Printf.printf "     veripb said: %s\n" out;
      check (title ^ " control: the honest proof verifies (I-X1)") false
  | None -> check (title ^ ": veripb is available (a missing checker is a FAILURE)") false);
  (match order_line with
  | None -> ()
  | Some line -> (
      let arr = Array.of_list honest in
      let idx = ref (-1) in
      Array.iteri
        (fun i l ->
          if !idx < 0 && String.equal (Writer.For_tests.strip_label l) line then idx := i)
        arr;
      if !idx < 0 then
        check
          (Printf.sprintf "%s: the conflict line `%s` is on the page" title line)
          false
      else
        let i = !idx in
        check (Printf.sprintf "%s: the conflict line `%s` is on the page" title line) true;
        (match cumul_standalone ~dir ~opb ~n:n_model line with
        | Some (true, _) ->
            check (title ^ " standalone: verifies alone (RUP against the A/B pair)") true
        | Some (false, log) ->
            Printf.printf "     veripb said: %s\n" log;
            check (title ^ " standalone: verifies alone (RUP against the A/B pair)") false
        | None -> check (title ^ ": veripb is available for the standalone lane") false);
        let mutated = Filename.concat dir "mutated.pbp" in
        let label = String.sub arr.(i) 0 (String.length arr.(i) - String.length line) in
        m7t33_refused ~name:(title ^ " weaker-total") ~opb ~pbp:mutated ~at:(i + 1)
          (List.mapi
             (fun j x -> if j = i then label ^ "rup +1 x_ge_3 +1 y_ge_3 >= 1 ;" else x)
             honest);
        try Sys.remove mutated with _ -> ()));
  List.iter
    (fun f -> try Sys.remove f with _ -> ())
    [
      opb; pbp; Filename.concat dir "standalone.pbp"; Filename.concat dir "standalone.log";
    ];
  try Sys.rmdir dir with _ -> ()

let test_ne_conflicts () =
  List.iter
    (fun (enc, bits, order_line) ->
      with_bits bits (fun () ->
          ne_conflict_at ~title:("M18-coverage-ne a " ^ enc);
          ne_root_is_factless ~title:("M18-coverage-ne root " ^ enc);
          ne_lane ~title:("M18-coverage-ne b " ^ enc) ~order_line))
    [ ("order", None, Some "rup +1 x_ge_2 +1 y_ge_2 >= 1 ;"); ("bits", Some 0, None) ]

let () = test_ne_conflicts ()

let () =
  print_endline "\npropagator unit tests";
  test_soundness ();
  test_bounds_consistency ();
  test_idempotence ();
  test_conflict ();
  test_explanation_entailment ();
  test_order_reason ();
  test_multi_step_chain ();
  test_lin_eq_soundness ();
  test_compare_soundness ();
  test_int_eq_soundness ();
  test_checking ();
  test_new_idempotence ();
  test_lin_eq_entailment ();
  test_compare_entailment ();
  test_int_eq_entailment ();
  test_conclusion_partition ();
  run_veripb ~name:"int_lin_eq: multi-step chain, checked end to end"
    ~build:build_int_lin_eq_multi;
  run_veripb ~name:"int_le: multi-step chain, checked end to end"
    ~build:build_int_le_multi;
  run_veripb ~name:"int_lt: multi-step chain, checked end to end"
    ~build:build_int_lt_multi;
  run_veripb ~name:"int_eq: multi-step chain, checked end to end"
    ~build:build_int_eq_multi;
  test_lin_eq_pairing ();
  (* M1-T42 scene 2, per propagator: the D-0018 trace line against a scene whose fact is
     in the store alone, then the same claim with its facts deleted, which the checker
     must reject. The pair is the point: neither half means anything without the other. *)
  List.iter
    (fun (name, scene, line, factless_line) ->
      run_veripb
        ~name:
          (Printf.sprintf "%s: the pruning's D-0018 trace line, fact in the store" name)
        ~build:(fun dir ->
          write_trace_case dir ~file:(name ^ "_decision") ~scene ~factless:false
            ~expect_lines:[ line ]);
      run_veripb_rejects
        ~name:(Printf.sprintf "%s: the same claim with no facts at all" name)
        ~build:(fun dir ->
          write_trace_case dir ~file:(name ^ "_factless") ~scene ~factless:true
            ~expect_lines:[ factless_line ]))
    trace_builders;
  test_ne_clause_lits ();
  test_ne_rows ();
  test_ne_soundness ();
  test_ne_checking ();
  test_ne_idempotence ();
  run_veripb ~name:"int_ne: an interior hole, reason pinned interior" ~build:build_ne_hole;
  run_veripb ~name:"int_ne: a pruning at the pruned variable's declared bound"
    ~build:build_ne_bound;
  run_veripb ~name:"int_lin_ne: 2a+3b-c<>5, three terms, coefficients past +/-1"
    ~build:build_lin_ne;
  run_veripb ~name:"int_ne: the conflict clause" ~build:build_ne_conflict;
  run_veripb_rejects ~name:"int_ne: a rup claiming the wrong value"
    ~build:build_ne_hole_wrong;
  run_veripb_rejects ~name:"int_ne: a rup that claims its hole with no facts at all"
    ~build:build_ne_factless;
  run_veripb_rejects ~name:"int_lin_ne: a rup that claims its hole with no facts at all"
    ~build:build_lin_ne_factless;
  test_ne_selector ();
  run_veripb ~name:"ne_sat.fzn, wired as Compile would: solved and verified"
    ~build:build_ne_sat;
  run_veripb ~name:"int_ne inside a search that must branch: solved and verified"
    ~build:build_ne_search;
  test_checked_ops ();
  test_opb_row_wraps_identically ();
  test_propagators_raise_on_overflow ();
  test_compile_cap ();

  (* ------------------------------------------------- M2-T1 / M2-T2: the Booleans *)
  test_bool_clause_consistency ();
  test_bool_clause_checking ();
  test_bool_clause_idempotence ();
  test_bool_clause_unit_push ();
  test_bool_clause_conflict_reason ();
  test_bool_clause_empty_conflict ();
  test_bool_clause_rejects_non_bool ();
  test_bool2int_directions ();
  test_bool2int_hole ();
  test_bool2int_soundness ();
  test_bool2int_checking ();
  test_bool2int_idempotence ();
  test_bool2int_conflicts ();
  test_bool2int_rejects_non_bool ();
  test_bool_rows ();
  test_bool_ground_rows ();
  test_bool_type_rejections ();
  test_bool_instances_posted ();
  run_veripb ~name:"bool_clause: the unit push's reason, checked end to end"
    ~build:build_bool_clause_unit;
  run_veripb ~name:"bool_clause: the empty clause refutes, closed the I-X7 way"
    ~build:build_bool_clause_conflict;
  run_veripb_rejects ~name:"bool_clause: a rup claiming the wrong polarity"
    ~build:build_bool_clause_wrong;
  run_veripb_rejects
    ~name:"bool_clause: a rup that has dropped one of the clause's literals"
    ~build:build_bool_clause_weakened;
  run_veripb ~name:"bool2int: b -> x, lower bound" ~build:build_bool2int_b_to_x_lo;
  run_veripb ~name:"bool2int: b -> x, upper bound" ~build:build_bool2int_b_to_x_hi;
  run_veripb ~name:"bool2int: x -> b, lower bound" ~build:build_bool2int_x_to_b_lo;
  run_veripb ~name:"bool2int: x -> b, upper bound" ~build:build_bool2int_x_to_b_hi;
  run_veripb_rejects ~name:"bool2int: a rup claiming the wrong polarity"
    ~build:build_bool2int_wrong;
  run_veripb_rejects ~name:"bool2int: a rup that claims its bound with no facts at all"
    ~build:build_bool2int_factless;
  test_single_row_check_can_fire ();

  (* ---------------------------------------------- M2-T8 / D-0026: the two halves *)
  test_d0026_linear_pairing ();
  test_d0026_all_declared ();
  test_d0091_element_root_defining ();
  test_d0214_element_reason_on_demand ();
  test_d0268_element_one_entry ();
  test_d0268_table_runs ();
  test_d0155_element_add_facts_oracle ();
  test_ix6_justification_snapshot ();
  test_ix6_cross_conflict_snapshot ();
  test_d0124_reason_reads_history ();
  test_d0124_unwound_history_is_refused ();
  test_d0124_empty_deferred_reason ();
  test_no_single_row_refutes "bool_reif_unsat" "bool_reif_unsat.fzn";
  test_no_single_row_refutes "bool_channel_unsat" "bool_channel_unsat.fzn";

  (* ------------------------------------------- M3-T2 / M3-T4: reification *)
  test_reif_dispatch_cases ();
  test_reif_eq_cases ();
  test_reif_eq_names_its_reifier ();
  test_d0314_rung_form ();
  run_veripb ~name:"reif eq: the nogood behind a reified value removal"
    ~build:build_reif_eq_nogood;
  (* ------------------------------------------------- M4-T4b: the arithmetic family *)
  test_arith_rounding ();
  test_arith_rows_brute_force ();
  test_arith_propagation ();
  test_arith_overflow ();
  test_arith_oracle_agrees ();
  test_arith_cites_its_own_row ();
  test_alldiff_filtering ();
  test_gcc_sweep ();
  test_alldiff_conclusion ();
  test_alldiff_above_level_zero ();
  test_alldiff_cites_root_bound_under_decision ();
  test_regin_filtering ();
  test_regin_consistency_oracle ();
  test_regin_staging ();
  test_regin_gate_random ();
  test_alldiff_quiet_random ();
  test_alldiff_hall_free_random ();
  test_regin_conclusion ();
  test_regin_mixed_currency ();
  test_regin_random_proofs ();
  run_veripb
    ~name:
      "alldiff (b) CONTROL: the Hall derivation over the TIGHT set is a contradiction \
       the conclusion can cite"
    ~build:(build_alldiff_hall ~take_halls:(fun s -> [ List.nth s 0; List.nth s 1 ]));
  run_veripb_rejects_saying
    ~name:
      "alldiff (b) BREAK: the same derivation over a Hall set too small for the interval \
       derives a VACUOUS row, and citing it is refused"
    ~build:(build_alldiff_hall ~take_halls:(fun s -> [ List.nth s 0 ]))
    ~saying:"is not contradicting, as specified by the hint.";
  run_veripb
    ~name:"arith D-0033: the TRUNCATING bound -7 div 2 <= -3 is RUP over the posted rows"
    ~build:(build_arith_rounding ~claim:"~q_ge_m2");
  run_veripb_rejects_saying
    ~name:"arith D-0033: the FLOORING bound -7 div 2 <= -4 is refused by the checker"
    ~build:(build_arith_rounding ~claim:"~q_ge_m3")
    ~saying:
      "The constraint is not implied by reverse unit propagation (RUP) from core and \
       derived database.";
  run_veripb ~name:"arith: the honest pol over the int_times row at v = 2"
    ~build:(build_arith_pol_break ~coeff:2);
  run_veripb_rejects_saying
    ~name:
      "arith: a pol over that row deriving z >= 3x is REJECTED (the pol is not \
       decorative)"
    ~build:(build_arith_pol_break ~coeff:3)
      (* The judgement, whole, minus the derived id: "not contradicting" is what the
         claim is about, and the id is a position in a file this scene may grow. It is
         still a complete sentence and not a fragment -- an exit status could not tell
         this from a parse error, and no other failure in this proof words itself so. *)
    ~saying:"is not contradicting, as specified by the hint.";
  test_no_single_row_refutes "arith_times_unsat" "arith_times_unsat.fzn";
  test_no_single_row_refutes "arith_abs_unsat" "arith_abs_unsat.fzn";
  test_no_single_row_refutes "arith_div_zero_unsat" "arith_div_zero_unsat.fzn";
  run_veripb_rejects_saying
    ~name:"reif eq: the same nogood with the reifier's literal dropped"
    ~build:build_reif_eq_nogood_unreified
    ~saying:
      "The constraint is not implied by reverse unit propagation (RUP) from core and \
       derived database.";
  test_maxmin_rules ();
  test_maxmin_brute_force ();
  test_maxmin_veripb ();
  test_bits_maxmin_rules ();
  test_bits_maxmin_veripb ();
  test_bits_ne_rules ();
  test_bits_ne_veripb ();
  test_bits_reif_rules ();
  test_bits_reif_veripb ();
  (* M4-T10, D-0096: cumulative. *)
  test_cumulative_soundness ();
  test_cumulative_checking ();
  test_cumulative_rows ();
  test_cumulative_timetable_fixpoint ();
  test_cumulative_pb_row ();
  (* D-0332: the Hall and capacity rows for the PB-only analysis. *)
  test_d0332_hall_rows ();
  test_d0359_element_rows ();
  test_d0372_element_log ();
  test_d0362_lazy_rungs ();
  test_cumulative_search ();
  test_cumulative_energy ();
  test_cumulative_detect_tree ();
  (* M11-complexity-T3, D-0142: Linear's scratch array. *)
  test_linear_scratch ();
  test_linear_in_range ();
  (* M7-T28, D-0146: regular. *)
  test_regular_brute_force ();
  test_regular_letter_reasons ();
  test_regular_veripb ();
  test_inverse_brute_force ();
  (* M7-T28, D-0159: member. *)
  test_member_brute_force ();
  test_member_veripb ();
  (* M7-T35, D-0189: member under the D-0026 agreement check. *)
  test_member_page_only_lemma ();
  test_member_debug_models ();
  (* M18-coverage-T1, D-0206: table. *)
  test_table_brute_force ();
  test_table_veripb ();
  test_table_debug_models ();
  (* M18-coverage-T3, D-0217: circuit. *)
  test_circuit_brute_force ();
  test_circuit_veripb ();
  test_circuit_debug_models ();
  if !failures > 0 then (
    Printf.printf "\n%d FAILURE(S)\n" !failures;
    exit 1)
  else print_endline "\nall propagator checks passed"
