(* Unit tests for lib/core/analysis.ml -- the implication graph and the cut, as data
   (M2-L2, D-0044 and its 2026-09-18 amendment).

   The four tests the roadmap row requires are (a) the oracle, (b) the stopping criterion
   as a named component, (c) the [entry.prop] break, and (d) holes. Each is a section
   below and each says in its header what it would catch.

   Two things constrain how the scenes are built, and both are deliberate:

     - **Nothing here constructs a [Reason.justified].** Every domain change comes out of
       a real propagator ([Linear], [Ne.Int_ne]) run under [Store.with_running]. A
       parallel session is adding a field to that record (D-0043) and a test that built
       one by hand would break on a change that has nothing to do with it.

     - **A decision is a posted single-term row, not a [Store.set_lo] with a hand-made
       decision reason.** [Linear.make ~row_id store [ (-1, x) ] (-3)] pushes [x >= 3] and
       its reason is EMPTY, because [row_snaps ~exclude] drops the only term -- which is
       exactly the shape [Search]'s decision push has ([Reason.none]), and exactly what
       [Analysis] treats as a root. So the scenes get real assumptions without this file
       ever naming [Reason.because].

   Domains are 0..4 throughout. D-0028 makes the order encoding width-proportional and
   these scenes emit no proof at all, but the declared width is also the brute-force
   oracle's search space, and 5^5 = 3125 is the whole of it. *)

module Domain = Baguette_core.Domain
module Counters = Baguette_core.Counters
module Store = Baguette_core.Store
module Var = Baguette_core.Var
module Reason = Baguette_core.Reason
module Propagator = Baguette_core.Propagator
module Linear = Baguette_core.Linear
module Ne = Baguette_core.Ne
module Engine = Baguette_core.Engine
module Analysis = Baguette_core.Analysis

let () = Mem_guard.install ()
let failures = ref 0

let check name cond =
  if cond then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n" name)

(* ------------------------------------------------------------------- driving a scene *)

(* A propagator instance plus the id the store will stamp its entries with. They are the
   same number in every scene but one: test (c) drives the whole scene with one step's
   [s_id] set one high, which is the only way to get a wrong [entry.prop] past a store
   that never takes an id from a propagator (M2-T7). *)
type step = { s_id : int; s_inst : Propagator.instance }

let linear_step ~id store terms rhs =
  let lin = Linear.make ~row_id:(1000 + id) store terms rhs in
  {
    s_id = id;
    s_inst = Propagator.pack ~id (module Linear : Propagator.S with type t = Linear.t) lin;
  }

let ne_step ~id store x y =
  let ne = Ne.Int_ne.make store x y in
  {
    s_id = id;
    s_inst =
      Propagator.pack ~id (module Ne.Int_ne : Propagator.S with type t = Ne.Int_ne.t) ne;
  }

let restamp s id = { s with s_id = id }

(* A deterministic mini-engine: run the steps in order, repeating while anything changed,
   and return the first conflict. Used instead of [Engine] so that a scene can be built
   with one step's stamp deliberately wrong -- [Engine.check_attribution] refuses that
   route on purpose (M2-T7), which is the behaviour to preserve, so the break goes around
   the engine rather than through it. [test_engine_agrees] below runs the same scene
   through the real engine so that nothing here rests on the mini one. *)
let run_steps store steps =
  let rec pass () =
    let before = Store.trail_length store in
    let rec go = function
      | [] -> if Store.trail_length store > before then pass () else None
      | s :: rest -> (
          match
            Store.with_running store s.s_id (fun () -> s.s_inst.Propagator.run store)
          with
          | Propagator.Conflict c -> Some c
          | Propagator.Fixpoint -> go rest)
    in
    go steps
  in
  pass ()

let vars_of_table steps id =
  let rec go = function
    | [] -> None
    | s :: rest ->
        if s.s_inst.Propagator.id = id then
          Some
            (Array.of_list
               (List.sort_uniq Int.compare
                  (List.map Var.to_int s.s_inst.Propagator.inst_vars)))
        else go rest
  in
  go steps

(* ------------------------------------------------------------------- the oracle *)

(* Brute force over the declared box. [sat] is the conjunction being tested. *)
let satisfiable ~n ~lo ~hi ~sat =
  let a = Array.make n lo in
  let rec go i =
    if i = n then sat a
    else
      let found = ref false in
      for v = lo to hi do
        a.(i) <- v;
        if (not !found) && go (i + 1) then found := true
      done;
      !found
  in
  go 0

(* A cut's facts as a predicate on an assignment. This is the half of test (a) that needs
   the model: [Analysis.holds_on_trail] is the other half. *)
let facts_hold store facts a =
  List.for_all
    (fun f ->
      match Store.var_named store (Reason.fact_owner f) with
      | None -> false
      | Some v ->
          let x = a.(Var.to_int v) in
          if Reason.fact_is_lower f then x >= Analysis.fact_value f
          else x <= Analysis.fact_value f)
    facts

(* ===================================================================== *)
(* Scene 1: a reconverging graph with a hole in it.                      *)
(*                                                                       *)
(*   vars a b c d e, all 0..4, indices 0..4                              *)
(*   model   R1  a - b <= 0     (b >= a)                                 *)
(*           R2  b - c <= 0     (c >= b)                                 *)
(*           R3  b - d <= 0     (d >= b)                                 *)
(*           R4  c + d <= 6                                              *)
(*           N   d <> e                                                  *)
(*   level 1  assume e = 3   (two single-term rows)                      *)
(*            -> N punches a HOLE in d at 3                              *)
(*   level 2  assume a >= 3                                              *)
(*            -> b >= 3, c >= 3, d >= 3 which SETTLES to 4 over the hole  *)
(*            -> R4 sees 3 + 4 = 7 > 6 and fails                         *)
(*                                                                       *)
(* The reconvergence (b implies both c and d) is what makes 1UIP stop at  *)
(* a real UIP -- b >= 3 -- rather than at the assumption, so the cut is   *)
(* not just the branch nogood M1 already had.                            *)
(* ===================================================================== *)

let names1 = [| "a"; "b"; "c"; "d"; "e" |]
let va = Var.of_int 0
let vb = Var.of_int 1
let vc = Var.of_int 2
let vd = Var.of_int 3
let ve = Var.of_int 4

let model1 a =
  a.(0) - a.(1) <= 0
  && a.(1) - a.(2) <= 0
  && a.(1) - a.(3) <= 0
  && a.(2) + a.(3) <= 6
  && a.(3) <> a.(4)

(* Ids are contiguous from 0 and in list order: [Engine] sizes its trigger array by
   them, so a sparse id set makes [Engine.create] throw rather than fail a check. *)
let build_scene1 ?(break : (int * int) option) () =
  let store = Store.create ~names:names1 ~domains:(Array.make 5 (Domain.make 0 4)) in
  let r1 = linear_step ~id:0 store [ (1, va); (-1, vb) ] 0 in
  let r2 = linear_step ~id:1 store [ (1, vb); (-1, vc) ] 0 in
  let r3 = linear_step ~id:2 store [ (1, vb); (-1, vd) ] 0 in
  let r4 = linear_step ~id:3 store [ (1, vc); (1, vd) ] 6 in
  let n = ne_step ~id:4 store vd ve in
  let model = [ r1; r2; r3; r4; n ] in
  let a_e_lo = linear_step ~id:5 store [ (-1, ve) ] (-3) in
  let a_e_hi = linear_step ~id:6 store [ (1, ve) ] 3 in
  let a_a = linear_step ~id:7 store [ (-1, va) ] (-3) in
  let all = model @ [ a_e_lo; a_e_hi; a_a ] in
  let apply_break steps =
    match break with
    | None -> steps
    | Some (target, stamp) ->
        List.map
          (fun s -> if s.s_inst.Propagator.id = target then restamp s stamp else s)
          steps
  in
  (* Level 0: nothing moves. Level 1: e is assumed 3 and the hole appears. Level 2: a is
     assumed >= 3 and the conflict follows. *)
  let c0 = run_steps store (apply_break model) in
  Store.new_level store;
  let c1 = run_steps store (apply_break (a_e_lo :: a_e_hi :: model)) in
  Store.new_level store;
  let c2 = run_steps store (apply_break (a_a :: model)) in
  (store, all, c0, c1, c2)

let scene1 () =
  match build_scene1 () with
  | store, all, None, None, Some c -> (store, all, c)
  | _ -> failwith "test_analysis: scene 1 did not reach its conflict where it should"

let cut1 criterion =
  let store, all, c = scene1 () in
  match Analysis.analyse store c ~scope_of:(vars_of_table all) ~criterion with
  | Ok t -> (store, t)
  | Error e -> failwith ("test_analysis: scene 1 " ^ Analysis.error_to_string e)

(* -------------------------------------------------- the scene is the scene we meant *)

let test_scene1_shape () =
  let store, _, c = scene1 () in
  check "scene 1: the conflict is at level 2" (Store.level store = 2);
  check "scene 1: the trail is the seven entries the comment draws"
    (Store.trail_length store = 7);
  check "scene 1: the conflict's own reason is c >= 3 and d >= 4"
    (Reason.to_string c.Store.c_reason = "c>=3 d>=4");
  check "scene 1: d settled over the hole at 3, so its bound is 4 and not 3"
    (Domain.lo (Store.get store vd) = 4 && not (Domain.mem (Store.get store vd) 3));
  check "scene 1: the conflicting row is R4" (c.Store.c_prop = 3)

(* ===================================================================== *)
(* (a) THE ORACLE.                                                       *)
(*                                                                       *)
(* Two halves, and the second is the one that matters: every literal in   *)
(* the cut holds on the trail, AND the model together with the cut is     *)
(* unsatisfiable by brute force. Non-vacuity is checked too -- a cut is   *)
(* only evidence of anything if the model ALONE is satisfiable, which it  *)
(* is: the assumptions are posted rows and are deliberately NOT part of   *)
(* the model the oracle enumerates.                                      *)
(* ===================================================================== *)

let oracle_says_valid store t =
  satisfiable ~n:5 ~lo:0 ~hi:4 ~sat:(fun a ->
      model1 a && facts_hold store (Analysis.facts t) a)
  = false

let test_oracle_non_vacuous () =
  check "(a) the model alone is satisfiable, so a cut over it is evidence of something"
    (satisfiable ~n:5 ~lo:0 ~hi:4 ~sat:model1)

let test_oracle_every_criterion () =
  List.iter
    (fun (criterion : Analysis.criterion) ->
      let store, t = cut1 criterion in
      let tag = criterion.Analysis.crit_name in
      check
        (Printf.sprintf "(a) %s: every literal of the cut holds on the trail" tag)
        (Analysis.holds_on_trail store t);
      check
        (Printf.sprintf "(a) %s: model + cut is UNSAT by brute force" tag)
        (oracle_says_valid store t);
      check (Printf.sprintf "(a) %s: the cut is non-empty" tag) (Analysis.facts t <> []))
    Analysis.criteria

(* The negation of the oracle, so that a passing oracle is known to be capable of
   failing: drop one literal from the 1UIP cut and the remainder must NOT be a valid
   nogood. Without this, "model + cut is UNSAT" would also pass for a cut that is simply
   too large to be interesting. *)
let test_oracle_can_fail () =
  let store, t = cut1 Analysis.one_uip in
  let weakened = List.tl (Analysis.facts t) in
  check "(a) break: the 1UIP cut with its first literal dropped is NOT a valid nogood"
    (satisfiable ~n:5 ~lo:0 ~hi:4 ~sat:(fun a -> model1 a && facts_hold store weakened a))

(* ===================================================================== *)
(* (b) THE STOPPING CRITERION, AS A NAMED COMPONENT.                     *)
(*                                                                       *)
(* The 1UIP rule is asserted THROUGH [postcondition_holds], which reads   *)
(* the criterion's own postcondition. It is never asserted of a cut in    *)
(* general, because for the PB path it is false: a PB constraint          *)
(* propagates by slack, so a cut carrying several conflict-level literals *)
(* can still be asserting (D-0044 amendment, Le Berre et al. 2107.13085). *)
(* [conflict_side]'s cut carries two of them here and is ACCEPTED, which  *)
(* is the M2-L6 shape; the last check below is the proof that writing the *)
(* 1UIP rule one altitude higher would have reddened for it.             *)
(* ===================================================================== *)

let test_criterion_postconditions () =
  List.iter
    (fun (criterion : Analysis.criterion) ->
      let _, t = cut1 criterion in
      let tag = criterion.Analysis.crit_name in
      check
        (Printf.sprintf "(b) %s: the cut satisfies ITS OWN postcondition" tag)
        (Analysis.postcondition_holds criterion t);
      check
        (Printf.sprintf "(b) %s: the cut records which criterion produced it" tag)
        (t.Analysis.criterion_name = tag);
      check
        (Printf.sprintf "(b) %s: the walk stopped because the criterion said so" tag)
        t.Analysis.stopped_by_criterion)
    Analysis.criteria

let test_one_uip_stops_at_a_real_uip () =
  let _, t = cut1 Analysis.one_uip in
  check "(b) 1UIP: exactly one literal from the conflict level"
    (List.length (Analysis.at_level t t.Analysis.conflict_level) = 1);
  check "(b) 1UIP: the cut is b >= 3 with the hole's two facts folded in"
    (Reason.to_string_facts (Analysis.facts t) = "b>=3 e>=3 e<=3");
  check "(b) 1UIP: it stopped at a UIP strictly inside the level, not at the assumption"
    (List.for_all (fun n -> not n.Analysis.root) (Analysis.at_level t 2));
  check "(b) 1UIP: two resolution steps, one per reconverging branch"
    (t.Analysis.resolutions = 2);
  check "(b) 1UIP: the decision cut is a different, weaker cut over the assumption"
    (let _, d = cut1 Analysis.decision_cut in
     Reason.to_string_facts (Analysis.facts d) = "e>=3 e<=3 a>=3"
     && List.for_all (fun n -> n.Analysis.root) (Analysis.at_level d 2))

let test_conflict_side_carries_several_conflict_level_literals () =
  let store, t = cut1 Analysis.conflict_side in
  check "(b) conflict-side: the cut carries TWO conflict-level literals"
    (List.length (Analysis.at_level t t.Analysis.conflict_level) = 2);
  check "(b) conflict-side: and is accepted -- oracle valid, own postcondition holds"
    (oracle_says_valid store t && Analysis.postcondition_holds Analysis.conflict_side t);
  (* THE check this row exists to get right. If the 1UIP rule had been written as an
     invariant of [Analysis.t] rather than as [one_uip]'s postcondition, this is the line
     that would have gone red -- and it would go red for M2-L6's slack criterion in
     exactly the same way. *)
  check
    "(b) SCOPING: 1UIP's postcondition is FALSE of the conflict-side cut, and that is \
     correct, not a bug"
    (not (Analysis.postcondition_holds Analysis.one_uip t))

let test_backjump_level_is_recorded_for_M2_L3 () =
  let _, t = cut1 Analysis.one_uip in
  check "(b) the cut records a level per literal (I-S4 is M2-L3's debt, not this row's)"
    (Analysis.cited_levels t = [ 1; 2 ]);
  check "(b) the backjump level is the second-highest level cited"
    (Analysis.backjump_level t = 1)

(* ===================================================================== *)
(* (c) THE BREAK: stamp [entry.prop] one high.                           *)
(*                                                                       *)
(* M2-T7 stamps the field from the engine so that no propagator can name  *)
(* the wrong id; this proves the WALK reads it back. Two breaks, and the  *)
(* second is the honest one -- see its comment.                          *)
(* ===================================================================== *)

let analyse_broken ~target ~stamp criterion =
  match build_scene1 ~break:(target, stamp) () with
  | store, all, _, _, Some c ->
      (store, all, Analysis.analyse store c ~scope_of:(vars_of_table all) ~criterion)
  | _ -> failwith "test_analysis: the broken scene did not reach its conflict"

let test_misattribution_is_caught () =
  (* R2 made the entry for c. Stamped one high it claims R3, which watches b and d and
     not c -- so the graph says a constraint implied a bound it cannot see. *)
  let _, _, r = analyse_broken ~target:1 ~stamp:2 Analysis.one_uip in
  check "(c) a mis-stamped entry.prop stops the walk instead of producing a cut"
    (match r with Error (Analysis.Misattributed _) -> true | _ -> false);
  check "(c) and the error names the entry, the id it claimed and the variable"
    (match r with
    | Error (Analysis.Misattributed { claimed; var; _ }) -> claimed = 2 && var = "c"
    | _ -> false);
  check "(c) the same scene unbroken produces a cut, so the break is what changed it"
    (match
       let store, all, c = scene1 () in
       ignore store;
       Analysis.analyse store c ~scope_of:(vars_of_table all) ~criterion:Analysis.one_uip
     with
    | Ok _ -> true
    | Error _ -> false)

let test_misattribution_that_is_not_caught () =
  (* R3 made the entry for d. One high is R4 -- which DOES watch d, because it is the row
     that then conflicted on it. So the attribution check cannot see this one, and saying
     so is the point of this test: "one high" is only detectable when the neighbouring id
     does not happen to watch the same variable, and with contiguous ids over a dense row
     set it often does. [Engine.check_attribution] (M2-T7) has exactly the same blind
     spot for exactly the same reason.

     What DOES change is the data the cut hands to M2-L3: the antecedent list names R4
     twice and never names R3, so the explicit derivation D-0040 requires would be built
     over the wrong model row. That is the observable difference, and it is asserted
     here rather than left as a comment. *)
  let _, _, r = analyse_broken ~target:2 ~stamp:3 Analysis.one_uip in
  let _, truthful = cut1 Analysis.one_uip in
  check "(c) LIMIT: a mis-stamp onto a row that also watches the variable is NOT caught"
    (match r with Ok _ -> true | Error _ -> false);
  check "(c) LIMIT: but the antecedents are then wrong, which is what M2-L3 would emit"
    (match r with
    | Ok t ->
        t.Analysis.antecedents <> truthful.Analysis.antecedents
        && (not (List.mem 2 t.Analysis.antecedents))
        && List.mem 2 truthful.Analysis.antecedents
    | Error _ -> false);
  check "(c) LIMIT: and the cut's literals are unchanged, so the oracle cannot see it"
    (match r with
    | Ok t ->
        Reason.to_string_facts (Analysis.facts t)
        = Reason.to_string_facts (Analysis.facts truthful)
    | Error _ -> false)

let test_antecedents_are_the_rows_the_cut_rests_on () =
  let _, t = cut1 Analysis.one_uip in
  check "(c) the antecedents are the conflicting row, both resolved rows, and the hole's"
    (t.Analysis.antecedents = [ 3; 2; 4; 1 ])

(* ===================================================================== *)
(* (d) HOLES.                                                            *)
(*                                                                       *)
(* An int_ne removal claims a CLAUSE (Encoding.ne_clause_lits, M1-T56),   *)
(* not a literal, so it is non-asserting and cannot be a graph node in    *)
(* the usual way; the rule is to fold its reason into the bound move that *)
(* consumed it. The first two checks assert the rule FIRED and names the  *)
(* right hole. The third is the one that makes them mean something: with  *)
(* the folded facts removed the cut is no longer a valid nogood, so the   *)
(* fold is load-bearing and a silent drop would be caught by (a).         *)
(* ===================================================================== *)

let test_hole_fold_fired () =
  let _, t = cut1 Analysis.one_uip in
  check "(d) the fold fired: exactly one hole was folded into a bound move"
    (List.length t.Analysis.folds = 1);
  check
    "(d) and it is d's hole at 3, punched by the int_ne instance, folded into d's settle"
    (match t.Analysis.folds with
    | [ f ] ->
        f.Analysis.fold_var = "d" && f.Analysis.fold_value = 3 && f.Analysis.fold_prop = 4
    | _ -> false);
  check "(d) the folded facts are in the cut, at the level the hole was punched at"
    (List.length (Analysis.at_level t 1) = 2)

let test_hole_fold_is_load_bearing () =
  let store, t = cut1 Analysis.one_uip in
  (* The cut without the hole's contribution: exactly what a walk that treated the
     settle as an ordinary bound move would have produced. *)
  let without_hole =
    List.filter (fun f -> Reason.fact_owner f <> "e") (Analysis.facts t)
  in
  check "(d) BREAK: without the folded facts the cut is NOT a valid nogood"
    (satisfiable ~n:5 ~lo:0 ~hi:4 ~sat:(fun a ->
         model1 a && facts_hold store without_hole a));
  check "(d) so the fold is load-bearing and dropping it silently would fail (a)"
    (without_hole <> Analysis.facts t)

(* ===================================================================== *)
(* Scene 2: the support fallback, and a factless root.                   *)
(*                                                                       *)
(*   vars x y v, 0..4                                                     *)
(*   model   S1  x - y <= 0     (y >= x)                                  *)
(*           S2  v - x <= -1    (x >= v + 1)                              *)
(*           S3  y + x <= 5                                               *)
(*   level 1  assume x >= 2  -> y >= 2                                    *)
(*            assume v >= 3  -> x >= 4   (x's lower bound moves AGAIN)    *)
(*            S3 sees 2 + 4 = 6 > 5 and fails                             *)
(*                                                                       *)
(* Resolving y >= 2 asks "what established x >= 2?" from a point BELOW    *)
(* the entry that later pushed x to 4. Store.lo_support names that later  *)
(* entry, so the O(1) answer is the wrong one here and the downward scan  *)
(* has to run -- which is the branch in [support_of] that would otherwise *)
(* never execute in this suite. The second assumption is also a root that *)
(* is not a level start, so it exercises the [factless] report.           *)
(* ===================================================================== *)

let names2 = [| "x"; "y"; "v" |]
let vx = Var.of_int 0
let vy = Var.of_int 1
let vv = Var.of_int 2
let model2 a = a.(0) - a.(1) <= 0 && a.(2) - a.(0) <= -1 && a.(1) + a.(0) <= 5

let scene2 () =
  let store = Store.create ~names:names2 ~domains:(Array.make 3 (Domain.make 0 4)) in
  let s1 = linear_step ~id:0 store [ (1, vx); (-1, vy) ] 0 in
  let s2 = linear_step ~id:1 store [ (1, vv); (-1, vx) ] (-1) in
  let s3 = linear_step ~id:2 store [ (1, vy); (1, vx) ] 5 in
  let a_x = linear_step ~id:3 store [ (-1, vx) ] (-2) in
  let a_v = linear_step ~id:4 store [ (-1, vv) ] (-3) in
  let all = [ s1; s2; s3; a_x; a_v ] in
  Store.new_level store;
  (* Each step runs ONCE, in this order, rather than to a fixpoint. The point of the
     scene is a stale fact: y >= 2 is read off x >= 2, and only afterwards does x move
     again. Running s1 to a fixpoint would re-derive y from the newer bound and there
     would be nothing stale left to resolve. *)
  let c =
    List.fold_left
      (fun acc s ->
        match acc with
        | Some _ -> acc
        | None -> (
            match
              Store.with_running store s.s_id (fun () -> s.s_inst.Propagator.run store)
            with
            | Propagator.Conflict c -> Some c
            | Propagator.Fixpoint -> None))
      None [ a_x; s1; a_v; s2; s3 ]
  in
  match c with
  | Some c -> (store, all, c)
  | None -> failwith "test_analysis: scene 2 did not reach its conflict"

let test_scene2_scan_fallback () =
  let store, all, c = scene2 () in
  check "scene 2: x's lower bound moved twice, so lo_support names the later entry"
    (Store.lo_support store vx = 4 && Domain.lo (Store.get store vx) = 4);
  match
    Analysis.analyse store c ~scope_of:(vars_of_table all)
      ~criterion:Analysis.decision_cut
  with
  | Error e -> check ("scene 2: " ^ Analysis.error_to_string e) false
  | Ok t ->
      check "scene 2: the O(1) lo_support/hi_support path answers most of the walk"
        (t.Analysis.o1_supports >= 3);
      check
        "scene 2: and the downward-scan fallback runs, because the O(1) answer is the \
         wrong entry for a frozen fact"
        (t.Analysis.scanned_supports >= 1);
      (* M6-T14 (D-0088): the fallback is the bound history now; on this real
         propagated trail it must answer what the downward scan answers, everywhere. *)
      let n = Store.trail_length store in
      let agree = ref true in
      List.iter
        (fun v ->
          List.iter
            (fun is_lower ->
              for value = -1 to 5 do
                for before = 0 to n + 1 do
                  if
                    Store.bound_support store ~before v ~is_lower ~value
                    <> Analysis.scan_support store ~before ~v ~is_lower ~value
                  then agree := false
                done
              done)
            [ true; false ])
        [ vx; vy; vv ];
      check "scene 2: the bound history agrees with the trail scan on every query" !agree;
      check "scene 2: the cut is over the two assumptions"
        (Reason.to_string_facts (Analysis.facts t) = "v>=3 x>=2");
      check "scene 2: oracle -- model + cut is UNSAT by brute force"
        (satisfiable ~n:3 ~lo:0 ~hi:4 ~sat:(fun a ->
             model2 a && facts_hold store (Analysis.facts t) a)
        = false);
      check "scene 2: oracle is non-vacuous -- the model alone is satisfiable"
        (satisfiable ~n:3 ~lo:0 ~hi:4 ~sat:model2);
      check "scene 2: every literal of the cut holds on the trail"
        (Analysis.holds_on_trail store t);
      check "scene 2: decision-cut's own postcondition holds"
        (Analysis.postcondition_holds Analysis.decision_cut t);
      (* I-P5's shape, reported rather than assumed away: the second assumption is a root
         that rests on no facts and is NOT the entry that opened the level, so it is not a
         decision. A search pushing one decision per level never makes one; [Store.remove]
         and [Store.fix] recording [no_facts] silently (M1-T9 to M1-T17) did. *)
      check "scene 2: the non-decision factless root is REPORTED, not silently dropped"
        (t.Analysis.factless = [ 2 ]);
      (* And the honest half of (b): 1UIP has nothing to say about a level carrying two
         assumptions, so its walk runs out of expandable nodes before its criterion is
         met. The flag says so rather than the cut pretending. *)
      let u =
        Analysis.analyse store c ~scope_of:(vars_of_table all) ~criterion:Analysis.one_uip
      in
      check
        "scene 2: 1UIP runs out of expandable nodes here and SAYS SO rather than \
         claiming its postcondition"
        (match u with
        | Ok t ->
            (not t.Analysis.stopped_by_criterion)
            && not (Analysis.postcondition_holds Analysis.one_uip t)
        | Error _ -> false)

(* ===================================================================== *)
(* The real engine reaches the same cut.                                 *)
(*                                                                       *)
(* Everything above drives propagators through a mini-engine so that the  *)
(* (c) break can get past [Engine.check_attribution]. This check exists   *)
(* so that nothing in this file rests on the mini one: the same scene     *)
(* built by [Engine.propagate] -- different wake order, real attribution  *)
(* checking -- must give a cut that passes the same oracle.               *)
(* ===================================================================== *)

let test_engine_agrees () =
  let store = Store.create ~names:names1 ~domains:(Array.make 5 (Domain.make 0 4)) in
  let r1 = linear_step ~id:0 store [ (1, va); (-1, vb) ] 0 in
  let r2 = linear_step ~id:1 store [ (1, vb); (-1, vc) ] 0 in
  let r3 = linear_step ~id:2 store [ (1, vb); (-1, vd) ] 0 in
  let r4 = linear_step ~id:3 store [ (1, vc); (1, vd) ] 6 in
  let n = ne_step ~id:4 store vd ve in
  let a_e_lo = linear_step ~id:5 store [ (-1, ve) ] (-3) in
  let a_e_hi = linear_step ~id:6 store [ (1, ve) ] 3 in
  let a_a = linear_step ~id:7 store [ (-1, va) ] (-3) in
  let model = [ r1; r2; r3; r4; n ] in
  let all = model @ [ a_e_lo; a_e_hi; a_a ] in
  let insts steps = List.map (fun s -> s.s_inst) steps in
  let e0 = Engine.create (insts model) in
  let e1 = Engine.create (insts (model @ [ a_e_lo; a_e_hi ])) in
  let e2 = Engine.create (insts all) in
  let step engine = Engine.propagate engine store in
  match step e0 with
  | Engine.Conflict _ -> check "engine: scene 1 must not fail at level 0" false
  | Engine.Fixpoint -> (
      Store.new_level store;
      match step e1 with
      | Engine.Conflict _ -> check "engine: scene 1 must not fail at level 1" false
      | Engine.Fixpoint -> (
          Store.new_level store;
          match step e2 with
          | Engine.Fixpoint ->
              check "engine: scene 1 must reach its conflict at level 2" false
          | Engine.Conflict c -> (
              match
                Analysis.analyse store c ~scope_of:(vars_of_table all)
                  ~criterion:Analysis.one_uip
              with
              | Error e -> check ("engine: " ^ Analysis.error_to_string e) false
              | Ok t ->
                  check "engine: the cut passes the same oracle"
                    (oracle_says_valid store t);
                  check "engine: every literal of the cut holds on the trail"
                    (Analysis.holds_on_trail store t);
                  check "engine: 1UIP's postcondition holds"
                    (Analysis.postcondition_holds Analysis.one_uip t);
                  check "engine: the hole fold fired here too"
                    (List.length t.Analysis.folds = 1);
                  check "engine: the cut is the same one the mini-engine reached"
                    (let _, m = cut1 Analysis.one_uip in
                     Reason.to_string_facts (Analysis.facts t)
                     = Reason.to_string_facts (Analysis.facts m)))))

(* ===================================================================== *)
(* Determinism: a cut is naturally a set, and a set iterated in hash      *)
(* order is how the gate's byte-identical requirement gets broken. Ten    *)
(* runs of the same scene must give the same cut, in the same order,      *)
(* with the same counters.                                               *)
(* ===================================================================== *)

let test_determinism () =
  let render () =
    let _, t = cut1 Analysis.one_uip in
    Printf.sprintf "%s|%s|%s|%d" (Analysis.to_string t)
      (String.concat "," (List.map string_of_int t.Analysis.antecedents))
      (String.concat "," (List.map string_of_int (Analysis.cited_levels t)))
      t.Analysis.o1_supports
  in
  let first = render () in
  let same = ref true in
  for _ = 1 to 9 do
    if render () <> first then same := false
  done;
  check "determinism: ten runs give a byte-identical cut, antecedents and counters" !same

(* Nothing in the walk may materialise a literal it does not need, and the clause is the
   negation of the cut with the declared-bound facts dropped. *)
let test_lits_are_the_negated_cut () =
  let _, t = cut1 Analysis.one_uip in
  let module Lit = Baguette_proof.Lit in
  check "the learned clause is the negation of the cut, over order literals"
    (String.concat " " (List.map Lit.to_string (Analysis.lits t))
    = "~b_ge_3 ~e_ge_3 e_ge_4")

(* M6-T16 (D-0092). [analyse] no longer folds [add_node] (map + [@] per fact) or builds
   its antecedents with [List.mem]/[@]; it runs [Frontier] and [Uniq]. The contract is
   that every consumer sees the SAME SEQUENCE, so each is compared against the old shape,
   rebuilt here literally, on a hand-built frontier that exercises every case: a merge
   that strengthens in place, a merge that keeps the existing node on a tie and on a
   weaker fact, a new slot, a new slot merged again later (it must not move), both bounds
   of one variable as distinct slots, an empty [rest], and a resolution step's removal
   followed by a fact on the removed slot (it must come back at the END). *)
(* D-0191: a hand-built node's slot, as [Analysis.locate] would give it over a store whose
   variables are named "a", "b", ... in that order. *)
let slot_of_fact fact =
  let v = Char.code (Reason.fact_owner fact).[0] - Char.code 'a' in
  (2 * v) + if Reason.fact_is_lower fact then 1 else 0

let test_merge_nodes_is_the_add_node_fold () =
  let node ?(support = 0) ?(level = 0) fact =
    {
      Analysis.fact;
      level;
      support;
      implied_by = Store.no_prop;
      root = false;
      slot = slot_of_fact fact;
    }
  in
  let ge ?support name value = node ?support (Reason.At_least { name; value; decl = 0 })
  and le ?support name value = node ?support (Reason.At_most { name; value; decl = 9 }) in
  let render ns =
    String.concat " "
      (List.map
         (fun n ->
           Printf.sprintf "%s@%d"
             (Reason.fact_to_string n.Analysis.fact)
             n.Analysis.support)
         ns)
  in
  (* The supports tag each node, so a tie that kept the wrong one of two equal facts
     shows up in the rendering. *)
  let rest = [ ge "a" 2 ~support:1; le "b" 5 ~support:2; ge "c" 1 ~support:3 ] in
  let incoming =
    [
      ge "a" 4 ~support:10 (* strengthens a's slot in place *);
      le "b" 5 ~support:11 (* a tie: the existing b@2 stays *);
      ge "d" 3 ~support:12 (* new slot *);
      le "a" 7 ~support:13 (* the OTHER bound of a: a distinct, new slot *);
      ge "c" 0 ~support:14 (* weaker: c@3 stays *);
      ge "d" 6 ~support:15 (* strengthens the new d slot; d must not move *);
      le "b" 3 ~support:16 (* strengthens b *);
      ge "e" 1 ~support:17;
      le "a" 8 ~support:18 (* weaker upper bound: a<=7 stays *);
      ge "e" 1
        ~support:19 (* a tie on a fresh slot that nothing later touches: e@17 stays *);
    ]
  in
  let reference rest ns = List.fold_left Analysis.add_node rest ns in
  let calls = ref [] in
  let mk n =
    calls := n.Analysis.support :: !calls;
    n
  in
  let frontier_of rest ns ~mk =
    let f = Analysis.Frontier.create () in
    Analysis.Frontier.add_all f rest ~mk:Fun.id;
    Analysis.Frontier.add_all f ns ~mk;
    f
  in
  let got = Analysis.Frontier.nodes (frontier_of rest incoming ~mk) in
  check "M6-T16: Frontier gives exactly the add_node fold's sequence"
    (render got = render (reference rest incoming));
  check "M6-T16: ...which is the hand-computed one (not two agreeing wrong answers)"
    (render got = "a>=4@10 b<=3@16 c>=1@3 d>=6@15 a<=7@13 e>=1@17"
    ||
    (Printf.printf "     got: %s\n" (render got);
     false));
  check "M6-T16: mk is applied once per fact, in order"
    (List.rev !calls = List.map (fun n -> n.Analysis.support) incoming);
  check "M6-T16: from an empty frontier too (the conflict's own reason)"
    (render (Analysis.Frontier.nodes (frontier_of [] incoming ~mk:Fun.id))
    = render (reference [] incoming));
  check "M6-T16: and with nothing incoming the frontier is unchanged"
    (render (Analysis.Frontier.nodes (frontier_of rest [] ~mk:Fun.id)) = render rest);
  let unkeyed = List.map (fun n -> { n with Analysis.slot = -1 }) in
  check "D-0191: nodes without a slot merge by name, to the same sequence"
    (render
       (Analysis.Frontier.nodes
          (frontier_of (unkeyed rest) (unkeyed incoming) ~mk:Fun.id))
    = render got);
  (* A resolution step: expand b (now b<=3@16), then resolve onto facts that include a
     WEAKER b and a stronger c. The old shape: filter b out, fold add_node. *)
  let f = frontier_of rest incoming ~mk:Fun.id in
  let before = Analysis.Frontier.nodes f in
  let b = List.find (fun n -> Reason.fact_owner n.Analysis.fact = "b") before in
  let step = [ le "b" 4 ~support:20; ge "c" 2 ~support:21; ge "f" 1 ~support:22 ] in
  Analysis.Frontier.remove f b;
  Analysis.Frontier.add_all f step ~mk:Fun.id;
  let old_rest =
    List.filter
      (fun m ->
        not
          (Reason.fact_owner m.Analysis.fact = "b"
          && Reason.fact_is_lower m.Analysis.fact = false
          && Reason.fact_value m.Analysis.fact = 3))
      before
  in
  check "M6-T16: a removed slot that comes back is appended at the end, as before"
    (render (Analysis.Frontier.nodes f) = render (reference old_rest step)
    && render (Analysis.Frontier.nodes f)
       = "a>=4@10 c>=2@21 d>=6@15 a<=7@13 e>=1@17 b<=4@20 f>=1@22")

(* M11-complexity-T4 (D-0152, D-0140 A1). The walk no longer passes over the frontier per
   resolution: [Frontier.at_conflict_level] is a kept count and [Frontier.best] a lazily
   cleaned heap. On random walks -- batches of facts over a few slots, both directions,
   supports that tie (one entry can move both bounds), roots, several levels -- each step
   takes [best], removes it as [analyse] does and adds a batch, and at every point the
   count must equal the filter over [Frontier.nodes], and [best] must be the node the
   fold over the list chose: largest support among the expandable ones, ties to the
   earliest cell. *)
let test_frontier_best_and_count () =
  let rng = Random.State.make [| 0x0152; 7 |] in
  let names = [| "a"; "b"; "c"; "d"; "e"; "f" |] in
  let cl = 2 in
  let expandable n = (not n.Analysis.root) && n.Analysis.level = cl in
  let fold nodes =
    List.fold_left
      (fun acc n ->
        if not (expandable n) then acc
        else
          match acc with
          | Some m when m.Analysis.support >= n.Analysis.support -> acc
          | _ -> Some n)
      None nodes
  in
  let fact () =
    let name = names.(Random.State.int rng (Array.length names)) in
    let value = Random.State.int rng 6 in
    if Random.State.bool rng then Reason.At_least { name; value; decl = 0 }
    else Reason.At_most { name; value; decl = 9 }
  in
  (* Each walk keys its nodes by slot or, every third walk, by name (D-0191). *)
  let keyed = ref true in
  let node () =
    let fact = fact () in
    {
      Analysis.fact;
      level = Random.State.int rng 4;
      support = Random.State.int rng 12;
      implied_by = Store.no_prop;
      root = Random.State.int rng 5 = 0;
      slot = (if !keyed then slot_of_fact fact else -1);
    }
  in
  let ok_count = ref true and ok_best = ref true and steps = ref 0 in
  for walk = 1 to 3000 do
    keyed := walk mod 3 <> 0;
    let f = Analysis.Frontier.create ~conflict_level:cl ~expandable () in
    Analysis.Frontier.add_all f (List.init 6 (fun _ -> node ())) ~mk:Fun.id;
    let go = ref true in
    while !go do
      incr steps;
      let ns = Analysis.Frontier.nodes f in
      if
        Analysis.Frontier.at_conflict_level f
        <> List.length (List.filter (fun n -> n.Analysis.level = cl) ns)
      then ok_count := false;
      let b = Analysis.Frontier.best f in
      (match (b, fold ns) with
      | None, None -> ()
      | Some x, Some y when x == y -> ()
      | _ -> ok_best := false);
      match b with
      | None -> go := false
      | Some n ->
          Analysis.Frontier.remove f n;
          if !steps mod 7 <> 0 then
            Analysis.Frontier.add_all f
              (List.init (Random.State.int rng 4) (fun _ -> node ()))
              ~mk:Fun.id
    done
  done;
  check
    (Printf.sprintf "D-0152 A1: the kept conflict-level count is the filter's (%d steps)"
       !steps)
    (!ok_count && !steps > 2000);
  check "D-0152 A1: Frontier.best is the fold's choice, ties to the earliest cell"
    !ok_best

let test_uniq_is_the_list_mem_append () =
  let seq = [ 4; 1; 4; 7; 1; 0; 9; 7; 3; 4; 0; 12 ] in
  let reference =
    List.fold_left (fun l p -> if List.mem p l then l else l @ [ p ]) [] seq
  in
  let u = Analysis.Uniq.create () in
  List.iter (Analysis.Uniq.add u) seq;
  check "M6-T16: Uniq keeps first-occurrence order, as List.mem/@ did"
    (Analysis.Uniq.to_list u = reference && reference = [ 4; 1; 7; 0; 9; 3; 12 ])

(* ===================================================================== *)
(* (e) M7-T27 (a2): THE DECISION CLOSURE DOES NOT EXPAND LEVEL 0.        *)
(*                                                                       *)
(* A node at level 0 rests on level-0 facts only, so resolving it away    *)
(* can add nothing but level-0 nodes, which [decision_levels] drops. The  *)
(* closure keeps it as it stands; its postcondition says "every node      *)
   (* ABOVE level 0 is a root". Measured reason in D-0124's addendum: the *)
(* closure re-expanded every root-level Linear entry at every conflict,   *)
(* and since D-0124 each expansion rebuilds the entry's reason.           *)
(*                                                                       *)
(* Scene 3, over x y u w in 0..4. Level 0: y >= 3 (factless, a root) and *)
(* x <= 2 FROM y >= 3 (a level-0 node that is NOT a root). Level 1:       *)
(* assume u >= 3; R3 (-x + u + w <= 4) pushes w <= 3 citing x <= 2 and    *)
(* u >= 3; R4 (u - w <= -1) wants w >= 4 and conflicts. The closure must  *)
(* resolve w <= 3 (level 1) and stop with x <= 2 in the cut unexpanded.   *)
(*                                                                       *)
(* Scene 4 is a ROOT conflict under the DEFAULT scope, where level 0 IS   *)
(* the conflict level and must still be resolved, as 1UIP at the root     *)
(* always was.                                                           *)
(* ===================================================================== *)

let names3 = [| "x"; "y"; "u"; "w" |]
let v3x = Var.of_int 0
let v3y = Var.of_int 1
let v3u = Var.of_int 2
let v3w = Var.of_int 3

let model3 a =
  a.(1) >= 3 && a.(0) + a.(1) <= 5 && -a.(0) + a.(2) + a.(3) <= 4 && a.(2) - a.(3) <= -1

let build_scene3 () =
  let store = Store.create ~names:names3 ~domains:(Array.make 4 (Domain.make 0 4)) in
  let r_y = linear_step ~id:0 store [ (-1, v3y) ] (-3) in
  let r_xy = linear_step ~id:1 store [ (1, v3x); (1, v3y) ] 5 in
  let r3 = linear_step ~id:2 store [ (-1, v3x); (1, v3u); (1, v3w) ] 4 in
  let r4 = linear_step ~id:3 store [ (1, v3u); (-1, v3w) ] (-1) in
  let a_u = linear_step ~id:4 store [ (-1, v3u) ] (-3) in
  let model = [ r_y; r_xy; r3; r4 ] in
  let c0 = run_steps store model in
  Store.new_level store;
  let c1 = run_steps store (a_u :: model) in
  (store, model @ [ a_u ], c0, c1)

let scene3 () =
  match build_scene3 () with
  | store, all, None, Some c -> (store, all, c)
  | _ -> failwith "test_analysis: scene 3 did not reach its conflict where it should"

let test_closure_keeps_level_0 () =
  let store, all, c = scene3 () in
  check "(e) scene 3: the conflict is at level 1" (Store.level store = 1);
  check "(e) scene 3: x <= 2 was derived at level 0 and rests on y >= 3 (not a root)"
    (Domain.hi (Store.get store v3x) = 2
    &&
    let e = Store.trail_entry store (Store.hi_support store v3x) in
    Store.level_of_index store (Store.hi_support store v3x) = 0
    && Reason.lits e.Store.reason = [ Baguette_proof.Lit.ge "y" 3 ]);
  check
    "(e) the model alone is satisfiable, so a closure over it is evidence of something"
    (satisfiable ~n:4 ~lo:0 ~hi:4 ~sat:model3);
  match
    Analysis.analyse ~scope:Analysis.Everywhere store c ~scope_of:(vars_of_table all)
      ~criterion:Analysis.decision_closure
  with
  | Error e -> failwith ("test_analysis: scene 3 " ^ Analysis.error_to_string e)
  | Ok t ->
      check "(e) the closure satisfies its own postcondition and stopped by it"
        (Analysis.postcondition_holds Analysis.decision_closure t
        && t.Analysis.stopped_by_criterion);
      check "(e) the closure is u >= 3 (level 1, a root) and x <= 2 (level 0, kept as is)"
        (Reason.to_string_facts (Analysis.facts t) = "u>=3 x<=2"
        && List.for_all
             (fun n -> n.Analysis.root || n.Analysis.level = 0)
             (Analysis.nodes t)
        && List.exists
             (fun n -> n.Analysis.level = 0 && not n.Analysis.root)
             (Analysis.nodes t));
      check "(e) it resolved the level-1 node and nothing at level 0"
        (t.Analysis.resolutions = 1);
      check "(e) the levels it names are unchanged by not expanding level 0: [1]"
        (Analysis.decision_levels t = [ 1 ] && Analysis.cited_levels t = [ 0; 1 ]);
      check "(e) every literal of the closure holds on the trail"
        (Analysis.holds_on_trail store t);
      check "(e) model + closure is UNSAT by brute force"
        (not
           (satisfiable ~n:4 ~lo:0 ~hi:4 ~sat:(fun a ->
                model3 a && facts_hold store (Analysis.facts t) a)));
      (* The negation of the oracle, so that it is known to be able to fail: without the
         decision the remainder is NOT a valid nogood. (Dropping x <= 2 instead would
         change nothing, and that is the point of this row: a level-0 fact is a
         consequence of the model, which is why the closure may leave it unexpanded.) *)
      check "(e) break: without u >= 3 the remainder is NOT a valid nogood"
        (satisfiable ~n:4 ~lo:0 ~hi:4 ~sat:(fun a ->
             model3 a
             && facts_hold store
                  (List.filter (fun f -> Reason.fact_owner f <> "u") (Analysis.facts t))
                  a))

let test_root_conflict_still_resolves_level_0 () =
  let store = Store.create ~names:names3 ~domains:(Array.make 4 (Domain.make 0 4)) in
  let r_y = linear_step ~id:0 store [ (-1, v3y) ] (-3) in
  let r_xy = linear_step ~id:1 store [ (1, v3x); (1, v3y) ] 5 in
  let r_x = linear_step ~id:2 store [ (-1, v3x) ] (-3) in
  let all = [ r_y; r_xy; r_x ] in
  match run_steps store all with
  | None -> failwith "test_analysis: scene 4 did not conflict at the root"
  | Some c -> (
      check "(e) scene 4: the conflict is at level 0" (Store.level store = 0);
      (match
         Analysis.analyse store c ~scope_of:(vars_of_table all)
           ~criterion:Analysis.decision_cut
       with
      | Error e -> failwith ("test_analysis: scene 4 " ^ Analysis.error_to_string e)
      | Ok t ->
          check
            "(e) under the default scope a root conflict still resolves level 0 (its \
             conflict level): x <= 2 goes to y >= 3"
            (t.Analysis.resolutions = 1
            && Reason.to_string_facts (Analysis.facts t) = "y>=3"
            && Analysis.postcondition_holds Analysis.decision_cut t));
      match
        Analysis.analyse ~scope:Analysis.Everywhere store c ~scope_of:(vars_of_table all)
          ~criterion:Analysis.decision_closure
      with
      | Error e -> failwith ("test_analysis: scene 4 " ^ Analysis.error_to_string e)
      | Ok t ->
          check
            "(e) the decision closure at a root conflict resolves nothing and names no \
             level, which is what a dependency set of a root conflict is"
            (t.Analysis.resolutions = 0
            && Analysis.postcondition_holds Analysis.decision_closure t
            && Analysis.decision_levels t = []))

(* ===================================================================== *)
(* (f) M7-T27 (a3): THE DECISION CLOSURE'S LEVELS OVER MEMOISED CITATIONS.*)
(*                                                                       *)
(* [Analysis.dependency_levels] must answer exactly what [decision_levels] *)
(* reads off [analyse ~scope:Everywhere ~criterion:decision_closure], on  *)
(* every scene of this file, and must not materialise a reason it has     *)
(* already walked. Three things are pinned beyond that agreement:         *)
(*                                                                       *)
(*  - scene 5 is a BOUND-SPLIT search: x >= 2 is decided at level 1 and  *)
(*    x >= 3 at level 2, and a level-1 pruning cites the weaker decision. *)
(*    The closure names {2}, not {1, 2}: the stronger decision shadows   *)
(*    the weaker one on its slot and the weaker is never expanded. A      *)
(*    per-entry union of levels -- D-0124's first addendum's remedy --    *)
(*    would name {1, 2}, which is why the memo is of CITATIONS and not of *)
(*    levels. The union is computed here as the break, and shown to be a *)
(*    strict superset.                                                   *)
(*  - scene 6 backjumps below that conflict and conflicts again through  *)
(*    the SAME level-1 entry: its memo, built at the first conflict, is   *)
(*    the same physical array and still right.                           *)
(*  - scene 3's level-0 rule (a2) is preserved: [1], and a root conflict *)
(*    names [].                                                          *)
(* ===================================================================== *)

(* Both answers for one conflict, compared. The reference is the walk over facts. *)
let agrees label store all c =
  let vars_of = vars_of_table all in
  let reference =
    Result.map Analysis.decision_levels
      (Analysis.analyse ~scope:Analysis.Everywhere store c ~scope_of:vars_of
         ~criterion:Analysis.decision_closure)
  in
  let memo = Analysis.dependency_levels store c ~scope_of:vars_of in
  check
    (Printf.sprintf "(f) %s: dependency_levels is decision_levels of the closure" label)
    (match (reference, memo) with
    | Ok a, Ok b -> a = b
    | Error _, Error _ -> true
    | _ -> false);
  memo

(* A per-entry UNION of levels, the remedy D-0124's first addendum proposed, as the
   reference it is NOT: every fact's support, resolved to its decisions, levels joined.
   Holes ignored (scene 5 has none). *)
let union_levels store c =
  let rec of_fact ~before f =
    let s, _ = Analysis.support_of store ~before f in
    if s = Store.no_support then []
    else
      let l = Store.level_of_index store s in
      if l = 0 then []
      else
        let e = Store.trail_entry store s in
        if Reason.is_empty e.Store.reason then [ l ]
        else List.concat_map (of_fact ~before:s) (Reason.facts e.Store.reason)
  in
  List.rev
    (List.sort_uniq Int.compare
       (List.concat_map
          (of_fact ~before:(Store.trail_length store))
          (Reason.facts c.Store.c_reason)))

(* Scene 5, over x w z in 0..4:
     Rw  x - 3w <= 0      (w >= x/3)
     Rz  x - z <= 0       (z >= x)
     Rc  x + w + z <= 6
   level 1: assume x >= 2 -> Rw: w >= 1 (e1, cites x >= 2); Rz: z >= 2; Rc: w <= 2,
            z <= 3, x <= 3. Fixpoint x 2..3, w 1..2, z 2..3; x = 3 is infeasible
            (z >= 3, w >= 1: 3 + 1 + 3 = 7) but no single row sees it.
   level 2: assume x >= 3 -> Rz: z >= 3 (cites x >= 3); Rc: 3 + 1 + 3 > 6, conflict
            citing x >= 3, w >= 1 and z >= 3.
   Closure: z >= 3 resolves to x >= 3 (a decision, already there); w >= 1 resolves to
   x >= 2, which arrives on x's slot while x >= 3 holds it and is dropped. {2}. *)
let names5 = [| "x"; "w"; "z" |]
let v5x = Var.of_int 0
let v5w = Var.of_int 1
let v5z = Var.of_int 2

let model5 a =
  a.(0) - (3 * a.(1)) <= 0 && a.(0) - a.(2) <= 0 && a.(0) + a.(1) + a.(2) <= 6

(* D-0374: what a second ask of the memo materialises. The memoised walk itself reads no
   deferred reason, so without BAGUETTE_DEBUG none. Under it, [Analysis.dependency_levels]
   checks its answer against the walk over facts (its Debug.check "M7-T27 (a3)": [analyse]
   with [decision_closure] and the holes folded), and that walk materialises every deferred
   reason it reads, the same ones at every call: the count is then exactly that walk's,
   measured here by running it (after the ask, so that the ask is the second one). *)
let materialised_by_a_second_ask store all c =
  let before = Counters.c.materialisations in
  let levels = Analysis.dependency_levels store c ~scope_of:(vars_of_table all) in
  let asked = Counters.c.materialisations - before in
  let walk =
    if not Baguette_core.Debug.enabled then 0
    else
      let before = Counters.c.materialisations in
      ignore
        (Analysis.analyse ~scope:Analysis.Everywhere ~holes:Analysis.Fold store c
           ~scope_of:(vars_of_table all) ~criterion:Analysis.decision_closure);
      Counters.c.materialisations - before
  in
  (levels, asked = walk)

let build_scene5 () =
  let store = Store.create ~names:names5 ~domains:(Array.make 3 (Domain.make 0 4)) in
  let rw = linear_step ~id:0 store [ (1, v5x); (-3, v5w) ] 0 in
  let rz = linear_step ~id:1 store [ (1, v5x); (-1, v5z) ] 0 in
  let rc = linear_step ~id:2 store [ (1, v5x); (1, v5w); (1, v5z) ] 6 in
  let d1 = linear_step ~id:3 store [ (-1, v5x) ] (-2) in
  let d2 = linear_step ~id:4 store [ (-1, v5x) ] (-3) in
  let model = [ rw; rz; rc ] in
  let all = model @ [ d1; d2 ] in
  let c0 = run_steps store model in
  Store.new_level store;
  let c1 = run_steps store (d1 :: model) in
  let d1_pos = Store.lo_support store v5x in
  let e1_pos = Store.lo_support store v5w in
  Store.new_level store;
  let c2 = run_steps store (d2 :: rz :: rc :: [ rw ]) in
  match (c0, c1, c2) with
  | None, None, Some c -> (store, all, model, c, d1_pos, e1_pos)
  | _ -> failwith "test_analysis: scene 5 did not reach its conflict where it should"

let test_memo_matches_the_walk_on_a_bound_split () =
  let store, all, _, c, d1_pos, e1_pos = build_scene5 () in
  check "(f) scene 5: the conflict is at level 2 and is Rc's"
    (Store.level store = 2 && c.Store.c_prop = 2);
  check "(f) scene 5: level 1 left x in 2..3, so x = 3 was not refuted by bounds"
    (Domain.lo (Store.get store v5x) = 3 && Domain.hi (Store.get store v5x) = 3);
  let e1 = Store.trail_entry store e1_pos in
  check "(f) scene 5: w >= 1 is a level-1 Linear entry, DEFERRED, citing x >= 2 alone"
    (Store.level_of_index store e1_pos = 1
    && (match e1.Store.reason with
       | Reason.Later _ -> true
       | Reason.Facts _ | Reason.Rebuilt _ -> false)
    && Reason.lits e1.Store.reason = [ Baguette_proof.Lit.ge "x" 2 ]
    && Store.level_of_index store d1_pos = 1);
  check "(f) scene 5: the model alone is satisfiable"
    (satisfiable ~n:3 ~lo:0 ~hi:4 ~sat:model5);
  (match
     Analysis.analyse ~scope:Analysis.Everywhere store c ~scope_of:(vars_of_table all)
       ~criterion:Analysis.decision_closure
   with
  | Error e -> failwith ("test_analysis: scene 5 " ^ Analysis.error_to_string e)
  | Ok t ->
      check "(f) scene 5: the closure is x >= 3 alone: x >= 2 was shadowed, not expanded"
        (Reason.to_string_facts (Analysis.facts t) = "x>=3"
        && Analysis.decision_levels t = [ 2 ]
        && Analysis.postcondition_holds Analysis.decision_closure t);
      check "(f) scene 5: it resolved w >= 1 and z >= 3, so the shadowing happened"
        (t.Analysis.resolutions = 2 && List.mem 0 t.Analysis.antecedents);
      check "(f) scene 5: model + {x >= 3} is UNSAT by brute force: the cut is a nogood"
        (not
           (satisfiable ~n:3 ~lo:0 ~hi:4 ~sat:(fun a ->
                model5 a && facts_hold store (Analysis.facts t) a))));
  check "(f) scene 5: BREAK: a per-entry union of levels names {2, 1}, a strict superset"
    (union_levels store c = [ 2; 1 ]);
  let before = Counters.c.materialisations in
  let memo = agrees "scene 5" store all c in
  check "(f) scene 5: the memoised answer is [2]" (memo = Ok [ 2 ]);
  check "(f) scene 5: the first ask materialised the deferred reasons it walked"
    (Counters.c.materialisations > before);
  check "(f) scene 5: w >= 1 now carries one citation: x >= 2's decision, level 1, a root"
    (match e1.Store.cites with
    | Some [| ct |] ->
        Analysis.cite_pos ct = d1_pos
        && Analysis.cite_level ct = 1
        && Analysis.cite_root ct && Analysis.cite_is_lower ct
    | _ -> false);
  let levels, none = materialised_by_a_second_ask store all c in
  check "(f) scene 5: asked again, the same answer and NO reason materialised"
    (levels = Ok [ 2 ] && none)

(* Scene 6: scene 5, then backjump to level 1 and conflict again through e1. The rows run
   in the other order at the new level 2, so the conflict is Rz's cross conflict on
   z <= 2 (a level-2 entry citing w >= 1) rather than Rc's -- a different path to the
   same memo. *)
let test_memo_survives_a_backjump () =
  let store, all, model, c, _, e1_pos = build_scene5 () in
  ignore (agrees "scene 6, first conflict" store all c);
  let e1 = Store.trail_entry store e1_pos in
  let cites1 = e1.Store.cites in
  check "(f) scene 6: the memo exists before the backjump" (cites1 <> None);
  Store.For_tests.backtrack_to store 1;
  check "(f) scene 6: after the backjump the level-1 entry is the same record, memo kept"
    (Store.trail_entry store e1_pos == e1
    && match (e1.Store.cites, cites1) with Some a, Some b -> a == b | _ -> false);
  Store.new_level store;
  let d2 = List.nth all 4 in
  (match run_steps store (d2 :: List.rev model) with
  | None -> failwith "test_analysis: scene 6 did not conflict again"
  | Some c' ->
      check "(f) scene 6: the second conflict is Rz's, at level 2"
        (c'.Store.c_prop = 1 && Store.level store = 2);
      (match
         Analysis.analyse ~scope:Analysis.Everywhere store c'
           ~scope_of:(vars_of_table all) ~criterion:Analysis.decision_closure
       with
      | Error e -> failwith ("test_analysis: scene 6 " ^ Analysis.error_to_string e)
      | Ok t ->
          check
            "(f) scene 6: the walk reaches w >= 1 again (Rw is an antecedent) and names \
             [2]"
            (List.mem 0 t.Analysis.antecedents && Analysis.decision_levels t = [ 2 ]));
      let memo = agrees "scene 6, second conflict" store all c' in
      check "(f) scene 6: the memoised answer after the backjump is [2]" (memo = Ok [ 2 ]);
      check "(f) scene 6: w >= 1's memo was reused, not rebuilt"
        (match (e1.Store.cites, cites1) with Some a, Some b -> a == b | _ -> false);
      let levels, none = materialised_by_a_second_ask store all c' in
      check "(f) scene 6: asked again, nothing is materialised" (levels = Ok [ 2 ] && none));
  ()

(* ===================================================================== *)
(* (g) M7-T31, D-0148: A FACTLESS PRUNING THAT SETTLED OVER A HOLE IS NOT *)
(* A ROOT.                                                               *)
(*                                                                       *)
(* Scene 7, over t p r o in 0..4:                                        *)
(*   N   o <> t                                                          *)
(*   Rr  3r - o <= 0      (o >= 3r)                                      *)
(*   Rp  p - r <= 0       (r >= p)                                       *)
(*   G   o <= 3           a single-term row: a FACTLESS push, the shape  *)
(*                        [Search.apply_globals] gives a learned unit or *)
(*                        an improving bound re-applied at a node        *)
(*   level 1: assume t = 3 (two single-term rows) -> N punches o <> 3.   *)
(*   level 2: assume p >= 1; then G pushes o <= 3, which SETTLES to o <= 2 *)
(*            over the level-1 hole; Rr: r <= 0; Rp: p >= 1 and r <= 0    *)
(*            conflict.                                                  *)
(* The conflict rests on level 1: without t = 3 the value o = 3 is open,  *)
(* r = 1, p = 1, o = 3, t = 0 satisfies everything. The trace line of the *)
(* settle says so too (it cites the hole's facts, t >= 3). Before D-0148  *)
(* the closure took G's entry for a root, pinned level 2 and named [2];   *)
(* on 2017_hrc_exp1-1-5670 that dropped a level from a branch nogood and   *)
(* 3.0.2 refused it.                                                     *)
(* ===================================================================== *)
let names7 = [| "t"; "p"; "r"; "o" |]
let v7t = Var.of_int 0
let v7p = Var.of_int 1
let v7r = Var.of_int 2
let v7o = Var.of_int 3

(* The model with G, which the scene treats as a constraint (a learned unit is one). *)
let model7 a =
  a.(3) <> a.(0) && (3 * a.(2)) - a.(3) <= 0 && a.(1) - a.(2) <= 0 && a.(3) <= 3

let test_factless_settle_is_expanded () =
  let store = Store.create ~names:names7 ~domains:(Array.make 4 (Domain.make 0 4)) in
  let n = ne_step ~id:0 store v7o v7t in
  let rr = linear_step ~id:1 store [ (3, v7r); (-1, v7o) ] 0 in
  let rp = linear_step ~id:2 store [ (1, v7p); (-1, v7r) ] 0 in
  let t_ge = linear_step ~id:3 store [ (-1, v7t) ] (-3) in
  let t_le = linear_step ~id:4 store [ (1, v7t) ] 3 in
  let p_ge = linear_step ~id:5 store [ (-1, v7p) ] (-1) in
  let g = linear_step ~id:6 store [ (1, v7o) ] 3 in
  let all = [ n; rr; rp; t_ge; t_le; p_ge; g ] in
  let c0 = run_steps store [ n; rr; rp ] in
  Store.new_level store;
  let c1 = run_steps store [ t_ge; t_le; n; rr; rp ] in
  let hole_open = Domain.mem (Store.get store v7o) 3 in
  Store.new_level store;
  let c2 = run_steps store [ p_ge; g; rr; rp; n ] in
  match (c0, c1, c2) with
  | None, None, Some c ->
      let g_pos = Store.hi_support store v7o in
      let ge = Store.trail_entry store g_pos in
      check "(g) scene 7: level 1 punched o <> 3" (not hole_open);
      check
        "(g) scene 7: G's push is factless, mid-level, and settled 3 -> 2 over the hole"
        (Reason.is_empty ge.Store.reason
        && (not (Store.is_level_start store g_pos))
        && Store.level_of_index store g_pos = 2
        && Domain.hi ge.Store.old = 4
        && Domain.hi ge.Store.now = 2);
      check "(g) scene 7: so it is NOT a root, and a decision still is"
        ((not (Analysis.rests_on_nothing store g_pos ge))
        &&
        let d = Store.lo_support store v7p in
        Analysis.rests_on_nothing store d (Store.trail_entry store d));
      check "(g) scene 7: the model is satisfiable under level 2's decision alone"
        (satisfiable ~n:4 ~lo:0 ~hi:4 ~sat:(fun a -> model7 a && a.(1) >= 1));
      check "(g) scene 7: and not under levels 1 and 2 together"
        (not
           (satisfiable ~n:4 ~lo:0 ~hi:4 ~sat:(fun a ->
                model7 a && a.(1) >= 1 && a.(0) = 3)));
      let memo = agrees "scene 7" store all c in
      check "(g) scene 7: the closure names [2; 1]: the settle's hole is folded"
        (memo = Ok [ 2; 1 ]);
      check "(g) scene 7: G's memo is the hole remover's citations, at level 1"
        (match ge.Store.cites with
        | Some a ->
            Array.length a > 0 && Array.for_all (fun ct -> Analysis.cite_level ct = 1) a
        | None -> false)
  | _ -> failwith "test_analysis: scene 7 did not reach its conflict where it should"

let test_memo_agrees_on_every_other_scene () =
  (let store, all, c = scene1 () in
   let memo = agrees "scene 1 (holes, two levels)" store all c in
   check "(f) scene 1: the closure rests on both levels" (memo = Ok [ 2; 1 ]));
  (let store, all, c = scene2 () in
   ignore (agrees "scene 2 (a bound moved twice at one level)" store all c));
  (let store, all, c = scene3 () in
   let memo = agrees "scene 3 (a2's level-0 rule)" store all c in
   check "(f) scene 3: the level-0 node is not expanded and the answer is [1]"
     (memo = Ok [ 1 ]));
  (let store = Store.create ~names:names3 ~domains:(Array.make 4 (Domain.make 0 4)) in
   let r_y = linear_step ~id:0 store [ (-1, v3y) ] (-3) in
   let r_xy = linear_step ~id:1 store [ (1, v3x); (1, v3y) ] 5 in
   let r_x = linear_step ~id:2 store [ (-1, v3x) ] (-3) in
   let all = [ r_y; r_xy; r_x ] in
   match run_steps store all with
   | None -> failwith "test_analysis: scene 4 did not conflict at the root"
   | Some c ->
       let memo = agrees "scene 4 (a root conflict)" store all c in
       check "(f) scene 4: a root conflict rests on no decision level" (memo = Ok []));
  match build_scene1 ~break:(1, 2) () with
  | store, all, _, _, Some c ->
      check "(f) scene 1 broken: a mis-stamped entry stops the memoised walk too"
        (match Analysis.dependency_levels store c ~scope_of:(vars_of_table all) with
        | Error (Analysis.Misattributed { claimed; var; _ }) -> claimed = 2 && var = "c"
        | _ -> false)
  | _ -> failwith "test_analysis: the broken scene did not reach its conflict"

(* M19-config-T6 (D-0241): [Analysis.minimise_cut] returns a sub-cut of the 1UIP cut that
   still passes the oracle, still holds on the trail and keeps 1UIP's postcondition, under
   every rule set. Scene 1's cut is b >= 3 (the UIP) and e >= 3, e <= 3, ASSUMED at level 1
   (roots), with no level-0 fact, so nothing may be dropped there: the oracle is what says a
   drop would have been wrong, and the count says none was made. *)
let test_minimise_cut_keeps_the_oracle () =
  let store, t = cut1 Analysis.one_uip in
  List.iter
    (fun (tag, config) ->
      let r = Analysis.minimise_cut ~config store t in
      let m = r.Analysis.mr_cut in
      check
        (Printf.sprintf "T6 %s: the minimised cut is a sub-list of the 1UIP cut" tag)
        (List.for_all (fun n -> List.memq n (Analysis.nodes t)) (Analysis.nodes m));
      check
        (Printf.sprintf "T6 %s: model + minimised cut is UNSAT by brute force" tag)
        (oracle_says_valid store m);
      check
        (Printf.sprintf "T6 %s: every fact of it holds on the trail" tag)
        (Analysis.holds_on_trail store m);
      check
        (Printf.sprintf "T6 %s: 1UIP's postcondition still holds" tag)
        (Analysis.postcondition_holds Analysis.one_uip m);
      check
        (Printf.sprintf "T6 %s: nothing is dropped on scene 1" tag)
        (r.Analysis.mr_root + r.Analysis.mr_recursive = 0))
    [
      ("root", { Analysis.min_off with Analysis.min_root = true });
      ("rec", { Analysis.min_off with Analysis.min_root = true; min_recursive = true });
      ( "rec-nofilter",
        {
          Analysis.min_off with
          Analysis.min_root = true;
          min_recursive = true;
          min_level_filter = false;
        } );
    ]

let () =
  test_scene1_shape ();
  test_merge_nodes_is_the_add_node_fold ();
  test_frontier_best_and_count ();
  test_uniq_is_the_list_mem_append ();
  test_oracle_non_vacuous ();
  test_oracle_every_criterion ();
  test_oracle_can_fail ();
  test_criterion_postconditions ();
  test_one_uip_stops_at_a_real_uip ();
  test_conflict_side_carries_several_conflict_level_literals ();
  test_backjump_level_is_recorded_for_M2_L3 ();
  test_misattribution_is_caught ();
  test_misattribution_that_is_not_caught ();
  test_antecedents_are_the_rows_the_cut_rests_on ();
  test_hole_fold_fired ();
  test_hole_fold_is_load_bearing ();
  test_scene2_scan_fallback ();
  test_engine_agrees ();
  test_determinism ();
  test_minimise_cut_keeps_the_oracle ();
  test_lits_are_the_negated_cut ();
  test_closure_keeps_level_0 ();
  test_root_conflict_still_resolves_level_0 ();
  test_memo_matches_the_walk_on_a_bound_split ();
  test_memo_survives_a_backjump ();
  test_memo_agrees_on_every_other_scene ();
  test_factless_settle_is_expanded ();
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "\nconflict-analysis unit tests passed"
