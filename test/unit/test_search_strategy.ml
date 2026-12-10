(* test_search_strategy.ml: the opt-in search strategies of M10-search-strategy --
   restarts and phase saving (T2), the activity order (T3). docs/DECISIONS.md D-0137.

   Two kinds of lane, and the second is the one that matters:

   - the POLICIES as pure state machines (lib/core/restart.ml, lib/core/phase.ml): the
     Luby sequence, when each schedule says a restart is due, the CLI spelling;
   - the SEARCH with them on, end to end through the real checker: a run that restarts
     in the middle still answers what the run without restarts answers, its proof is
     VERIFIED, every id it received is deleted (I-X2, audit on), M1-T36's node identity
     still holds with [restart_unexplored] in it, and the proof contains no rule kind the
     restart-free proof of the same model does not (D-0137 section 1: a restart is the
     backjump this solver already writes, and adds no rule). A SATISFIABLE model is among
     them on purpose: on an UNSAT one the database ends contradictory and a `rup` checked
     there proves less (D-0053, D-0066).

   Every model here declares domains of single digits (CLAUDE.md: no wide domain).

   M11-complexity-T4 (D-0152) adds a third kind: the per-node structures of search.ml
   that replaced a scan, each checked against the scan it replaced on random inputs. *)

module Encoding = Baguette_proof.Encoding
module Writer = Baguette_proof.Writer
module Var = Baguette_core.Var
module Search = Baguette_core.Search
module Justify = Baguette_core.Justify
module Restart = Baguette_core.Restart

let () = Mem_guard.install ()
let failures = ref 0

let check name cond =
  if cond then Printf.printf "ok   %s\n" name
  else (
    incr failures;
    Printf.printf "FAIL %s\n" name)

let read_file path =
  let ic = open_in_bin path in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let contains hay needle =
  let hl = String.length hay and nl = String.length needle in
  let rec go i = i + nl <= hl && (String.sub hay i nl = needle || go (i + 1)) in
  go 0

(* ------------------------------------------------------------- the policies *)

let test_luby () =
  let got = List.init 15 (fun i -> Restart.luby (i + 1)) in
  check "Restart.luby: 1 1 2 1 1 2 4 1 1 2 1 1 2 4 8"
    (got = [ 1; 1; 2; 1; 1; 2; 4; 1; 1; 2; 1; 1; 2; 4; 8 ]);
  check "Restart.luby: luby(31) = 16, luby(32) = 1"
    (Restart.luby 31 = 16 && Restart.luby 32 = 1);
  check "Restart.luby: refuses index 0"
    (match Restart.luby 0 with _ -> false | exception Invalid_argument _ -> true)

(* Feed conflicts one at a time and record after how many each restart became due. *)
let run_schedule policy ~runs ~lbd =
  let t = Restart.create policy in
  List.init runs (fun _ ->
      let n = ref 0 in
      while
        Restart.on_conflict t ~lbd:(Some (lbd ()));
        incr n;
        (not (Restart.due t)) && !n < 100_000
      do
        ()
      done;
      Restart.on_restart t;
      !n)

let test_schedules () =
  check "Restart: luby:3 runs take 3 3 6 3 3 6 12 conflicts"
    (run_schedule (Restart.Luby 3) ~runs:7 ~lbd:(fun () -> 2) = [ 3; 3; 6; 3; 3; 6; 12 ]);
  check "Restart: geom:2:2 runs take 2 4 8 16 conflicts"
    (run_schedule (Restart.Geom (2, 2.0)) ~runs:4 ~lbd:(fun () -> 2) = [ 2; 4; 8; 16 ]);
  check "Restart: none is never due"
    (let t = Restart.create Restart.No_restarts in
     for _ = 1 to 1000 do
       Restart.on_conflict t ~lbd:(Some 5)
     done;
     not (Restart.due t));
  (* LBD: with constant LBDs the recent average equals the global one, and K < 1 then
     never fires; a burst of worse clauses after a good start fires as soon as the window
     is full of them. *)
  check "Restart: lbd never fires on a constant LBD stream (recent * K < global)"
    (let t = Restart.create (Restart.Lbd { window = 4; k = 0.8 }) in
     let fired = ref false in
     for _ = 1 to 200 do
       Restart.on_conflict t ~lbd:(Some 3);
       if Restart.due t then fired := true
     done;
     not !fired);
  check "Restart: lbd fires once the window holds clauses worse than the run's average"
    (let t = Restart.create (Restart.Lbd { window = 4; k = 0.8 }) in
     for _ = 1 to 100 do
       Restart.on_conflict t ~lbd:(Some 2)
     done;
     let before = Restart.due t in
     for _ = 1 to 4 do
       Restart.on_conflict t ~lbd:(Some 10)
     done;
     (not before) && Restart.due t);
  check "Restart: lbd needs a full window after a restart (the ring is cleared)"
    (let t = Restart.create (Restart.Lbd { window = 4; k = 0.8 }) in
     for _ = 1 to 100 do
       Restart.on_conflict t ~lbd:(Some 2)
     done;
     for _ = 1 to 4 do
       Restart.on_conflict t ~lbd:(Some 10)
     done;
     Restart.on_restart t;
     for _ = 1 to 3 do
       Restart.on_conflict t ~lbd:(Some 10)
     done;
     not (Restart.due t));
  (* The floor (D-0137 section 1): run k may not restart before luby(k+1) conflicts. At
     run 14 luby(15) = 8 > window 4, so a run that would fire at 4 waits until 8. *)
  check "Restart: lbd's Luby floor holds run 14 to luby(15) = 8 conflicts"
    (let t = Restart.create (Restart.Lbd { window = 4; k = 0.8 }) in
     for _ = 1 to 100 do
       Restart.on_conflict t ~lbd:(Some 1)
     done;
     for _ = 1 to 14 do
       Restart.on_restart t
     done;
     let at = ref 0 in
     let n = ref 0 in
     while !at = 0 && !n < 50 do
       Restart.on_conflict t ~lbd:(Some 50);
       incr n;
       if Restart.due t then at := !n
     done;
     !at = 8);
  check "Restart: stable switches mode only at a restart, after its phase budget"
    (let t = Restart.create (Restart.Stable 1) in
     for _ = 1 to Restart.stable_first_phase + 10 do
       Restart.on_conflict t ~lbd:(Some 3)
     done;
     let before = Restart.switches t in
     Restart.on_restart t;
     before = 0 && Restart.switches t = 1)

let test_of_string () =
  let ok s p = match Restart.of_string s with Ok q -> q = p | Error _ -> false in
  let bad s = match Restart.of_string s with Ok _ -> false | Error _ -> true in
  check "Restart.of_string: the defaults"
    (ok "none" Restart.No_restarts && ok "luby" (Restart.Luby 100)
    && ok "geom" (Restart.Geom (100, 1.5))
    && ok "lbd" (Restart.Lbd { window = 50; k = 0.8 })
    && ok "stable" (Restart.Stable 100));
  check "Restart.of_string: parameters"
    (ok "luby:7" (Restart.Luby 7)
    && ok "geom:10:2" (Restart.Geom (10, 2.0))
    && ok "lbd:20:0.7" (Restart.Lbd { window = 20; k = 0.7 }));
  check "Restart.of_string: refuses rather than defaulting"
    (bad "" && bad "lubyy" && bad "luby:0" && bad "luby:x" && bad "geom:10:0.5"
   && bad "lbd:0" && bad "luby:1:2");
  check "Restart: to_string round-trips"
    (List.for_all
       (fun p -> Restart.of_string (Restart.to_string p) = Ok p)
       [ Restart.No_restarts; Restart.Luby 3; Restart.Geom (5, 2.0); Restart.Stable 9 ])

(* ------------------------------------------------------- the search, end to end *)

(* n-queens over 0/1 cells: one per row and per column (int_lin_eq), at most one per
   diagonal (int_lin_le). Satisfiable for n = 6, and first-fail/min reaches its first
   solution through conflicts that LEARN (8 of them at n = 6, measured with the CLI), so a
   restart lands in the middle of a run that then answers SAT. The integer-variable
   n-queens over int_ne/int_lin_ne would not do: its conflicts learn nothing (the holes'
   Ne reasons decline 1UIP), and a conflict that learned nothing never restarts (D-0137
   section 1). With [~opt], the first row's column is a variable [c1] to minimise; 6-queens
   has no solution with a queen in a corner of row 1, so the optimum 2 is PROVED by
   conflicts. *)
let queens ?(opt = false) n =
  let b = Buffer.create 4096 in
  let add fmt = Printf.ksprintf (Buffer.add_string b) fmt in
  let ones k = String.concat "," (List.init k (fun _ -> "1")) in
  let row cells =
    String.concat "," (List.map (fun (i, j) -> Printf.sprintf "b%d%d" i j) cells)
  in
  for i = 1 to n do
    for j = 1 to n do
      add "var 0..1: b%d%d :: output_var;\n" i j
    done
  done;
  if opt then add "var 1..%d: c1 :: output_var;\n" n;
  for i = 1 to n do
    add "constraint int_lin_eq([%s],[%s],1);\n" (ones n)
      (row (List.init n (fun j -> (i, j + 1))))
  done;
  for j = 1 to n do
    add "constraint int_lin_eq([%s],[%s],1);\n" (ones n)
      (row (List.init n (fun i -> (i + 1, j))))
  done;
  let diag cells =
    if List.length cells > 1 then
      add "constraint int_lin_le([%s],[%s],1);\n" (ones (List.length cells)) (row cells)
  in
  for d = -(n - 2) to n - 2 do
    diag
      (List.filter_map
         (fun i -> if i - d >= 1 && i - d <= n then Some (i, i - d) else None)
         (List.init n (fun i -> i + 1)))
  done;
  for s = 3 to (2 * n) - 1 do
    diag
      (List.filter_map
         (fun i -> if s - i >= 1 && s - i <= n then Some (i, s - i) else None)
         (List.init n (fun i -> i + 1)))
  done;
  if opt then (
    add "constraint int_lin_eq([%s,-1],[%s,c1],0);\n"
      (String.concat "," (List.init n (fun j -> string_of_int (j + 1))))
      (row (List.init n (fun j -> (1, j + 1))));
    add "solve minimize c1;\n")
  else add "solve satisfy;\n";
  Buffer.contents b

(* 5 pigeons, 4 holes, 0/1 cells: unsatisfiable, and the refutation takes conflicts. *)
let pigeons =
  let b = Buffer.create 512 in
  for p = 1 to 5 do
    for h = 1 to 4 do
      Buffer.add_string b (Printf.sprintf "var 0..1: x%d%d :: output_var;\n" p h)
    done
  done;
  for p = 1 to 5 do
    Buffer.add_string b
      (Printf.sprintf "constraint int_lin_eq([1,1,1,1],[x%d1,x%d2,x%d3,x%d4],1);\n" p p p
         p)
  done;
  for h = 1 to 4 do
    Buffer.add_string b
      (Printf.sprintf "constraint int_lin_le([1,1,1,1,1],[x1%d,x2%d,x3%d,x4%d,x5%d],1);\n"
         h h h h h)
  done;
  Buffer.add_string b "solve satisfy;\n";
  Buffer.contents b

type run = {
  stats : Search.stats;
  answer : string; (* "SAT", "UNSAT", or "OPT v" *)
  verdict : string;
  proof : string;
  restarts : int;
  kept : int; (* levels kept by restarts, summed: > 0 only for a partial restart *)
  live : int;
  consistent : bool;
}

let solve_with dir name src (config : Search.config) =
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
  let ctx = Justify.create ~writer ~encoding in
  let check asn =
    let values = Array.make (Baguette_flatzinc.Model.nvars m) 0 in
    List.iter (fun (v, x) -> values.(Var.to_int v) <- x) asn;
    Baguette_flatzinc.Model.check_assignment m values
  in
  let stats = Search.stats_create () in
  let engine = compiled.Baguette_flatzinc.Compile.engine
  and store = compiled.Baguette_flatzinc.Compile.store
  and order = compiled.Baguette_flatzinc.Compile.order in
  let answer, exhausted =
    match compiled.Baguette_flatzinc.Compile.objective with
    | None -> (
        match Search.solve ~engine ~store ~ctx ~check ~stats ~config ?order () with
        | Search.Sat _ -> ("SAT", false)
        | Search.Unsat -> ("UNSAT", true))
    | Some objective -> (
        match
          Search.optimise ~engine ~store ~ctx ~check ~stats ~config ~objective ?order
            ~on_solution:(fun _ -> ())
            ()
        with
        (* [exhausted:false]: an optimisation that reaches the objective's floor
           stops at that solution without closing the tree ([record_improving]'s
           [`Proved]), so only the bound half of M1-T36 is owed. *)
        | Search.Opt (_, v) -> (Printf.sprintf "OPT %d" v, false)
        | Search.Opt_unsat -> ("UNSAT", true)
        (* A stopped optimisation (D-0303's lane): the proof is closed by
           [conclude_stopped] before the exception, so it is checked like any other. *)
        | exception Search.Stopped { best = Some (_, v) } ->
            (Printf.sprintf "STOPPED %d" v, false)
        | exception Search.Stopped { best = None } -> ("STOPPED", false))
  in
  let live = List.length (Writer.live_ids writer) in
  close_out poc;
  let verdict =
    match Baguette_proof.Checker.find () with
    | None -> "NO CHECKER"
    | Some vp ->
        let log = Filename.concat dir (name ^ ".log") in
        ignore
          (Sys.command
             (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote vp) (Filename.quote opb)
                (Filename.quote pbp) (Filename.quote log)));
        let out = read_file log in
        if contains out "VERIFIED" then
          String.concat " "
            (List.filter (fun l -> contains l "VERIFIED") (String.split_on_char '\n' out))
        else "REJECTED: " ^ out
  in
  {
    stats;
    answer;
    verdict;
    proof = read_file pbp;
    restarts = Search.stats_restarts stats;
    kept = stats.Search.restart_targets;
    live;
    consistent = Search.stats_consistent stats ~exhausted;
  }

(* The rule keywords a proof uses: the first word of every line that is not a comment. *)
let rule_kinds proof =
  String.split_on_char '\n' proof
  |> List.filter_map (fun l ->
         let l = String.trim l in
         if l = "" || l.[0] = '%' then None
         else
           (* strip an `@label ` prefix *)
           let l =
             if l.[0] = '@' then
               match String.index_opt l ' ' with
               | Some i -> String.sub l (i + 1) (String.length l - i - 1)
               | None -> l
             else l
           in
           match String.index_opt l ' ' with
           | Some i -> Some (String.sub l 0 i)
           | None -> Some l)
  |> List.sort_uniq compare

let test_restarting_search () =
  let dir = Filename.temp_file "baguette_m10" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let cases =
    [ ("queens6", queens 6); ("pigeons54", pigeons); ("queens6opt", queens ~opt:true 6) ]
  in
  let policies =
    [
      ("luby:1", { Search.default_config with Search.restarts = Restart.Luby 1 });
      ( "geom:1:1.2",
        { Search.default_config with Search.restarts = Restart.Geom (1, 1.2) } );
      ( "lbd:2:1",
        {
          Search.default_config with
          Search.restarts = Restart.Lbd { window = 2; k = 1.0 };
        } );
      ( "luby:1+phase",
        {
          Search.default_config with
          Search.restarts = Restart.Luby 1;
          Search.phase_saving = true;
        } );
      ("phase", { Search.default_config with Search.phase_saving = true });
      (* M10-T3 *)
      ("activity", { Search.default_config with Search.search = Search.Activity_order });
      ( "activity+luby:1+phase",
        {
          Search.default_config with
          Search.search = Search.Activity_order;
          Search.restarts = Restart.Luby 1;
          Search.phase_saving = true;
        } );
      ( "alternate+luby:1",
        {
          Search.default_config with
          Search.search = Search.Alternate;
          Search.restarts = Restart.Luby 1;
        } );
      ( "activity+luby:1+reuse",
        {
          Search.default_config with
          Search.search = Search.Activity_order;
          Search.restarts = Restart.Luby 1;
          Search.reuse_trail = true;
        } );
    ]
  in
  List.iter
    (fun (name, src) ->
      let base = solve_with dir (name ^ "_base") src Search.default_config in
      check
        (Printf.sprintf "M10-T2 %s: control run answers %s, %s" name base.answer
           base.verdict)
        (contains base.verdict "VERIFIED" && base.restarts = 0);
      let base_kinds = rule_kinds base.proof in
      List.iter
        (fun (pname, config) ->
          let tag =
            Printf.sprintf "%s_%s" name
              (String.map (function ':' | '+' | '.' -> '_' | c -> c) pname)
          in
          let r = solve_with dir tag src config in
          let restarting = pname <> "phase" && pname <> "activity" in
          check
            (Printf.sprintf
               "M10-T2 %s --restarts/--phase %s: same answer (%s), %d restarts" name pname
               r.answer r.restarts)
            (r.answer = base.answer && ((not restarting) || r.restarts > 0));
          check
            (Printf.sprintf "M10-T2 %s %s: the proof is VERIFIED (%s)" name pname
               r.verdict)
            (contains r.verdict "VERIFIED"
            && contains r.verdict "UNSATISFIABLE" = contains base.verdict "UNSATISFIABLE"
            );
          check
            (Printf.sprintf "M10-T2 %s %s: every id received is deleted (I-X2, audit)"
               name pname)
            (r.live = 0);
          check
            (Printf.sprintf "M10-T2 %s %s: M1-T36's identity with restart_unexplored" name
               pname)
            r.consistent;
          let extra =
            List.filter (fun k -> not (List.mem k base_kinds)) (rule_kinds r.proof)
          in
          check
            (Printf.sprintf
               "M10-T2 %s %s: no rule kind the restart-free proof lacks (D-0137 s.1)%s"
               name pname
               (if extra = [] then "" else ": " ^ String.concat "," extra))
            (extra = []))
        policies)
    cases

(* Without the flags nothing moves: the config's defaults are the pre-M10 search, and the
   strategy state is not even built. *)
let test_defaults_are_off () =
  check "M10-T2: default_config has restarts off and phase saving off"
    (Search.default_config.Search.restarts = Restart.No_restarts
    && not Search.default_config.Search.phase_saving);
  let dir = Filename.temp_file "baguette_m10d" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let a = solve_with dir "q6a" (queens 6) Search.default_config in
  let b =
    solve_with dir "q6b" (queens 6)
      { Search.default_config with Search.restarts = Restart.No_restarts }
  in
  check "M10-T2: --restarts none is byte-identical to the default proof"
    (a.proof = b.proof)

(* ------------------------------------------------------ M10-T3: the activity scores *)

module Activity = Baguette_core.Activity
module Store = Baguette_core.Store
module Domain = Baguette_core.Domain
module Lit = Baguette_proof.Lit

let test_activity_unit () =
  let store =
    Store.create ~names:[| "a"; "b"; "c" |]
      ~domains:[| Domain.make 0 3; Domain.make 0 1; Domain.make 0 1 |]
  in
  let v i = Var.of_int i in
  let cands = [| v 0; v 1; v 2 |] in
  let a = Activity.create 3 in
  check "Activity: all scores 0 -> first-fail's choice (smallest domain, earliest): b"
    (Var.to_int (Activity.select a store cands) = 1);
  Activity.bump_lits a store [ Lit.pos (Lit.Ge ("c", 1)) ];
  check "Activity: a bumped variable outranks first-fail: c"
    (Var.to_int (Activity.select a store cands) = 2);
  Activity.decay a;
  Activity.bump_lits a store [ Lit.pos (Lit.Ge ("a", 2)); Lit.neg (Lit.Ge ("a", 1)) ];
  check "Activity: a later bump weighs more (EVSIDS), and once per clause per variable"
    (Var.to_int (Activity.select a store cands) = 0
    && Activity.score a (v 0) = 1.0 /. Activity.decay_factor
    && Activity.n_bumps a = 2);
  for _ = 1 to 5000 do
    Activity.decay a
  done;
  Activity.bump_lits a store [ Lit.pos (Lit.Ge ("b", 1)) ];
  check
    (Printf.sprintf
       "Activity: rescaling keeps every score finite and the order intact (%d rescales)"
       (Activity.n_rescales a))
    (Activity.n_rescales a > 0
    && Float.is_finite (Activity.score a (v 1))
    && Var.to_int (Activity.select a store cands) = 1
    && Activity.score a (v 0) >= Activity.score a (v 2))

(* M19-config-T14 (D-0309): the two scope switches, as the pure state machines they are.
   BAGUETTE_ACTIVITY_VARS=search ranks the annotation's variables while one is a
   candidate; BAGUETTE_PHASE_VARS=unannotated withholds the saved value of a variable the
   annotation names. Both are off unless named, and off is the code path before them. *)
module Phase = Baguette_core.Phase

let test_scope_switches () =
  let store () =
    Store.create ~names:[| "a"; "b"; "c" |]
      ~domains:[| Domain.make 0 3; Domain.make 0 1; Domain.make 0 1 |]
  in
  let v i = Var.of_int i in
  let cands = [| v 0; v 1; v 2 |] in
  check "D-0309: the settings' spelling, and nothing else"
    (Activity.vars_of_string "all" = Some Activity.All_vars
    && Activity.vars_of_string "search" = Some Activity.Search_vars
    && Activity.vars_of_string "Search" = None
    && Phase.vars_of_string "all" = Some Phase.All_vars
    && Phase.vars_of_string "unannotated" = Some Phase.Unannotated
    && Phase.vars_of_string "activity-runs" = Some Phase.Activity_runs
    && Phase.vars_of_string "" = None);
  (* the activity scope *)
  let st = store () in
  let off = Activity.create 3 in
  Activity.set_search_vars off [ 0 ];
  Activity.bump_lits off st [ Lit.pos (Lit.Ge ("c", 1)) ];
  check "D-0309: under all (the default) the annotation's variables change nothing: c"
    (Var.to_int (Activity.select off st cands) = 2);
  let a = Activity.create ~vars:Activity.Search_vars 3 in
  Activity.bump_lits a st [ Lit.pos (Lit.Ge ("c", 1)) ];
  check "D-0309: search with no annotation handed over ranks every candidate: c"
    (Var.to_int (Activity.select a st cands) = 2);
  Activity.set_search_vars a [ 0; 1 ];
  check "D-0309: search ranks the annotation's candidates only: b (first-fail of a, b)"
    (Var.to_int (Activity.select a st cands) = 1);
  Activity.bump_lits a st [ Lit.pos (Lit.Ge ("a", 1)) ];
  check "D-0309: ... by their scores: a, though c scores as much and is smaller"
    (Var.to_int (Activity.select a st cands) = 0 && Activity.score a (v 2) = 1.0);
  check "D-0309: no candidate in the scope -> every candidate again: c"
    (Var.to_int (Activity.select a st [| v 2 |]) = 2);
  Activity.set_search_vars a [];
  check "D-0309: an empty annotation does not empty the scope it had"
    (Var.to_int (Activity.select a st cands) = 0);
  (* the phase scope: fix a = 2 and b = 1 on level 1, then undo it *)
  let saved_after vars annotated =
    let st = store () in
    let ph = Phase.create ~vars 3 in
    Phase.set_annotated ph annotated;
    let why =
      Baguette_core.Reason.because ~concludes:None Baguette_core.Reason.none
        (Baguette_core.Explanation.model_row 1)
    in
    Store.new_level st;
    ignore (Store.fix st (v 0) 2 why);
    ignore (Store.fix st (v 1) 1 why);
    Phase.save_level ph st;
    Store.backtrack st;
    (Phase.saved ph st (v 0), Phase.saved ph st (v 1))
  in
  check "D-0309: under all (the default) every fixed variable has its saved value"
    (saved_after Phase.All_vars [ 0 ] = (Some 2, Some 1));
  check "D-0309: unannotated withholds the annotated variable's, keeps the other's"
    (saved_after Phase.Unannotated [ 0 ] = (None, Some 1));
  check "D-0309: unannotated with no annotation is all"
    (saved_after Phase.Unannotated [] = (Some 2, Some 1))

(* ... and end to end, through the real checker, on an optimisation model WITH an
   annotation (the opt queens, their Booleans in input order, indomain_max), under the
   free search's three parts with a restart at every conflict. Each setting must answer
   what the default answers with a VERIFIED proof, and at least one must move the search,
   or the wiring in Search is dead and the lanes above tested nothing of it. *)
let test_scope_switches_search () =
  let dir = Filename.temp_file "baguette_d0309" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let annotate src =
    let cells =
      String.concat ","
        (List.concat
           (List.init 6 (fun i ->
                List.init 6 (fun j -> Printf.sprintf "b%d%d" (i + 1) (j + 1)))))
    in
    let plain = "solve minimize c1;\n" in
    let n = String.length src - String.length plain in
    assert (String.sub src n (String.length plain) = plain);
    String.sub src 0 n
    ^ Printf.sprintf
        "solve :: int_search([%s],input_order,indomain_max,complete) minimize c1;\n" cells
  in
  let src = annotate (queens ~opt:true 6) in
  let free =
    {
      Search.default_config with
      Search.search = Search.Alternate;
      Search.restarts = Restart.Luby 1;
      Search.phase_saving = true;
      Search.activity_vars = Activity.All_vars;
      Search.phase_vars = Phase.All_vars;
    }
  in
  let base = solve_with dir "d0309_all" src free in
  check
    (Printf.sprintf "D-0309 free search, both switches at all: %s, %s, %d restarts"
       base.answer base.verdict base.restarts)
    (contains base.verdict "VERIFIED" && base.restarts > 0);
  let moved = ref 0 in
  List.iter
    (fun (name, config) ->
      let r = solve_with dir ("d0309_" ^ name) src config in
      if r.proof <> base.proof then incr moved;
      check
        (Printf.sprintf
           "D-0309 %s: same answer (%s), VERIFIED, ids deleted, node identity" name
           r.answer)
        (r.answer = base.answer && contains r.verdict "VERIFIED" && r.live = 0
       && r.consistent))
    [
      ("activity_search", { free with Search.activity_vars = Activity.Search_vars });
      ("phase_unannotated", { free with Search.phase_vars = Phase.Unannotated });
      ("phase_activity_runs", { free with Search.phase_vars = Phase.Activity_runs });
      ( "search_and_unannotated",
        {
          free with
          Search.activity_vars = Activity.Search_vars;
          Search.phase_vars = Phase.Unannotated;
        } );
    ];
  check
    (Printf.sprintf "D-0309: %d of the 4 settings write another proof than all (>= 1)"
       !moved)
    (!moved >= 1)

(* D-0339: the target and best phases and rephasing, BAGUETTE_TARGET_PHASE. A conflict
   at level 2 offers the trail below level 2 (a = 2) as the target and the best; a later
   saved value of a (1) loses to the target until a restart forgets it; the first rephase
   puts the best back as the saved value, the second forgets every saved value. Under
   [off] the target never exists. *)
let test_target_phase () =
  check "D-0339: the settings' spelling, and nothing else"
    (Phase.target_of_string "off" = Some Phase.Target_off
    && Phase.target_of_string "target" = Some Phase.Target_only
    && Phase.target_of_string "rephase" = Some Phase.Rephase_only
    && Phase.target_of_string "on" = Some Phase.Target_rephase
    && Phase.target_of_string "" = None
    && Phase.target_of_string "best" = None);
  let v i = Var.of_int i in
  let why =
    Baguette_core.Reason.because ~concludes:None Baguette_core.Reason.none
      (Baguette_core.Explanation.model_row 1)
  in
  let run target =
    let st =
      Store.create ~names:[| "a"; "b"; "c" |]
        ~domains:[| Domain.make 0 3; Domain.make 0 1; Domain.make 0 1 |]
    in
    let ph = Phase.create ~target 3 in
    (* a = 2 on level 1, b = 1 on level 2, a conflict at level 2 *)
    Store.new_level st;
    ignore (Store.fix st (v 0) 2 why);
    Store.new_level st;
    ignore (Store.fix st (v 1) 1 why);
    Phase.on_conflict ph st ~level:2;
    Phase.save_level ph st;
    Store.backtrack st;
    Phase.save_level ph st;
    Store.backtrack st;
    (* a = 1 on level 1, undone: the saved value of a is now 1 *)
    Store.new_level st;
    ignore (Store.fix st (v 0) 1 why);
    Phase.save_level ph st;
    Store.backtrack st;
    let first = (Phase.saved ph st (v 0), Phase.saved ph st (v 1)) in
    Phase.on_restart ph ~conflicts:10;
    let after_restart = Phase.saved ph st (v 0) in
    Phase.on_restart ph ~conflicts:1000;
    let after_best = (Phase.saved ph st (v 0), Phase.saved ph st (v 1)) in
    Phase.on_restart ph ~conflicts:2999;
    let early = Phase.saved ph st (v 0) in
    Phase.on_restart ph ~conflicts:3000;
    let after_original = (Phase.saved ph st (v 0), Phase.saved ph st (v 1)) in
    (first, after_restart, after_best, early, after_original)
  in
  let first, after_restart, after_best, early, after_original =
    run Phase.Target_rephase
  in
  check
    "D-0339 on: the target (a = 2, the trail below the conflict level) beats the saved 1"
    (first = (Some 2, Some 1));
  check "D-0339 on: a restart forgets the target, the saved value comes back"
    (after_restart = Some 1);
  check "D-0339 on: the first rephase (at 1000 conflicts) puts the best back (a = 2)"
    (after_best = (Some 2, Some 1) && early = Some 2);
  check "D-0339 on: the second (1000 + 2000 conflicts) forgets every saved value"
    (after_original = (None, None));
  let first, after_restart, _, _, _ = run Phase.Target_only in
  check "D-0339 target: the target, never a rephase"
    (first = (Some 2, Some 1) && after_restart = Some 1);
  let first, _, after_best, _, after_original = run Phase.Rephase_only in
  check "D-0339 rephase: no target, but the best and then the original"
    (first = (Some 1, Some 1)
    && after_best = (Some 2, Some 1)
    && after_original = (None, None));
  let first, after_restart, after_best, _, after_original = run Phase.Target_off in
  check "D-0339 off: the saved values, untouched by conflicts and restarts"
    (first = (Some 1, Some 1)
    && after_restart = Some 1
    && after_best = (Some 1, Some 1)
    && after_original = (Some 1, Some 1))

(* ... and end to end, through the real checker, on the annotated optimisation queens of
   D-0309's lane, under the free search on the CDCL loop with Luby restarts on a unit of 3
   conflicts (a target lives within a run), a rephase every few conflicts and no
   incumbent guide. Each setting answers what off answers with a VERIFIED proof, and
   at least one moves the search. *)
let test_target_phase_search () =
  let dir = Filename.temp_file "baguette_d0339" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let cells =
    String.concat ","
      (List.concat
         (List.init 6 (fun i ->
              List.init 6 (fun j -> Printf.sprintf "b%d%d" (i + 1) (j + 1)))))
  in
  let src =
    let q = queens ~opt:true 6 and plain = "solve minimize c1;\n" in
    let n = String.length q - String.length plain in
    assert (String.sub q n (String.length plain) = plain);
    String.sub q 0 n
    ^ Printf.sprintf
        "solve :: int_search([%s],input_order,indomain_max,complete) minimize c1;\n" cells
  in
  let free ?(redescent = false) target =
    {
      Search.default_config with
      Search.redescent;
      Search.search = Search.Alternate;
      Search.restarts = Restart.Luby 3;
      Search.phase_saving = true;
      Search.phase_target = target;
      Search.cdcl = true;
      (* without the incumbent's value choice, which would take over every value after
         the first solution (D-0303) *)
      Search.opt = Baguette_core.Guide.Off;
    }
  in
  let saved = !Phase.rephase_interval in
  Phase.rephase_interval := 2;
  let base = solve_with dir "d0339_off" src (free Phase.Target_off) in
  check
    (Printf.sprintf "D-0339 free search, target phases off: %s, %s, %d restarts"
       base.answer base.verdict base.restarts)
    (contains base.verdict "VERIFIED" && base.restarts > 0);
  let moved = ref 0 in
  List.iter
    (fun (name, target, redescent) ->
      let r = solve_with dir ("d0339_" ^ name) src (free ~redescent target) in
      if r.proof <> base.proof then incr moved;
      check
        (Printf.sprintf
           "D-0339 %s: same answer (%s), VERIFIED, ids deleted, node identity" name
           r.answer)
        (r.answer = base.answer && contains r.verdict "VERIFIED" && r.live = 0
       && r.consistent))
    [
      ("target", Phase.Target_only, false);
      ("rephase", Phase.Rephase_only, false);
      ("on", Phase.Target_rephase, false);
      ("replay", Phase.Target_off, true);
    ];
  Phase.rephase_interval := saved;
  check
    (Printf.sprintf "D-0339: %d of the 4 settings write another proof than off (>= 2)"
       !moved)
    (!moved >= 2)

(* D-0339 section 3: the re-descent replay's queue. A jump's undone decisions come out
   oldest first, an open one as itself, a true or false one skipped; a restart's jump
   adds nothing and a restart empties the queue; off never fills it. *)
let test_replay_queue () =
  check "D-0339: BAGUETTE_REDESCENT unset is off" (not (Phase.redescent_of_env ()));
  let st =
    Store.create ~names:[| "a"; "b"; "c" |]
      ~domains:[| Domain.make 0 3; Domain.make 0 1; Domain.make 0 1 |]
  in
  let why =
    Baguette_core.Reason.because ~concludes:None Baguette_core.Reason.none
      (Baguette_core.Explanation.model_row 1)
  in
  ignore (Store.fix st (Var.of_int 1) 1 why);
  (* b = 1: [b >= 1] is true, [b < 1] false, [a >= 2] and [c >= 1] open *)
  let a2 = Lit.ge "a" 2 and b1 = Lit.ge "b" 1 and c1 = Lit.ge "c" 1 in
  let ph = Phase.create ~redescent:true 3 in
  Phase.note_jump ph [ b1; a2; Lit.negate b1; Lit.negate c1 ];
  let first = Phase.next_replay ph st in
  let second = Phase.next_replay ph st in
  let third = Phase.next_replay ph st in
  check
    "D-0339 replay: a >= 2 (b >= 1 true, skipped), then c < 1 (b < 1 false, skipped), \
     then none"
    (first = Some (Var.of_int 0, a2)
    && second = Some (Var.of_int 2, Lit.negate c1)
    && third = None
    && Phase.replay_counters ph = (2, 1, 1));
  Phase.note_jump ph [ a2 ];
  Phase.on_restart ph ~conflicts:5;
  Phase.note_jump ph [ c1 ];
  check "D-0339 replay: a restart empties the queue and its own jump adds nothing"
    (Phase.next_replay ph st = None);
  Phase.note_jump ph [ c1 ];
  check "D-0339 replay: the next jump fills it again"
    (Phase.next_replay ph st = Some (Var.of_int 2, c1));
  let off = Phase.create 3 in
  Phase.note_jump off [ a2 ];
  check "D-0339 replay off: nothing is queued" (Phase.next_replay off st = None)

(* The trail-reuse rule must actually keep a level somewhere, or the partial-restart lane
   above tested full restarts under another name. *)
let test_reuse_keeps_levels () =
  let dir = Filename.temp_file "baguette_m10r" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let cfg =
    {
      Search.default_config with
      Search.search = Search.Activity_order;
      Search.restarts = Restart.Luby 1;
      Search.reuse_trail = true;
    }
  in
  let runs =
    List.map
      (fun (n, src) -> solve_with dir n src cfg)
      [ ("rq8", queens 8); ("rp54", pigeons); ("rq6o", queens ~opt:true 6) ]
  in
  let kept = List.fold_left (fun acc r -> acc + r.kept) 0 runs in
  check
    (Printf.sprintf
       "M10-T3: --reuse-trail keeps levels at some restart (%d kept over %d restarts), \
        every proof VERIFIED"
       kept
       (List.fold_left (fun acc r -> acc + r.restarts) 0 runs))
    (kept > 0 && List.for_all (fun r -> contains r.verdict "VERIFIED") runs)

(* D-0137 section 1, determinism: every schedule is a function of the conflicts, so two
   runs with the strategies on write the same proof byte for byte, as the default does
   (scripts/check_determinism.sh only runs the default). *)
let test_determinism_with_flags () =
  let dir = Filename.temp_file "baguette_m10det" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let cfg =
    {
      Search.default_config with
      Search.search = Search.Alternate;
      Search.restarts = Restart.Luby 1;
      Search.phase_saving = true;
    }
  in
  let cfg2 =
    {
      cfg with
      Search.search = Search.Activity_order;
      Search.restarts = Restart.Lbd { window = 2; k = 1.0 };
      Search.reuse_trail = true;
    }
  in
  List.iter
    (fun (tag, c) ->
      let a = solve_with dir ("d1" ^ tag) (queens 8) c in
      let b = solve_with dir ("d2" ^ tag) (queens 8) c in
      check
        (Printf.sprintf
           "M10: two runs with %s write the same proof byte for byte (%d restarts)" tag
           a.restarts)
        (a.proof = b.proof && a.restarts > 0))
    [ ("alternate+luby:1+phase", cfg); ("activity+lbd+reuse+phase", cfg2) ]

(* ------------------------------------------- D-0152: the structures against their scans *)

module Reason = Baguette_core.Reason
module Explanation = Baguette_core.Explanation

(* S1: [learned_kind] after [set_learned_kind] answers what the two id lists answered,
   [List.mem] in the PB list first, then in the clause list, nothing below
   [first_learned_id]. Ids are registered sparsely and past 64 and 128, so the table
   grows more than once, and the queries include ids below the boundary and past the end. *)
let test_learned_kinds () =
  let rng = Random.State.make [| 0x0152; 1 |] in
  let ok = ref true in
  for round = 1 to 50 do
    let s = Search.stats_create () in
    let first = 10 + Random.State.int rng 50 in
    s.Search.first_learned_id <- first;
    let pb = ref [] and cl = ref [] in
    for _ = 1 to 1 + Random.State.int rng (if round mod 5 = 0 then 300 else 30) do
      let id = first - 3 + Random.State.int rng 400 in
      if not (List.mem id !pb || List.mem id !cl) then
        if Random.State.bool rng then (
          pb := id :: !pb;
          Search.set_learned_kind s id Search.kind_pb)
        else (
          cl := id :: !cl;
          Search.set_learned_kind s id Search.kind_clause)
    done;
    for id = -2 to first + 450 do
      let want =
        if id < first then Search.kind_none
        else if List.mem id !pb then Search.kind_pb
        else if List.mem id !cl then Search.kind_clause
        else Search.kind_none
      in
      if not (Char.equal (Search.learned_kind s id) want) then ok := false
    done
  done;
  check "D-0152 S1: the kind table answers what the two id lists answered" !ok;
  let s = Search.stats_create () in
  check "D-0152 S1: a fresh stats knows no learned id (first_learned_id = max_int)"
    (Char.equal (Search.learned_kind s 0) Search.kind_none
    && Char.equal (Search.learned_kind s (-1)) Search.kind_none)

(* S5: [level_set ls] is [List.mem _ ls], on lists with repeats, the empty list, and a
   negative level (the scan's fallback). *)
let test_level_set () =
  let rng = Random.State.make [| 0x0152; 5 |] in
  let ok = ref true in
  for _ = 1 to 2000 do
    let n = Random.State.int rng 12 in
    let ls =
      List.init n (fun _ ->
          if Random.State.int rng 40 = 0 then -1 - Random.State.int rng 3
          else Random.State.int rng 30)
    in
    let f = Search.level_set ls in
    for l = -5 to 35 do
      if f l <> List.mem l ls then ok := false
    done
  done;
  check "D-0152 S5: level_set is List.mem on 2 000 random level lists" !ok

(* S3 and S4, on one random walk of a store: levels (some empty, so two marks share a
   position, and some opened with no push yet, so a mark sits at the trail's end), bound
   moves, interior holes, and backtracks. At every step [decision_entries] equals
   [decision_entries_scan], [unfixed] equals the [Domain.size > 1] filter, and
   [first_fail] over it equals the full scan. *)
let test_marks_and_unfixed () =
  let n = 6 in
  let names = Array.init n (Printf.sprintf "v%d") in
  let domains = Array.init n (fun i -> Domain.make 0 (if i < 2 then 1 else 9)) in
  let s = Store.create ~names ~domains in
  let r = Reason.because ~concludes:None Reason.none (Explanation.model_row 1) in
  let rng = Random.State.make [| 0x0152; 3 |] in
  let entries_ok = ref true and unfixed_ok = ref true and ff_ok = ref true in
  let shared = ref 0 and holes = ref 0 in
  let full_first_fail cands =
    let best = ref cands.(0) in
    Array.iter
      (fun v ->
        if Domain.size (Store.get s v) < Domain.size (Store.get s !best) then best := v)
      cands;
    !best
  in
  for _ = 1 to 6000 do
    (match Random.State.int rng 7 with
    | 0 | 1 -> Store.new_level s
    | 2 | 3 | 4 ->
        let v = Var.of_int (Random.State.int rng n) in
        let d = Store.get s v in
        if Domain.lo d < Domain.hi d then
          ignore
            (match Random.State.int rng 3 with
            | 0 -> Store.set_lo s v (Domain.lo d + 1) r
            | 1 -> Store.set_hi s v (Domain.hi d - 1) r
            | _ ->
                if Domain.hi d - Domain.lo d >= 2 then (
                  incr holes;
                  Store.remove s v (Domain.lo d + 1) r)
                else Store.set_lo s v (Domain.lo d + 1) r)
    | _ -> if Store.level s > 0 then Store.backtrack s);
    let a = Search.decision_entries s and b = Search.decision_entries_scan s in
    if not (List.equal (fun (i, e) (j, e') -> i = j && e == e') a b) then
      entries_ok := false;
    let ms = Store.level_marks s in
    if List.length (List.sort_uniq Int.compare ms) < List.length ms then incr shared;
    let u = Search.unfixed s in
    let want =
      Array.of_list
        (List.filter (fun v -> Domain.size (Store.get s v) > 1) (List.init n Var.of_int))
    in
    if u <> want then unfixed_ok := false;
    if Array.length u > 0 && not (Var.equal (Search.first_fail s u) (full_first_fail u))
    then ff_ok := false
  done;
  check "D-0152 S3: decision_entries over the marks equals the trail scan" !entries_ok;
  check
    (Printf.sprintf "D-0152 S3: ...including %d states with two levels at one position"
       !shared)
    (!shared > 100);
  check "D-0152 S4: unfixed by is_fixed equals the Domain.size > 1 filter" !unfixed_ok;
  check
    (Printf.sprintf
       "D-0152 S4: first_fail stopping at size 2 equals the full scan (%d holes punched)"
       !holes)
    (!ff_ok && !holes > 100)

(* ------------------------------------------- M19-config-T10 (D-0219): the CDCL loop

   The loop against [dfs] on the same three models, through the real checker: same answer
   (satisfiability, optimum), proof VERIFIED, every id deleted (I-X2, audit on), no rule
   kind the [dfs] proof lacks (the loop adds no proof rule), and the loop's own claims
   measured: it ran ([cdcl_run]), every learned clause was UNIT where the search resumed
   (asserting = checked, read off the store before propagation), and somewhere it skipped
   levels. With learning off it falls back to the decision nogood as a learned clause,
   which must verify too. The base is [cdcl = false] explicitly, so the lane means the
   same whatever BAGUETTE_CDCL the suite runs under. *)
let test_cdcl_loop () =
  check "M19-config-T10: the CDCL loop is OFF unless BAGUETTE_CDCL turns it on"
    (Sys.getenv_opt "BAGUETTE_CDCL" <> None || not Search.default_config.Search.cdcl);
  let dir = Filename.temp_file "baguette_cdcl" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let off = { Search.default_config with Search.cdcl = false } in
  let on = { off with Search.cdcl = true; Search.chrono = None } in
  (* M19-config-T11 (D-0224): the same checks with chronological backtracking for long
     jumps, at thresholds 0 (every conflict goes back one level) and 1, with the fallback
     (learning off) whose assertions are pushed again from their nogood after a later
     backtrack, and under restarts. *)
  let chrono t = { on with Search.chrono = Some t } in
  let configs =
    [
      ("cdcl", on);
      ("cdcl+chrono:0", chrono 0);
      ("cdcl+chrono:1", chrono 1);
      ( "cdcl+chrono:0+nolearn",
        { (chrono 0) with Search.learn = false; Search.pb = false } );
      ( "cdcl+chrono:0+luby:1+phase",
        { (chrono 0) with Search.restarts = Restart.Luby 1; Search.phase_saving = true }
      );
      ("cdcl+nolearn", { on with Search.learn = false; Search.pb = false });
      (* M19-config-T23 (D-0328): the PB row's own asserting level as the jump. *)
      ("cdcl+pbjump", { on with Search.pb_jump = true });
      ("cdcl+pbjump+chrono:1", { (chrono 1) with Search.pb_jump = true });
      ( "cdcl+luby:1+phase",
        { on with Search.restarts = Restart.Luby 1; Search.phase_saving = true } );
      ( "cdcl+alternate+luby:1+phase",
        {
          on with
          Search.search = Search.Alternate;
          Search.restarts = Restart.Luby 1;
          Search.phase_saving = true;
        } );
    ]
  in
  let far = ref 0 and chronos = ref 0 and repushed = ref 0 in
  let pb_rows = ref 0 and pb_jumps = ref 0 in
  List.iter
    (fun (name, src) ->
      let base = solve_with dir (name ^ "_dfs") src off in
      let base_kinds = rule_kinds base.proof in
      List.iter
        (fun (cname, config) ->
          let tag =
            Printf.sprintf "%s_%s" name
              (String.map (function ':' | '+' -> '_' | c -> c) cname)
          in
          let r = solve_with dir tag src config in
          let st = r.stats in
          far := !far + st.Search.lo_far;
          chronos := !chronos + st.Search.lo_chrono;
          repushed := !repushed + st.Search.lo_repushed;
          pb_rows := !pb_rows + st.Search.lo_pb_rows;
          pb_jumps := !pb_jumps + st.Search.lo_pb_jumps;
          if not config.Search.pb_jump then
            check
              (Printf.sprintf "M19-T23 %s %s: no PB jump without pb_jump" name cname)
              (st.Search.lo_pb_jumps = 0);
          if config.Search.chrono = None then
            check
              (Printf.sprintf "M19-T11 %s %s: no chronological step without --chrono" name
                 cname)
              (st.Search.lo_chrono = 0 && st.Search.lo_repushed = 0);
          check
            (Printf.sprintf "M19-T10 %s %s: same answer as dfs (%s), proof %s" name cname
               r.answer r.verdict)
            (r.answer = base.answer && contains r.verdict "VERIFIED"
            && contains r.verdict "UNSATISFIABLE" = contains base.verdict "UNSATISFIABLE"
            );
          check
            (Printf.sprintf "M19-T10 %s %s: every id received is deleted" name cname)
            (r.live = 0);
          let extra =
            List.filter (fun k -> not (List.mem k base_kinds)) (rule_kinds r.proof)
          in
          check
            (Printf.sprintf "M19-T10 %s %s: no rule kind the dfs proof lacks%s" name cname
               (if extra = [] then "" else ": " ^ String.concat "," extra))
            (extra = []);
          check
            (Printf.sprintf
               "M19-T10 %s %s: the loop ran, %d conflicts, learned clauses unit at the \
                resume %d/%d, %d direct assertions"
               name cname st.Search.conflicts st.Search.lo_asserting st.Search.lo_checked
               st.Search.lo_direct)
            (st.Search.cdcl_run && st.Search.conflicts > 0
            && st.Search.lo_asserting = st.Search.lo_checked
            && st.Search.lo_direct = 0))
        configs)
    [ ("pigeons54", pigeons); ("queens8", queens 8); ("queens6opt", queens ~opt:true 6) ];
  check (Printf.sprintf "M19-T10: the loop skipped levels at %d resumes" !far) (!far > 0);
  check
    (Printf.sprintf
       "M19-T11: chronological steps taken in place of a long jump: %d (fallback \
        assertions pushed again: %d)"
       !chronos !repushed)
    (!chronos > 0);
  (* Whether a row asserts lower than its clause depends on the model; on these three it
     never does, so the jump itself is pinned by [test_pb_row_jump] and by D-0328's runs. *)
  check
    (Printf.sprintf
       "M19-T23: conflicts that learned a PB row with an instance %d (jumps to the row's \
        lower level %d)"
       !pb_rows !pb_jumps)
    (!pb_rows > 0)

(* M19-config-T25 (D-0336): trail saving under the CDCL loop. Each configuration with
   BAGUETTE_TRAIL_SAVE's two settings against [dfs] on the same models, through the real
   checker: the same answer, the proof VERIFIED (every replayed entry's line is RUP against
   the line its first push wrote, which the backjump kept), every id deleted (I-X2, audit
   on: a kept line is deleted once, by the level it was replayed at or by the segment), no
   rule kind the [dfs] proof lacks (the replay adds none), and, over the lane, entries
   saved, kept lines and entries replayed. Off by default, and with it off nothing is
   saved. *)
let test_trail_save () =
  check "M19-config-T25: trail saving is OFF unless BAGUETTE_TRAIL_SAVE turns it on"
    (Sys.getenv_opt "BAGUETTE_TRAIL_SAVE" <> None
    || Search.default_config.Search.trail_save = Search.Ts_off);
  let dir = Filename.temp_file "baguette_trailsave" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let off =
    { Search.default_config with Search.cdcl = false; Search.trail_save = Search.Ts_off }
  in
  let loop = { off with Search.cdcl = true; Search.chrono = None } in
  let on = { loop with Search.trail_save = Search.Ts_on } in
  let keep = { loop with Search.trail_save = Search.Ts_keep } in
  let restarting c =
    { c with Search.restarts = Restart.Luby 1; Search.phase_saving = true }
  in
  let configs =
    [
      ("loop", loop);
      ("on", on);
      ("keep", keep);
      ("on+luby:1+phase", restarting on);
      ("keep+luby:1+phase", restarting keep);
      ( "on+alternate+luby:1+phase",
        { (restarting on) with Search.search = Search.Alternate } );
      ( "keep+alternate+luby:1+phase",
        { (restarting keep) with Search.search = Search.Alternate } );
      ("on+nolearn", { on with Search.learn = false; Search.pb = false });
      ("on+chrono:1", { on with Search.chrono = Some 1 });
      ("on+pbjump", { on with Search.pb_jump = true });
    ]
  in
  let saved = ref 0 and kept = ref 0 and pushed = ref 0 and reused = ref 0 in
  List.iter
    (fun (name, src) ->
      let base = solve_with dir (name ^ "_dfs") src off in
      let base_kinds = rule_kinds base.proof in
      List.iter
        (fun (cname, config) ->
          let tag =
            Printf.sprintf "ts_%s_%s" name
              (String.map (function ':' | '+' -> '_' | c -> c) cname)
          in
          let r = solve_with dir tag src config in
          let st = r.stats in
          if config.Search.trail_save = Search.Ts_off then
            check
              (Printf.sprintf "M19-T25 %s %s: nothing saved with the switch off" name
                 cname)
              (st.Search.ts_saved = 0 && st.Search.ts_pushed = 0)
          else (
            saved := !saved + st.Search.ts_saved;
            kept := !kept + st.Search.ts_kept;
            pushed := !pushed + st.Search.ts_pushed;
            reused := !reused + st.Search.ts_reused);
          check
            (Printf.sprintf "M19-T25 %s %s: same answer as dfs (%s), proof %s" name cname
               r.answer r.verdict)
            (r.answer = base.answer && contains r.verdict "VERIFIED"
            && contains r.verdict "UNSATISFIABLE" = contains base.verdict "UNSATISFIABLE"
            );
          check
            (Printf.sprintf "M19-T25 %s %s: every id received is deleted" name cname)
            (r.live = 0);
          let extra =
            List.filter (fun k -> not (List.mem k base_kinds)) (rule_kinds r.proof)
          in
          check
            (Printf.sprintf "M19-T25 %s %s: no rule kind the dfs proof lacks%s" name cname
               (if extra = [] then "" else ": " ^ String.concat "," extra))
            (extra = []);
          check
            (Printf.sprintf
               "M19-T25 %s %s: the loop ran (%d conflicts), its assertions held %d/%d"
               name cname st.Search.conflicts st.Search.lo_asserting st.Search.lo_checked)
            (st.Search.cdcl_run && st.Search.lo_asserting = st.Search.lo_checked))
        configs)
    [
      ("pigeons54", pigeons);
      ("queens8", queens 8);
      ("queens10", queens 10);
      ("queens6opt", queens ~opt:true 6);
      ("queens8opt", queens ~opt:true 8);
    ];
  check
    (Printf.sprintf
       "M19-T25: entries saved %d, trace lines kept %d, entries replayed %d (%d saved \
        again without materialising)"
       !saved !kept !pushed !reused)
    (!saved > 0 && !kept > 0 && !pushed > 0)

(* M19-config-T23 (D-0328): the level a learned PB row asserts at, on a hand-built trail.
   p1 false at level 1, p2 false and p5 true at level 2, p3 false at level 3, p4 free; the
   conflict level is 3. A literal that is TRUE counts in the slack and is not propagated;
   a literal nothing assigns counts too (the reading [Pb_analysis.asserting_level] leaves
   out under its default, D-0315 section 7). *)
let test_pb_row_jump () =
  let module Learned = Baguette_core.Learned in
  let names = [| "p1"; "p2"; "p3"; "p4"; "p5" |] in
  let s = Store.create ~names ~domains:(Array.make 5 (Domain.make 0 1)) in
  let r = Reason.because ~concludes:None Reason.none (Explanation.model_row 1) in
  let v i = Var.of_int (i - 1) in
  Store.new_level s;
  ignore (Store.set_hi s (v 1) 0 r : Store.outcome);
  Store.new_level s;
  ignore (Store.set_hi s (v 2) 0 r : Store.outcome);
  ignore (Store.set_lo s (v 5) 1 r : Store.outcome);
  Store.new_level s;
  ignore (Store.set_hi s (v 3) 0 r : Store.outcome);
  let p i = Lit.pos (Lit.Ge (Printf.sprintf "p%d" i, 1)) in
  let jump terms degree =
    Search.pb_row_jump s ~entry:0 ~top:3
      (Learned.make (List.map (fun (a, i) -> (a, p i)) terms) degree)
  in
  let show = function None -> "none" | Some l -> string_of_int l in
  let cases =
    [
      ( "p1 + p2 + p3 + p4 >= 2 asserts at 2 (p3, p4 free there, slack 0)",
        jump [ (1, 1); (1, 2); (1, 3); (1, 4) ] 2,
        Some 2 );
      ("2 p1 + p2 + p3 >= 2 asserts at 1", jump [ (2, 1); (1, 2); (1, 3) ] 2, Some 1);
      ("p1 + p2 + p3 >= 3 asserts at 0", jump [ (1, 1); (1, 2); (1, 3) ] 3, Some 0);
      ( "p5 + p1 + p2 >= 1: the true p5 holds it up, no level below 3",
        jump [ (1, 5); (1, 1); (1, 2) ] 1,
        None );
      ( "a row with a value literal is not read",
        Search.pb_row_jump s ~entry:0 ~top:3
          (Learned.make [ (1, p 1); (1, Lit.pos (Lit.Eq ("p4", 1))) ] 1),
        None );
    ]
  in
  List.iter
    (fun (what, got, want) ->
      check
        (Printf.sprintf "M19-T23 pb_row_jump: %s (got %s)" what (show got))
        (got = want))
    cases

(* D-0341: the jump and the classification of a row against a clause, read through the
   ladder. x in 0..20; level 1 sets p1 false; level 2 raises lo(x) to 9 and then to 10
   (two entries); level 3 sets p3 false. The row ~[x>=9] + ~[x>=10] >= 1 is the unit
   "x < 10": read literal by literal its two rungs are two literals of coefficient 1 against
   a slack of 1, and it asserts nowhere below level 2, where both are false; read through
   the ladder they are one group of mass 2 > 1, and it asserts x < 10 at level 0. With p1
   beside them, "x < 10 or p1", the ladder reading forces x < 10 at level 1, where p1 is
   false, and the literal one again waits for level 2. *)
let test_pb_row_jump_ladder () =
  let module Learned = Baguette_core.Learned in
  let module Pb_analysis = Baguette_core.Pb_analysis in
  let names = [| "p1"; "x"; "p3" |] in
  let s =
    Store.create ~names ~domains:[| Domain.make 0 1; Domain.make 0 20; Domain.make 0 1 |]
  in
  let r = Reason.because ~concludes:None Reason.none (Explanation.model_row 1) in
  Store.new_level s;
  ignore (Store.set_hi s (Var.of_int 0) 0 r : Store.outcome);
  Store.new_level s;
  ignore (Store.set_lo s (Var.of_int 1) 9 r : Store.outcome);
  ignore (Store.set_lo s (Var.of_int 1) 10 r : Store.outcome);
  Store.new_level s;
  ignore (Store.set_hi s (Var.of_int 2) 0 r : Store.outcome);
  let xn k = Lit.neg (Lit.Ge ("x", k))
  and p i = Lit.pos (Lit.Ge (Printf.sprintf "p%d" i, 1)) in
  let row terms degree = Learned.make terms degree in
  let jump ~ladder terms degree =
    let saved = !Pb_analysis.ladder_stop_setting in
    Pb_analysis.ladder_stop_setting := ladder;
    let j = Search.pb_row_jump s ~entry:0 ~top:3 (row terms degree) in
    Pb_analysis.ladder_stop_setting := saved;
    j
  in
  let unit_x = [ (1, xn 9); (1, xn 10) ] in
  let show = function None -> "none" | Some l -> string_of_int l in
  List.iter
    (fun (what, got, want) ->
      check (Printf.sprintf "D-0341 pb_row_jump: %s (got %s)" what (show got)) (got = want))
    [
      ( "~[x>=9] + ~[x>=10] >= 1, literal by literal: level 2, where it conflicts",
        jump ~ladder:false unit_x 1,
        Some 2 );
      ( "~[x>=9] + ~[x>=10] >= 1, through the ladder: level 0",
        jump ~ladder:true unit_x 1,
        Some 0 );
      ( "~[x>=9] + ~[x>=10] + p1 >= 1, through the ladder: level 1",
        jump ~ladder:true ((1, p 1) :: unit_x) 1,
        Some 1 );
      ( "~[x>=9] + ~[x>=10] + p1 >= 1, literal by literal: level 2",
        jump ~ladder:false ((1, p 1) :: unit_x) 1,
        Some 2 );
    ];
  (* [Pb_analysis.vs_clause] over the bounds at level 0 (x in 0..20, p1 and p3 in 0..1). *)
  let vs terms degree clause = Pb_analysis.vs_clause s ~row:(row terms degree) ~clause in
  let name = function
    | Pb_analysis.Vs_equal -> "equal"
    | Pb_analysis.Vs_row_stronger -> "row stronger"
    | Pb_analysis.Vs_clause_stronger -> "clause stronger"
    | Pb_analysis.Vs_incomparable -> "incomparable"
    | Pb_analysis.Vs_unread -> "unread"
  in
  List.iter
    (fun (what, got, want) ->
      check (Printf.sprintf "D-0341 vs_clause: %s (got %s)" what (name got)) (got = want))
    [
      ( "56 ~[x>=10] + ~[x>=9] >= 1 is the clause x < 10",
        vs [ (56, xn 10); (1, xn 9) ] 1 [ xn 10 ],
        Pb_analysis.Vs_equal );
      ( "x < 9 is stronger than x < 10",
        vs [ (1, xn 9) ] 1 [ xn 10 ],
        Pb_analysis.Vs_row_stronger );
      ( "x < 10 or p1 is weaker than x < 10",
        vs [ (1, xn 10); (1, p 1) ] 1 [ xn 10 ],
        Pb_analysis.Vs_clause_stronger );
      ( "2 ~[x>=10] + p1 + p3 >= 2 against x < 9 or p1: incomparable",
        vs [ (2, xn 10); (1, p 1); (1, p 3) ] 2 [ xn 9; p 1 ],
        Pb_analysis.Vs_incomparable );
    ]

(* D-0341: the LBD of a row that is a clause counts each group's weakest falsified rung
   only. lo(x) rises to 9 at level 1 and to 10 at level 2; ~[x>=9] + ~[x>=10] >= 1 is the
   clause "x < 10", whose literal is falsified at level 2: one level, where the row's
   falsified literals sit at two. A row that says more than a clause is not read. *)
let test_clause_lbd () =
  let module Learned = Baguette_core.Learned in
  let module Pb_analysis = Baguette_core.Pb_analysis in
  let s = Store.create ~names:[| "x" |] ~domains:[| Domain.make 0 20 |] in
  let r = Reason.because ~concludes:None Reason.none (Explanation.model_row 1) in
  Store.new_level s;
  ignore (Store.set_lo s (Var.of_int 0) 9 r : Store.outcome);
  Store.new_level s;
  ignore (Store.set_lo s (Var.of_int 0) 10 r : Store.outcome);
  let xn k = Lit.neg (Lit.Ge ("x", k)) in
  let lbd terms degree = Pb_analysis.clause_lbd s (Learned.make terms degree) in
  check "D-0341 clause_lbd: ~[x>=9] + ~[x>=10] >= 1 counts level 2 only"
    (lbd [ (1, xn 9); (1, xn 10) ] 1 = Some 1);
  check "D-0341 clause_lbd: 2 ~[x>=9] + ~[x>=10] >= 2 says more than a clause, not read"
    (lbd [ (2, xn 9); (1, xn 10) ] 2 = None)

(* ------------------------------------------- M19-config-T8 (D-0250): probing at the root

   Three small models, each built so that the root fixpoint does not see what one probe
   does. [probe_sat]: x = 1 forces y = z = 1 through a linear row, and int_ne refutes it, so
   x = 1 FAILS and x >= 2 is asserted at the root; x's declared domain {1,3,5} makes that
   push SETTLE past the hole at 2 (I-X9's path, with the holes' facts). SATISFIABLE, so the
   database is not contradictory and each unit line is really checked (D-0053, D-0066).
   [probe_bool]: the same over 0/1 variables, a -> b, a -> c and b + c <= 1, so a = 1 fails. [probe_unsat]: three pairwise int_ne over
   1..2; value consistency sees nothing at the root, and both values of the first variable
   fail, so probing alone refutes the model with no decision. *)
let probe_sat =
  "var {1,3,5}: x :: output_var;\n\
   var 1..2: y :: output_var;\n\
   var 1..2: z :: output_var;\n\
   constraint int_ne(y,z);\n\
   constraint int_lin_le([1,1,-1],[y,z,x],1);\n\
   solve satisfy;\n"

let probe_bool =
  "var 0..1: a :: output_var;\n\
   var 0..1: b :: output_var;\n\
   var 0..1: c :: output_var;\n\
   constraint int_lin_le([1,-1],[a,b],0);\n\
   constraint int_lin_le([1,-1],[a,c],0);\n\
   constraint int_lin_le([1,1],[b,c],1);\n\
   solve satisfy;\n"

let probe_unsat =
  "var 1..2: x :: output_var;\n\
   var 1..2: y :: output_var;\n\
   var 1..2: z :: output_var;\n\
   constraint int_ne(x,y);\n\
   constraint int_ne(y,z);\n\
   constraint int_ne(x,z);\n\
   solve satisfy;\n"

(* The proof with the unit line [@c<cid>]'s single literal negated. *)
let flip_unit proof cid =
  let tag = Printf.sprintf "@c%d " cid in
  let lines = String.split_on_char '\n' proof in
  let found = ref false in
  let flip l =
    if String.length l > String.length tag && String.sub l 0 (String.length tag) = tag
    then (
      found := true;
      String.split_on_char ' ' l
      |> List.map (fun w ->
             if String.length w > 0 && w.[0] = '~' then
               String.sub w 1 (String.length w - 1)
             else if
               String.length w > 0
               && (match w.[0] with 'a' .. 'z' | 'A' .. 'Z' | '_' -> true | _ -> false)
               && w <> "rup"
             then "~" ^ w
             else w)
      |> String.concat " ")
    else l
  in
  let out = String.concat "\n" (List.map flip lines) in
  (!found, out)

let rup_wording =
  "The constraint is not implied by reverse unit propagation (RUP) from core and"

let test_probe () =
  check "M19-config-T8: probing is OFF unless BAGUETTE_PROBE turns it on"
    (Sys.getenv_opt "BAGUETTE_PROBE" <> None
    || Baguette_core.Probe.mode_of_env () = Baguette_core.Probe.Off);
  let dir = Filename.temp_file "baguette_probe" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let saved = Baguette_core.Probe.mode () in
  let run name src mode =
    Baguette_core.Probe.set_mode mode;
    Baguette_core.Probe.last := None;
    let r = solve_with dir name src Search.default_config in
    (r, !Baguette_core.Probe.last)
  in
  List.iter
    (fun (name, src, answer) ->
      let off, c_off = run (name ^ "_off") src Baguette_core.Probe.Off in
      let on, c_on = run (name ^ "_root") src Baguette_core.Probe.Root in
      check (name ^ ": off never calls the pass") (c_off = None);
      check
        (name ^ ": same answer off and root")
        (off.answer = answer && on.answer = answer);
      check (name ^ ": the root proof is VERIFIED") (contains on.verdict "VERIFIED");
      check (name ^ ": every id deleted (I-X2)") (on.live = 0 || answer = "UNSAT");
      check (name ^ ": M1-T36's identity") on.consistent;
      match c_on with
      | None -> check (name ^ ": the pass ran") false
      | Some c ->
          check
            (name ^ ": at least one literal failed")
            (c.Baguette_core.Probe.failed >= 1);
          if answer = "UNSAT" then (
            check
              (name ^ ": refuted by probing, no decision")
              (c.Baguette_core.Probe.refuted && on.stats.Search.decisions = 0);
            check
              (name ^ ": the proof has no rule the search does not write")
              (List.for_all
                 (fun k -> List.mem k (rule_kinds off.proof))
                 (rule_kinds on.proof)))
          else
            (* The load-bearing check (CLAUDE.md, proof discipline): on a SATISFIABLE
               model, each derived unit flipped must be refused by the checker AT that
               line, with the full RUP wording. *)
            List.iter
              (fun cid ->
                let found, mutated = flip_unit on.proof cid in
                check (Printf.sprintf "%s: unit @c%d is on the page" name cid) found;
                let base = Filename.concat dir (Printf.sprintf "%s_root" name) in
                let mut = Printf.sprintf "%s_flip%d.pbp" base cid in
                let oc = open_out mut in
                output_string oc mutated;
                close_out oc;
                match Baguette_proof.Checker.find () with
                | None -> check "a checker is installed" false
                | Some vp ->
                    let log = mut ^ ".log" in
                    ignore
                      (Sys.command
                         (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote vp)
                            (Filename.quote (base ^ ".opb"))
                            (Filename.quote mut) (Filename.quote log)));
                    let out = read_file log in
                    check
                      (Printf.sprintf "%s: unit @c%d flipped is refused as not RUP" name
                         cid)
                      ((not (contains out "VERIFIED")) && contains out rup_wording))
              c.Baguette_core.Probe.units)
    [
      ("probe_sat", probe_sat, "SAT");
      ("probe_bool", probe_bool, "SAT");
      ("probe_unsat", probe_unsat, "UNSAT");
    ];
  Baguette_core.Probe.set_mode saved

(* ------------------------------------- M19-config-T17 (D-0286): the budget INSIDE a probe

   The pass's budget is asked inside a probe (by the engine every 128 runs, by the trace at
   every entry), and a probe it cuts is ABANDONED: level 1 popped, its lines wiped, no
   nogood, the search starting from the root as it stood. [probe_chain]: a chain of 150
   Booleans b_i <= b_(i+1), so the probe b_1 >= 1 survives after 149 runs, past the
   engine's poll; the small models of [test_probe] fail a probe in a few runs, so a budget
   that runs out there is met by the trace. Over a range of budgets every run must give
   the answer, a VERIFIED proof with every id deleted and M1-T36's identity, and both
   places of abandonment must occur. Then [Degree] on the [test_probe] models: same
   answers, verified, a literal still fails. *)
let probe_chain =
  let n = 150 in
  let b = Buffer.create 8192 in
  for i = 1 to n do
    Buffer.add_string b (Printf.sprintf "var 0..1: b%d :: output_var;\n" i)
  done;
  for i = 1 to n - 1 do
    Buffer.add_string b
      (Printf.sprintf "constraint int_lin_le([1,-1],[b%d,b%d],0);\n" i (i + 1))
  done;
  Buffer.add_string b "solve satisfy;\n";
  Buffer.contents b

let test_probe_budget () =
  let module P = Baguette_core.Probe in
  let dir = Filename.temp_file "baguette_probe_budget" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let saved = P.mode () and saved_variant = P.variant () in
  P.set_mode P.Root;
  let places = ref [] in
  let run name src b =
    P.set_budget b;
    P.last := None;
    let r = solve_with dir name src Search.default_config in
    (r, !P.last)
  in
  List.iter
    (fun (name, src, answer, budgets) ->
      List.iter
        (fun b ->
          let tag = Printf.sprintf "%s, budget %d" name b in
          let r, c = run (Printf.sprintf "%s_b%d" name b) src b in
          check (tag ^ ": the answer") (r.answer = answer);
          check (tag ^ ": the proof is VERIFIED") (contains r.verdict "VERIFIED");
          check (tag ^ ": every id deleted (I-X2)") (r.live = 0 || answer = "UNSAT");
          check (tag ^ ": M1-T36's identity") r.consistent;
          match c with
          | None -> check (tag ^ ": the pass ran") false
          | Some c ->
              check (tag ^ ": at most one probe abandoned") (c.P.abandoned <= 1);
              if c.P.abandoned = 1 then (
                check (tag ^ ": an abandoned probe ends the pass") c.P.budget_hit;
                places := c.P.abandoned_in :: !places))
        budgets)
    [
      ("probe_chain", probe_chain, "SAT", [ 1; 100; 160; 200; 250; 300; 400; 600 ]);
      ("probe_sat", probe_sat, "SAT", List.init 24 (fun i -> i + 1));
      ("probe_bool", probe_bool, "SAT", List.init 24 (fun i -> i + 1));
      ("probe_unsat", probe_unsat, "UNSAT", List.init 24 (fun i -> i + 1));
    ];
  check "D-0286: a probe was abandoned inside its propagation"
    (List.mem "propagation" !places);
  check "D-0286: a probe was abandoned inside its trace" (List.mem "trace" !places);
  P.budget_override := None;
  P.set_variant P.Degree;
  List.iter
    (fun (name, src, answer) ->
      let r, c = run (name ^ "_degree") src P.default_budget in
      P.budget_override := None;
      check (name ^ ", degree: the answer") (r.answer = answer);
      check (name ^ ", degree: the proof is VERIFIED") (contains r.verdict "VERIFIED");
      check
        (name ^ ", degree: a literal still fails")
        (match c with Some c -> c.P.failed >= 1 | None -> false))
    [
      ("probe_sat", probe_sat, "SAT");
      ("probe_bool", probe_bool, "SAT");
      ("probe_unsat", probe_unsat, "UNSAT");
    ];
  P.budget_override := None;
  P.set_variant saved_variant;
  P.set_mode saved

(* ------------------------------------- M19-config-T17 continued (D-0300): the yield stop

   [Yield] is [Root] that ends the pass after K probes in a row survived. On each model,
   over K = 0 (no stop) to 6: the answer, a VERIFIED proof, every id deleted; K = 0 probes
   exactly what [Root] probes; a pass the stop ended ends on K survivors in a row after its
   last failure; and a larger K never probes less. *)
let test_probe_yield () =
  let module P = Baguette_core.Probe in
  let dir = Filename.temp_file "baguette_probe_yield" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let saved = P.mode () and saved_variant = P.variant () in
  P.set_mode P.Root;
  let run name src =
    P.last := None;
    let r = solve_with dir name src Search.default_config in
    (r, Option.get !P.last)
  in
  let hits = ref 0 in
  List.iter
    (fun (name, src, answer) ->
      P.set_variant P.Store_order;
      let _, root = run (name ^ "_root") src in
      P.set_variant P.Yield;
      let prev = ref 0 in
      List.iter
        (fun k ->
          P.set_yield k;
          let tag = Printf.sprintf "%s, yield %d" name k in
          let r, c = run (Printf.sprintf "%s_y%d" name k) src in
          check (tag ^ ": the answer") (r.answer = answer);
          check (tag ^ ": the proof is VERIFIED") (contains r.verdict "VERIFIED");
          check (tag ^ ": every id deleted (I-X2)") (r.live = 0 || answer = "UNSAT");
          check (tag ^ ": M1-T36's identity") r.consistent;
          if k = 0 then
            check
              (tag ^ ": no stop probes what root probes")
              (c.P.probed = root.P.probed && c.P.failed = root.P.failed
             && not c.P.yield_hit);
          if c.P.yield_hit then (
            incr hits;
            let last = match c.P.fails_at with f :: _ -> f | [] -> 0 in
            check
              (tag ^ ": the stop came after K survivors in a row")
              (c.P.probed - last = k));
          check (tag ^ ": a larger K probes no less") (k = 0 || c.P.probed >= !prev);
          if k > 0 then prev := c.P.probed)
        [ 0; 1; 2; 3; 4; 6 ])
    [
      ("probe_chain", probe_chain, "SAT");
      ("probe_sat", probe_sat, "SAT");
      ("probe_bool", probe_bool, "SAT");
      ("probe_unsat", probe_unsat, "UNSAT");
    ];
  check "D-0300: the yield stop ended some pass" (!hits > 0);
  P.yield_override := None;
  P.set_variant saved_variant;
  P.set_mode saved

(* ------------------------------------ M19-config-T7 (D-0303): the incumbent as a guide

   BAGUETTE_OPT=phase|lns (lib/core/guide.ml). Three lanes:

   - the two models of test/models/opt_guide_*_opt.fzn, restated here, under the free search
     with Luby restarts of unit 1 and the guide's unit at 2, so that neighbourhoods start
     on models of ten variables: same optimum as the guide off, VERIFIED, every id deleted,
     M1-T36's identity, no rule kind the run without the guide lacks, and under lns at
     least one neighbourhood started and one ended by a restart;
   - a STOPPED run of each mode (the stop after a few nodes, once an incumbent exists): its
     `conclusion BOUNDS` is VERIFIED;
   - D-0303 section 2's hand-written pair: an abandoned neighbourhood then a later
     conclusion, VERIFIED; and three mutations, each REFUSED at its line with the full RUP
     wording over a database that is still satisfiable there (D-0066: the refusal is a
     judgement, not the vacuity of a contradictory database). *)
let knap_src =
  "var 0..1: x1 :: output_var;\n\
   var 0..1: x2 :: output_var;\n\
   var 0..1: x3 :: output_var;\n\
   var 0..1: x4 :: output_var;\n\
   var 0..1: x5 :: output_var;\n\
   var 0..1: x6 :: output_var;\n\
   var 0..1: x7 :: output_var;\n\
   var 0..1: x8 :: output_var;\n\
   var 0..1: x9 :: output_var;\n\
   var 0..1: x10 :: output_var;\n\
   var 0..37: value :: output_var;\n\
   constraint int_lin_le([4,5,6,3,7,4,5,6,2,4],[x1,x2,x3,x4,x5,x6,x7,x8,x9,x10],20);\n\
   constraint \
   int_lin_eq([3,4,5,2,6,3,4,5,2,3,-1],[x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,value],0);\n\
   solve maximize value;\n"

let assign_src =
  "var 1..5: s1 :: output_var;\n\
   var 1..5: s2 :: output_var;\n\
   var 1..5: s3 :: output_var;\n\
   var 1..5: s4 :: output_var;\n\
   var 1..5: s5 :: output_var;\n\
   var 2..7: k1;\n\
   var 2..7: k2;\n\
   var 2..7: k3;\n\
   var 2..7: k4;\n\
   var 2..7: k5;\n\
   var 5..35: cost :: output_var;\n\
   constraint all_different_int([s1,s2,s3,s4,s5]);\n\
   constraint array_int_element(s1,[4,2,7,5,3],k1);\n\
   constraint array_int_element(s2,[3,6,2,4,7],k2);\n\
   constraint array_int_element(s3,[5,4,3,6,2],k3);\n\
   constraint array_int_element(s4,[2,7,5,3,6],k4);\n\
   constraint array_int_element(s5,[6,2,4,3,5],k5);\n\
   constraint int_lin_eq([1,1,1,1,1,-1],[k1,k2,k3,k4,k5,cost],0);\n\
   solve minimize cost;\n"

(* D-0303 section 2, verbatim: the model, the honest proof, and the three mutations. *)
let lns_opb =
  "* #variable= 4 #constraint= 2\n\
   min: +3 x1 +2 x2 +2 x3 +1 x4 ;\n\
   +1 x1 +1 x2 +1 x3 +1 x4 >= 2 ;\n\
   +1 x1 +1 x2 >= 1 ;\n"

let lns_pbp ~extra ~honest_tail =
  String.concat "\n"
    ([
       "pseudo-Boolean proof version 3.0";
       "f 2 ;";
       "@s1 soli x1 ~x2 x3 ~x4 ;";
       "% neighbourhood 1 fixes x1 = 1, never written; its trace line names no decision";
       "@t1 rup +1 ~x1 +1 ~x2 >= 1 ;";
     ]
    @ extra
    @ (if honest_tail then
         [
           "% neighbourhood 1 abandoned by a restart: nothing written";
           "@s2 soli ~x1 x2 ~x3 x4 ;";
           "% neighbourhood 2 fixes x1 = 1 and is exhausted: a real RUP nogood";
           "@n2 rup +1 ~x1 >= 1 ;";
           "@z rup >= 1 ;";
           "output NONE ;";
           "conclusion BOUNDS 3 : @z 3 ;";
         ]
       else [ "@z rup >= 1 ;"; "output NONE ;"; "conclusion BOUNDS 5 : @z 5 ;" ])
    @ [ "end pseudo-Boolean proof ;"; "" ])

(* The stale pick, on a store driven by hand (D-0303 section 4). A first child fixes the
   first prefix variable and one variable outside the prefix; its sibling fixes the first
   prefix variable the other way and the SECOND prefix variable: same level, same trail
   length. The pick cached at the first child names the second prefix variable, fixed in
   the sibling; handing it back is what crashed [Search.branch_split]. The sibling's pick
   must be [None] (it is back in the prefix: exhausted) or an unfixed variable. *)
let test_guide_stale_pick () =
  let module G = Baguette_core.Guide in
  let n = 4 in
  let fresh () =
    Store.create
      ~names:(Array.init n (Printf.sprintf "g%d"))
      ~domains:(Array.make n (Domain.make 0 1))
  in
  let why = Reason.because ~concludes:None Reason.none (Explanation.model_row 1) in
  let saved = !G.unit in
  G.unit := 1;
  let guide () =
    let g = G.create G.Lns n in
    G.on_solution g (List.init n (fun i -> (Var.of_int i, 1)));
    G.on_restart g ~luby:true;
    g
  in
  (* A dry run on a guide drawn the same way (the seed is a constant) names the prefix. *)
  let prefix =
    let g = guide () and store = fresh () in
    match G.pick g store ~node:1 with
    | Some (v1, _) -> (
        Store.new_level store;
        ignore (Store.fix store v1 1 why);
        match G.pick g store ~node:2 with Some (v2, _) -> Some (v1, v2) | None -> None)
    | None -> None
  in
  (match prefix with
  | None -> check "D-0303 stale pick: the neighbourhood fixes two of four variables" false
  | Some (v1, v2) ->
      let w =
        List.find
          (fun i -> Var.to_int v1 <> i && Var.to_int v2 <> i)
          (List.init n (fun i -> i))
      in
      let g = guide () and store = fresh () in
      ignore (G.pick g store ~node:1);
      (* the first child: v1 decided, w propagated, then the order is asked *)
      Store.new_level store;
      ignore (Store.fix store v1 1 why);
      ignore (Store.fix store (Var.of_int w) 0 why);
      let tl = Store.trail_length store in
      let p1 = G.pick g store ~node:2 in
      check "D-0303 stale pick: the first child's pick is the second prefix variable"
        (match p1 with Some (v, _) -> v = v2 | None -> false);
      (* its sibling: v1 the other way, v2 propagated *)
      Store.backtrack store;
      Store.new_level store;
      ignore (Store.fix store v1 0 why);
      ignore (Store.fix store v2 1 why);
      check "D-0303 stale pick: the sibling has the first child's level and trail length"
        (Store.trail_length store = tl && Store.level store = 1);
      let p2 = G.pick g store ~node:3 in
      check "D-0303 stale pick: the sibling's pick is not the first child's, now fixed"
        (match p2 with
        | None -> true
        | Some (v, s) ->
            let d = Store.get store v in
            (not (Domain.is_fixed d)) && Domain.mem d s);
      check "D-0303 stale pick: the sibling is read as the neighbourhood exhausted"
        (p2 = None);
      Store.backtrack store);
  G.unit := saved

(* lns3's two rules on when a window opens (D-0320), driven by hand on a guide of four
   variables with [unit] 10, so a window of luby(w) is 10 * luby(w) conflicts, and a
   neighbourhood 3 (the budget set by hand: lns3's own is [unit] * 3 / 20, D-0320 s8). The GATE holds the first window until two Luby runs in a row have not
   improved the incumbent, and is gone once a window has opened. The DECAY halves the share of
   the next window after a window in which no neighbourhood improved, down to 1/8, saves up a
   share too small for one neighbourhood, and doubles the share after a window that improved.
   lns2 opens a window at the first Luby restart with an incumbent and keeps its share at 1. *)
let test_guide_lns3_windows () =
  let module G = Baguette_core.Guide in
  let saved = !G.unit and saved_budget = !G.budget_override in
  G.unit := 10;
  G.budget_override := Some 3;
  let asn = List.init 4 (fun i -> (Var.of_int i, 1)) in
  (* the open window's neighbourhoods each spend their budget, none improves *)
  let drain g =
    let k = ref 0 in
    while G.active g && !k < 1000 do
      incr k;
      if G.on_conflict g then G.on_restart g ~luby:false
    done
  in
  let weight g w = contains (G.diag_line g) (Printf.sprintf "weight=%s " w) in
  let g = G.create G.Lns3 4 in
  G.on_restart g ~luby:true;
  check "D-0320 lns3: no incumbent, no window" (not (G.active g));
  G.on_solution g asn;
  G.on_restart g ~luby:true;
  check "D-0320 lns3 gate: no window after a run that improved" (not (G.active g));
  G.on_restart g ~luby:true;
  check "D-0320 lns3 gate: none after one run without improvement" (not (G.active g));
  G.on_restart g ~luby:true;
  check "D-0320 lns3 gate: a window after two runs without improvement" (G.active g);
  drain g;
  check "D-0320 lns3 decay: a window without improvement halves the share"
    (weight g "0.500");
  G.on_solution g asn;
  G.on_restart g ~luby:true;
  check "D-0320 lns3 gate: gone once a window has opened, after a run that improved"
    (G.active g);
  drain g;
  check "D-0320 lns3 decay: halved again" (weight g "0.250");
  G.on_restart g ~luby:true;
  check "D-0320 lns3 decay: 2.5 conflicts are saved up, no window" (not (G.active g));
  G.on_restart g ~luby:true;
  check "D-0320 lns3 decay: 2.5 + 5 conflicts open a window" (G.active g);
  drain g;
  G.on_restart g ~luby:true;
  drain g;
  check "D-0320 lns3 decay: the share stops at 1/8" (weight g "0.125");
  let k = ref 0 in
  while (not (G.active g)) && !k < 64 do
    incr k;
    G.on_restart g ~luby:true
  done;
  G.on_solution g asn;
  check "D-0320 lns3: the improving neighbourhood ends at its next conflict"
    (G.on_conflict g);
  G.on_restart g ~luby:false;
  drain g;
  check "D-0320 lns3 decay: a window that improved doubles the share"
    (weight g "0.250" && G.n_improved g = 1);
  let g2 = G.create G.Lns2 4 in
  G.on_solution g2 asn;
  G.on_restart g2 ~luby:true;
  check "D-0320 lns2: a window at the first Luby restart with an incumbent" (G.active g2);
  drain g2;
  check "D-0320 lns2: the share stays 1" (weight g2 "1.000");
  G.budget_override := saved_budget;
  check "D-0320 s8: lns3's budget is 15 conflicts, lns2's 30, at the default unit"
    (!G.budget_override <> None
    ||
    (G.unit := 100;
     let r = G.budget_of G.Lns3 = 15 && G.budget_of G.Lns2 = 30 in
     r));
  G.unit := saved

(* BAGUETTE_LNS_REPLACE (D-0320), driven by hand on a guide of six 0/1 variables: the
   prefix is placed, the free part takes a decision, then the CDCL loop's jump back to
   level 1 is played. With the switch on, the walk decides the open prefix literals again
   and the neighbourhood goes on; a second jump whose asserted literal falsifies a prefix
   literal is read as the neighbourhood exhausted. With it off, the first jump already is. *)
let test_guide_replace () =
  let module G = Baguette_core.Guide in
  let n = 6 in
  let why = Reason.because ~concludes:None Reason.none (Explanation.model_row 1) in
  let saved_unit = !G.unit and saved_replace = !G.replace in
  G.unit := 10;
  let run replace =
    G.replace := replace;
    let store =
      Store.create
        ~names:(Array.init n (Printf.sprintf "r%d"))
        ~domains:(Array.make n (Domain.make 0 1))
    in
    let g = G.create G.Lns2 n in
    G.on_solution g (List.init n (fun i -> (Var.of_int i, 1)));
    G.on_restart g ~luby:true;
    let node = ref 0 in
    let ask () =
      incr node;
      G.pick g store ~node:!node
    in
    (* the placement: every pick decided at a new level *)
    let rec place acc =
      match ask () with
      | Some (v, s) ->
          Store.new_level store;
          ignore (Store.fix store v s why);
          place (v :: acc)
      | None -> List.rev acc
    in
    let prefix = place [] in
    let free = List.find (fun v -> not (List.mem v prefix)) (List.init n Var.of_int) in
    let jump_to_1 () =
      while Store.level store > 1 do
        Store.backtrack store
      done
    in
    (* the free part: one decision, then a conflict whose clause asserts at level 1 *)
    Store.new_level store;
    ignore (Store.fix store free 0 why);
    ignore (ask ());
    jump_to_1 ();
    (g, store, prefix, ask, jump_to_1)
  in
  (* off: the jump is read as the neighbourhood exhausted *)
  let g, _, prefix, ask, _ = run false in
  check
    (Printf.sprintf "D-0320 replace: the prefix fixes three of six (%d)"
       (List.length prefix))
    (List.length prefix = 3);
  check "D-0320 replace off: after the jump the order is asked, no prefix" (ask () = None);
  check "D-0320 replace off: the jump ends the neighbourhood" (G.on_conflict g);
  G.on_restart g ~luby:false;
  check "D-0320 replace off: read as exhausted" (G.n_exhausted g = 1);
  (* on: the walk decides the prefix again *)
  let g, store, prefix, ask, jump_to_1 = run true in
  let p = Array.of_list prefix in
  check "D-0320 replace on: the walk decides the second prefix literal again"
    (ask () = Some (p.(1), 1));
  Store.new_level store;
  ignore (Store.fix store p.(1) 1 why);
  check "D-0320 replace on: then the third" (ask () = Some (p.(2), 1));
  Store.new_level store;
  ignore (Store.fix store p.(2) 1 why);
  check "D-0320 replace on: then the free part" (ask () = None);
  check "D-0320 replace on: the neighbourhood goes on" (not (G.on_conflict g));
  (* a second jump, whose asserted literal is the third prefix variable the other way *)
  jump_to_1 ();
  ignore (Store.fix store p.(2) 0 why);
  check "D-0320 replace on: the walk decides the second literal again"
    (ask () = Some (p.(1), 1));
  Store.new_level store;
  ignore (Store.fix store p.(1) 1 why);
  check "D-0320 replace on: the false third literal ends the walk" (ask () = None);
  check "D-0320 replace on: the neighbourhood ends at its next conflict" (G.on_conflict g);
  G.on_restart g ~luby:false;
  check "D-0320 replace on: read as exhausted" (G.n_exhausted g = 1);
  G.unit := saved_unit;
  G.replace := saved_replace

let test_opt_guide () =
  check "D-0320: BAGUETTE_OPT is lns3 unless set"
    (Sys.getenv_opt "BAGUETTE_OPT" <> None
    || Search.default_config.Search.opt = Baguette_core.Guide.Lns3);
  check "D-0320: BAGUETTE_LNS_REPLACE is on unless set"
    (Sys.getenv_opt "BAGUETTE_LNS_REPLACE" <> None || !Baguette_core.Guide.replace);
  check "D-0312: BAGUETTE_OPT=off names the search without the guide"
    (Baguette_core.Guide.mode_of_string "off" = Some Baguette_core.Guide.Off);
  let dir = Filename.temp_file "baguette_opt" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let saved_unit = !Baguette_core.Guide.unit in
  Baguette_core.Guide.unit := 2;
  (* the arms named ...r run with BAGUETTE_LNS_REPLACE on (D-0320) *)
  let saved_replace = !Baguette_core.Guide.replace in
  let replaced mname = String.length mname = 5 && mname.[4] = 'r' in
  let free m =
    {
      Search.default_config with
      Search.restarts = Restart.Luby 1;
      Search.phase_saving = true;
      Search.search = Search.Alternate;
      Search.opt = m;
    }
  in
  List.iter
    (fun (name, src, answer) ->
      let off = solve_with dir (name ^ "_off") src (free Baguette_core.Guide.Off) in
      check
        (Printf.sprintf "D-0303 %s off: %s, %s" name off.answer off.verdict)
        (off.answer = answer && contains off.verdict "VERIFIED");
      check
        (Printf.sprintf "D-0303 %s off: no guide is built" name)
        (Search.stats_guide off.stats = None);
      let kinds = rule_kinds off.proof in
      List.iter
        (fun (mname, m) ->
          let tag = Printf.sprintf "%s_%s" name mname in
          Baguette_core.Guide.replace := replaced mname;
          let r = solve_with dir tag src (free m) in
          check
            (Printf.sprintf "D-0303 %s %s: same optimum (%s)" name mname r.answer)
            (r.answer = answer);
          check
            (Printf.sprintf "D-0303 %s %s: VERIFIED (%s)" name mname r.verdict)
            (contains r.verdict "VERIFIED");
          check
            (Printf.sprintf "D-0303 %s %s: every id deleted (I-X2)" name mname)
            (r.live = 0);
          check (Printf.sprintf "D-0303 %s %s: M1-T36's identity" name mname) r.consistent;
          let extra =
            List.filter (fun k -> not (List.mem k kinds)) (rule_kinds r.proof)
          in
          check
            (Printf.sprintf "D-0303 %s %s: no rule kind the guide-off proof lacks%s" name
               mname
               (if extra = [] then "" else ": " ^ String.concat "," extra))
            (extra = []);
          (match Search.stats_guide r.stats with
          | None ->
              check (Printf.sprintf "D-0303 %s %s: the guide is built" name mname) false
          | Some g ->
              check
                (Printf.sprintf
                   "D-0303 %s %s: the incumbent chose values (%d, %d prefixes)" name mname
                   (Baguette_core.Guide.n_phase_used g)
                   (Baguette_core.Guide.n_nb g))
                (Baguette_core.Guide.n_phase_used g + Baguette_core.Guide.n_nb g > 0);
              if m <> Baguette_core.Guide.Phase && name = "knap" then
                check
                  (Printf.sprintf
                     "D-0303 %s lns: neighbourhoods started (%d) and ended (%d)" name
                     (Baguette_core.Guide.n_nb g)
                     (Baguette_core.Guide.n_improved g
                     + Baguette_core.Guide.n_exhausted g
                     + Baguette_core.Guide.n_budget g))
                  (Baguette_core.Guide.n_nb g > 0
                  && Baguette_core.Guide.n_improved g
                     + Baguette_core.Guide.n_exhausted g
                     + Baguette_core.Guide.n_budget g
                     > 0));
          (* The stopped run: the stop fires half-way through the guide-off run's nodes,
             past the first incumbent on both models. *)
          let asks = ref 0 and at = Stdlib.max 2 (off.stats.Search.nodes / 2) in
          let stopped =
            solve_with dir (tag ^ "_stop") src
              {
                (free m) with
                Search.stop =
                  (fun () ->
                    incr asks;
                    !asks > at);
                Search.stop_poll_runs = 0;
              }
          in
          check
            (Printf.sprintf "D-0303 %s %s stopped: %s, %s" name mname stopped.answer
               stopped.verdict)
            (String.length stopped.answer >= 7
            && String.sub stopped.answer 0 7 = "STOPPED"
            && contains stopped.verdict "VERIFIED"))
        [
          ("phase", Baguette_core.Guide.Phase);
          ("lns", Baguette_core.Guide.Lns);
          ("lns2", Baguette_core.Guide.Lns2);
          ("lns3", Baguette_core.Guide.Lns3);
          ("lns2r", Baguette_core.Guide.Lns2);
          ("lns3r", Baguette_core.Guide.Lns3);
        ])
    [ ("knap", knap_src, "OPT 17"); ("assign", assign_src, "OPT 11") ];
  Baguette_core.Guide.replace := saved_replace;
  (* Neighbourhoods of every size from one conflict up, on three models, under lns: each
     run answers as the guide off does and verifies. (The stale pick of D-0303 section 4
     does not occur on models this small; [test_guide_stale_pick] drives it by hand.) *)
  List.iter
    (fun u ->
      Baguette_core.Guide.unit := u;
      List.iter
        (fun (name, src) ->
          let off =
            solve_with dir
              (Printf.sprintf "%s_u%d_off" name u)
              src
              (free Baguette_core.Guide.Off)
          in
          List.iter
            (fun (mname, m) ->
              Baguette_core.Guide.replace := replaced mname;
              let r =
                solve_with dir (Printf.sprintf "%s_u%d_%s" name u mname) src (free m)
              in
              Baguette_core.Guide.replace := saved_replace;
              check
                (Printf.sprintf "D-0303 %s %s unit %d: %s as off, %s" name mname u
                   r.answer r.verdict)
                (r.answer = off.answer && contains r.verdict "VERIFIED" && r.live = 0))
            [
              ("lns", Baguette_core.Guide.Lns);
              ("lns2", Baguette_core.Guide.Lns2);
              ("lns3", Baguette_core.Guide.Lns3);
              ("lns2r", Baguette_core.Guide.Lns2);
              ("lns3r", Baguette_core.Guide.Lns3);
            ])
        [ ("knap", knap_src); ("assign", assign_src); ("queens6opt", queens ~opt:true 6) ])
    [ 1; 3; 5 ];
  Baguette_core.Guide.unit := saved_unit;
  (* The hand-written pair. *)
  let opb = Filename.concat dir "lns.opb" in
  let oc = open_out opb in
  output_string oc lns_opb;
  close_out oc;
  let verify name pbp_text =
    let pbp = Filename.concat dir (name ^ ".pbp") in
    let oc = open_out pbp in
    output_string oc pbp_text;
    close_out oc;
    match Baguette_proof.Checker.find () with
    | None -> "NO CHECKER"
    | Some vp ->
        let log = pbp ^ ".log" in
        ignore
          (Sys.command
             (Printf.sprintf "%s %s %s > %s 2>&1" (Filename.quote vp) (Filename.quote opb)
                (Filename.quote pbp) (Filename.quote log)));
        read_file log
  in
  let honest = verify "lns" (lns_pbp ~extra:[] ~honest_tail:true) in
  check "D-0303 section 2: abandoned neighbourhood, later conclusion: VERIFIED BOUNDS 3"
    (contains honest "VERIFIED BOUNDS 3 <= obj <= 3");
  List.iter
    (fun (name, extra, tail, line) ->
      let out = verify name (lns_pbp ~extra ~honest_tail:tail) in
      check
        (Printf.sprintf "D-0303 section 2: %s is refused as not RUP at line %d" name line)
        ((not (contains out "VERIFIED"))
        && contains out rup_wording
        && contains out (Printf.sprintf "%s.pbp:%d" name line)))
    [
      ("claim_exhausted", [ "@bad rup +1 ~x1 >= 1 ;" ], true, 6);
      ("decision_as_fact", [ "@bad rup +1 x1 >= 1 ;" ], true, 6);
      ("conclude_at_abandon", [], false, 6);
    ]

let () =
  print_endline "";
  test_guide_stale_pick ();
  test_guide_lns3_windows ();
  test_guide_replace ();
  test_opt_guide ();
  test_probe ();
  test_probe_budget ();
  test_probe_yield ();
  test_cdcl_loop ();
  test_trail_save ();
  test_pb_row_jump ();
  test_pb_row_jump_ladder ();
  test_clause_lbd ();
  test_learned_kinds ();
  test_level_set ();
  test_marks_and_unfixed ();
  test_determinism_with_flags ();
  test_activity_unit ();
  test_scope_switches ();
  test_scope_switches_search ();
  test_target_phase ();
  test_target_phase_search ();
  test_replay_queue ();
  test_luby ();
  test_schedules ();
  test_of_string ();
  test_defaults_are_off ();
  test_restarting_search ();
  test_reuse_keeps_levels ();
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "\nsearch-strategy tests passed"

(* ------------------------------------------------ D-0345: the seed (BAGUETTE_SEED)

   Appended after the main block on purpose (test/unit/ is claimed by another session;
   appending a test is the agreed exception), so it runs once that block has passed and
   exits 1 itself on a failure. Two kinds of check. [select]: unset, the earliest of the
   equal candidates wins, as before the seed; under a seed, the one first in the seeded
   order, and a higher score or a smaller domain still wins over that order. The search:
   under seeds 1 and 2 the answers are those of the unset run, every proof VERIFIED, one
   seed twice writes the same proof, and some proof differs from the unset one (the seed
   reaches the search). *)
module Activity_s = Baguette_core.Activity

let test_seed () =
  let saved = !Activity_s.seed in
  let v i = Var.of_int i in
  let store =
    Store.create ~names:[| "p"; "q"; "r"; "s" |]
      ~domains:[| Domain.make 0 1; Domain.make 0 1; Domain.make 0 1; Domain.make 0 1 |]
  in
  let cands = [| v 0; v 1; v 2; v 3 |] in
  Activity_s.seed := None;
  check "D-0345: unset, a tie of score and size goes to the earliest candidate (p)"
    (Var.to_int (Activity_s.select (Activity_s.create 4) store cands) = 0);
  let moved = ref false in
  List.iter
    (fun s ->
      Activity_s.seed := Some s;
      let a = Activity_s.create 4 in
      let rank = Activity_s.permutation s 4 in
      let first = ref 0 in
      Array.iteri (fun i r -> if r < rank.(!first) then first := i) rank;
      let c = Var.to_int (Activity_s.select a store cands) in
      if c <> 0 then moved := true;
      check
        (Printf.sprintf "D-0345: seed %d, the tie goes to the seeded order's first (%d)" s
           c)
        (c = !first);
      Activity_s.bump_lits a store [ Lit.pos (Lit.Ge ("s", 1)) ];
      check
        (Printf.sprintf "D-0345: seed %d, a higher score still wins over the order" s)
        (Var.to_int (Activity_s.select a store cands) = 3))
    [ 1; 2; 3; 4; 5 ];
  check "D-0345: some seed moves the tie away from the earliest candidate" !moved;
  let store2 =
    Store.create ~names:[| "p"; "q"; "r" |]
      ~domains:[| Domain.make 0 3; Domain.make 0 3; Domain.make 0 1 |]
  in
  List.iter
    (fun s ->
      Activity_s.seed := Some s;
      check
        (Printf.sprintf "D-0345: seed %d, the smallest domain still wins over the order" s)
        (Var.to_int (Activity_s.select (Activity_s.create 3) store2 [| v 0; v 1; v 2 |])
        = 2))
    [ 1; 2; 3 ];
  let dir = Filename.temp_file "baguette_seed" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  let saved_unit = !Baguette_core.Guide.unit in
  Baguette_core.Guide.unit := 2;
  let cfg m =
    {
      Search.default_config with
      Search.restarts = Restart.Luby 1;
      Search.phase_saving = true;
      Search.search = m;
    }
  in
  let differs = ref false in
  List.iter
    (fun (name, src, mode) ->
      Activity_s.seed := None;
      let base = solve_with dir (name ^ "_unset") src (cfg mode) in
      check
        (Printf.sprintf "D-0345 %s unset: %s, %s" name base.answer base.verdict)
        (contains base.verdict "VERIFIED");
      List.iter
        (fun s ->
          Activity_s.seed := Some s;
          let r = solve_with dir (Printf.sprintf "%s_s%d" name s) src (cfg mode) in
          let r2 = solve_with dir (Printf.sprintf "%s_s%db" name s) src (cfg mode) in
          if r.proof <> base.proof then differs := true;
          check
            (Printf.sprintf "D-0345 %s seed %d: the unset run's answer (%s), %s" name s
               r.answer r.verdict)
            (r.answer = base.answer && contains r.verdict "VERIFIED" && r.live = 0);
          check
            (Printf.sprintf "D-0345 %s seed %d: one seed twice, the same proof" name s)
            (r.proof = r2.proof))
        [ 1; 2 ])
    [
      ("pigeons", pigeons, Search.Activity_order);
      ("queens8", queens 8, Search.Alternate);
      ("knap", knap_src, Search.Alternate);
      ("assign", assign_src, Search.Activity_order);
    ];
  check "D-0345: some seeded proof differs from the unset one" !differs;
  Baguette_core.Guide.unit := saved_unit;
  Activity_s.seed := saved

let () =
  test_seed ();
  if !failures > 0 then (
    Printf.printf "\n%d failure(s)\n" !failures;
    exit 1)
  else print_endline "\nseed tests passed"
