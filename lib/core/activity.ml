(* activity.ml: the ACTIVITY heuristic over integer variables -- conflict-driven variable
   selection in the VSIDS family. Built by M10-search-strategy-T3 (the activity heuristic
   behind a flag) under docs/DECISIONS.md D-0137 section 4. D-0137 put restarts, phase
   saving and this heuristic behind flags, none of them adding a rule to the proof.

   Consistency level: none -- this is not a propagator. Governing records: D-0137 section
   4 (what is scored, what is bumped, the decay, the tie-break), section 1.1 (the trail
   reuse rule of partial restarts, which keeps a level while its decision variable scores
   strictly above the best variable unfixed at the conflict, and reads that best score
   from [best_score]); docs/SPEC.md 3.4 (opt-in: `--search activity` / `--search
   alternate`).

   ---------------------------------------------------------------------------
   What is scored, and why the variable and not the literal
   ---------------------------------------------------------------------------

   One float per store VARIABLE (Boolean or integer). A decision in this solver picks a
   variable, then a value, and the order literal follows from the pair (lib/core/search.ml,
   [type decision]); scoring literals would score something the search never chooses
   directly. Chuffed scores the Boolean variables of its order encoding, which is the
   other reading and is recorded in D-0137 as the alternative.

   ---------------------------------------------------------------------------
   Bump, decay, select
   ---------------------------------------------------------------------------

   - BUMP ([bump_lits]): every variable named by the learned 1UIP clause, after
     minimisation, gets the current increment -- Chaff's VSIDS (Moskewicz et al., DAC
     2001). BAGUETTE_BUMP=cut hands it the clause as cut, before minimisation
     ([Learn.bump_lits], D-0354: on road-cons the minimised clause credits too few
     variables, but on the held-out set the cut clause gives worse incumbents, so the
     default stays the minimised clause). A conflict that learned nothing bumps the variables of its own reason facts
     instead ([bump_facts]), dom/wdeg's signal in its simplest form (Boussemart et al.,
     ECAI 2004), so a run with learning off still moves the scores.
   - DECAY ([decay]): after every conflict the increment grows by 1/[decay_factor]
     (EVSIDS, Een and Sorensson, SAT 2003), which ages every older bump at once; when a
     score passes [rescale_at] every score and the increment are divided by it. Division
     by one positive constant is monotone under IEEE rounding, so a rescale never
     reverses a comparison [select] makes; it can only merge two scores that were within
     rounding of each other, or round a tiny one to 0.
   - SELECT ([select]): the candidate with the highest score; ties broken by SPEC 3.4's
     first-fail rule (smallest live domain, then the earliest candidate). At the start of
     a solve every score is 0, so the activity order's first decisions ARE the default
     order's, and the two part company only as conflicts accumulate.

   The scan in [select] is linear in the candidates, as [Search.unfixed] already is per
   node. A binary heap keyed on the score is the optimisation if a profile ever shows
   the scan; it would have to be told about every fix and unfix, which the store does
   not report, and that is why it is not here. The file-by-file review of the learning
   modules (M16-file-review-T3, D-0191) measured it:
   under `--search activity` it is 0.2 % of the median lane instance's samples and 13 %
   of 2011_roster's, whose thousands of candidates are tied at score 0 for most of the
   run, so every one is also asked its [Domain.size]. The heap is the lever there and it
   needs the store's events, so it stays a proposal (D-0191 section 5).

   ---------------------------------------------------------------------------
   Determinism
   ---------------------------------------------------------------------------

   Floats, but no hashing and no clock: the same conflicts bump the same variables in the
   same order, every operation is IEEE-deterministic on one machine, and two runs of one
   binary make the same decisions (scripts/check_determinism.sh).

   ---------------------------------------------------------------------------
   The seed (BAGUETTE_SEED=<int>, D-0345): a neutral perturbation of the trajectory
   ---------------------------------------------------------------------------

   Unset, the default, is everything above, byte for byte: [rank] is [None] and [select]
   takes the code path it took before the seed existed. Set to an integer, it changes two
   things and nothing else:
   - here, the LAST tie-break of [select]: among candidates of equal score AND equal live
     domain size, the one with the smallest [rank], where [rank] is a random permutation
     of the store variables drawn once, at [create], from the seed (Fisher-Yates over
     OCaml's [Random.State], so one seed gives one permutation on every machine), instead
     of the earliest candidate;
   - in lib/core/guide.ml, the LNS generator, which draws from the seed as well as from
     its constant [Guide.seed].
   Why it is neutral: it only reorders choices the heuristic itself ranks as equal (same
   score, same first-fail size), and draws other neighbourhoods of the same size and
   kind. Propagation, learning, the scores, the restarts and the value choice are
   untouched, and a decision is never a proof fact (lib/core/search.ml's header), so
   every proof keeps its shape and verifies. What it is for: the search is deterministic,
   so re-running the default measures only the noise of timing; a seed changes the
   trajectory without changing the solver, and the spread of the answers over a few
   seeds is the noise floor a change of the search must clear (D-0345). It is a
   measurement switch, not a tuning knob: no seed is better than another by design.
   Anything else than an integer FAILS (exit 2), as the other knobs do, and it is read
   once, when the program starts. *)

module Lit = Baguette_proof.Lit

let decay_factor = 0.95
let rescale_at = 1e100

(* ---------------------------------------------------------------------------
   The scope switch (M19-config-T14, D-0309): BAGUETTE_ACTIVITY_VARS=all|search
   ---------------------------------------------------------------------------

   [all], the default, is the text above: [select] ranks every candidate. Under [search]
   it ranks only the candidates the model's search annotation names, while one of them
   is unfixed, and every candidate once none is (or when the model has no annotation).
   Bumps and decay are unchanged and still score every variable, so the scores of the
   others are ready when the scope runs out. It is a measurement switch for the question
   "does the activity order lose because it branches on introduced variables", OFF by
   default; a decision is still a variable and a value, so the proof does not see it.
   Anything else than the two settings FAILS (exit 2), as the other knobs do. *)
type vars = All_vars | Search_vars

let vars_of_string = function
  | "all" -> Some All_vars
  | "search" -> Some Search_vars
  | _ -> None

let vars_of_env () =
  match Sys.getenv_opt "BAGUETTE_ACTIVITY_VARS" with
  | None -> All_vars
  | Some v -> (
      match vars_of_string v with
      | Some m -> m
      | None ->
          prerr_endline
            (Printf.sprintf
               "baguette: BAGUETTE_ACTIVITY_VARS=%S is not a setting. Use all or search."
               v);
          exit 2)

(* The seed, read once at start-up; [None] (unset) is the default and today's order. A
   reference so that test/unit/test_search_strategy.ml can solve under two seeds in one
   process; nothing in lib/ or bin/ sets it. lib/core/guide.ml reads it too. *)
let seed_of_env () =
  match Sys.getenv_opt "BAGUETTE_SEED" with
  | None -> None
  | Some v -> (
      match int_of_string_opt (String.trim v) with
      | Some s -> Some s
      | None ->
          prerr_endline
            (Printf.sprintf "baguette: BAGUETTE_SEED=%S is not a setting. Use an integer."
               v);
          exit 2)

let seed : int option ref = ref (seed_of_env ())

(* A random permutation of [0, n), drawn from [s] alone (Fisher-Yates). *)
let permutation s n =
  let rng = Random.State.make [| s |] in
  let p = Array.init n (fun i -> i) in
  for i = n - 1 downto 1 do
    let j = Random.State.int rng (i + 1) in
    let x = p.(i) in
    p.(i) <- p.(j);
    p.(j) <- x
  done;
  p

type t = {
  score : float array;
  mutable inc : float;
  mutable n_bumps : int; (* variable bumps over the run: read by --stats *)
  mutable n_rescales : int;
  vars : vars;
  mutable scope : Bytes.t option;
      (* [Some m] once [set_search_vars] has run with a non-empty list: m.[i] = '\001'
         iff variable i is named by the annotation. [select] restricts itself to it under
         [Search_vars] only; under [All_vars] it is read by the diagnosis alone *)
  rank : int array option;
      (* [Some r] under a seed: r.(i) is variable i's place in the seeded order that breaks
         a tie of score and size; [None] unset, the earliest candidate wins (D-0345) *)
}

let create ?(vars = All_vars) n_vars =
  {
    score = Array.make n_vars 0.0;
    inc = 1.0;
    n_bumps = 0;
    n_rescales = 0;
    vars;
    scope = None;
    rank = Option.map (fun s -> permutation s n_vars) !seed;
  }

(* The annotation's variables, as store indices. *)
let set_search_vars t (vs : int list) =
  match vs with
  | [] -> ()
  | _ ->
      let m = Bytes.make (Array.length t.score) '\000' in
      List.iter (fun i -> if i >= 0 && i < Bytes.length m then Bytes.set m i '\001') vs;
      t.scope <- Some m

(* The diagnosis (BAGUETTE_DIAG=1, D-0309): of the activity order's decisions on a model
   with an annotation, how many chose a variable the annotation names, and how many were
   taken while one of them was still a candidate. One `diag: activity` line at exit. *)
let d_selects = ref 0
let d_annotated = ref 0
let d_live = ref 0
let diag_on = Sys.getenv_opt "BAGUETTE_DIAG" = Some "1"

let () =
  if diag_on then
    at_exit (fun () ->
        if !d_selects > 0 then
          Printf.eprintf "diag: activity selects=%d annotated=%d annotation_live=%d\n"
            !d_selects !d_annotated !d_live)

let score t v = t.score.(Var.to_int v)

let rescale t =
  Array.iteri (fun i s -> t.score.(i) <- s /. rescale_at) t.score;
  t.inc <- t.inc /. rescale_at;
  t.n_rescales <- t.n_rescales + 1

let bump_index t i =
  if i >= 0 && i < Array.length t.score then (
    t.score.(i) <- t.score.(i) +. t.inc;
    t.n_bumps <- t.n_bumps + 1;
    if t.score.(i) > rescale_at then rescale t)

(* The variable an order literal is about, if the store knows it. A [Bit] literal never
   reaches here (lib/proof/lit.ml: nothing in core builds one), and a name the store does
   not know is skipped rather than guessed. *)
let var_of_lit store (l : Lit.t) =
  match l.Lit.v with
  | Lit.Ge (x, _) | Lit.Eq (x, _) | Lit.Bit (x, _) -> Store.var_named store x

(* Bump each variable ONCE per clause, however many of its literals the clause carries
   (minimisation leaves at most one per direction, so a variable can appear twice). *)
let bump_lits t store (lits : Lit.t list) =
  let seen = Hashtbl.create 8 in
  List.iter
    (fun l ->
      match var_of_lit store l with
      | Some v ->
          let i = Var.to_int v in
          if not (Hashtbl.mem seen i) then (
            Hashtbl.replace seen i ();
            bump_index t i)
      | None -> ())
    lits

let bump_facts t store (facts : Reason.fact list) =
  let seen = Hashtbl.create 8 in
  List.iter
    (fun f ->
      let name = Reason.fact_owner f in
      match Store.var_named store name with
      | Some v ->
          let i = Var.to_int v in
          if not (Hashtbl.mem seen i) then (
            Hashtbl.replace seen i ();
            bump_index t i)
      | None -> ())
    facts

let decay t =
  t.inc <- t.inc /. decay_factor;
  if t.inc > rescale_at then rescale t

(* The candidate with the highest score, ties to the smallest live domain, then to the
   earliest, or under a seed to the smallest [rank] (D-0345). [cands] is non-empty
   (Search's contract for an order). The unseeded loop is the one before the seed. *)
let select_seeded t rank store (cands : Var.t array) =
  let best = ref cands.(0) in
  let bs = ref (score t cands.(0)) in
  let bsize = ref (Domain.size (Store.get store cands.(0))) in
  for i = 1 to Array.length cands - 1 do
    let v = cands.(i) in
    let s = score t v in
    if s > !bs then (
      best := v;
      bs := s;
      bsize := Domain.size (Store.get store v))
    else if s = !bs then
      let size = Domain.size (Store.get store v) in
      if size < !bsize || (size = !bsize && rank.(Var.to_int v) < rank.(Var.to_int !best))
      then (
        best := v;
        bsize := size)
  done;
  !best

let select_all t store (cands : Var.t array) =
  match t.rank with
  | Some rank -> select_seeded t rank store cands
  | None ->
      let best = ref cands.(0) in
      let bs = ref (score t cands.(0)) in
      let bsize = ref (Domain.size (Store.get store cands.(0))) in
      for i = 1 to Array.length cands - 1 do
        let v = cands.(i) in
        let s = score t v in
        if s > !bs then (
          best := v;
          bs := s;
          bsize := Domain.size (Store.get store v))
        else if s = !bs then
          let size = Domain.size (Store.get store v) in
          if size < !bsize then (
            best := v;
            bsize := size)
      done;
      !best

(* [select_all] over the candidates the annotation names, under [Search_vars] and while
   one of them is a candidate (D-0309); over all of them otherwise, which is the default. *)
let select t store (cands : Var.t array) =
  match t.scope with
  | None -> select_all t store cands
  | Some _ when t.vars = All_vars && not diag_on -> select_all t store cands
  | Some m ->
      let inside v =
        let i = Var.to_int v in
        i >= 0 && i < Bytes.length m && Bytes.get m i = '\001'
      in
      let chosen =
        match t.vars with
        | All_vars -> select_all t store cands
        | Search_vars -> (
            match Array.of_seq (Seq.filter inside (Array.to_seq cands)) with
            | [||] -> select_all t store cands
            | sub -> select_all t store sub)
      in
      if diag_on then (
        incr d_selects;
        if inside chosen then (
          incr d_annotated;
          incr d_live)
        else if Array.exists inside cands then incr d_live);
      chosen

(* [select t store (Store.unfixed_vars store)], without the array (D-0376): the unfixed
   variables read off the store's unfixed set in index order ([Store.next_unfixed]), which
   is the order of that array, through the same comparisons as [select_all] and
   [select_seeded] (the strict [>] on the score, then the strict [<] on the size, and under
   a seed the [rank]), so the same variable wins. The annotation-restricted and diagnosed
   forms of [select] build the array and call it. The array cost an allocation of every
   unfixed variable at every node (a major-heap block past 256 of them) and the scan that
   filled it. The store has at least one unfixed variable (the caller's contract). *)
let select_unfixed t store =
  match t.scope with
  | Some _ when not (t.vars = All_vars && not diag_on) ->
      select t store (Store.unfixed_vars store)
  | _ ->
      let first = Store.next_unfixed store 0 in
      if first < 0 then invalid_arg "Activity.select_unfixed: no unfixed variable";
      let best = ref first in
      let bs = ref (score t first) in
      let bsize = ref (Domain.size (Store.get store first)) in
      let i = ref (Store.next_unfixed store (first + 1)) in
      (match t.rank with
      | None ->
          while !i >= 0 do
            let v = !i in
            let s = score t v in
            (if s > !bs then (
               best := v;
               bs := s;
               bsize := Domain.size (Store.get store v))
             else if s = !bs then
               let size = Domain.size (Store.get store v) in
               if size < !bsize then (
                 best := v;
                 bsize := size));
            i := Store.next_unfixed store (v + 1)
          done
      | Some rank ->
          while !i >= 0 do
            let v = !i in
            let s = score t v in
            (if s > !bs then (
               best := v;
               bs := s;
               bsize := Domain.size (Store.get store v))
             else if s = !bs then
               let size = Domain.size (Store.get store v) in
               if
                 size < !bsize
                 || (size = !bsize && rank.(Var.to_int v) < rank.(Var.to_int !best))
               then (
                 best := v;
                 bsize := size));
            i := Store.next_unfixed store (v + 1)
          done);
      !best

(* The highest score among [cands], for the trail-reuse rule (D-0137 section 1.1);
   [neg_infinity] when there is none. *)
let best_score t (cands : Var.t array) =
  Array.fold_left (fun acc v -> Float.max acc (score t v)) Float.neg_infinity cands

let n_bumps t = t.n_bumps
let n_rescales t = t.n_rescales
