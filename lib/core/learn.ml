(* learn.ml: from one conflict to one learned clause. [at_conflict] runs the 1UIP walk of
   lib/core/analysis.ml, minimises the clause it cuts over order literals, and computes
   the decision levels the conflict rests on; [introduce] puts the clause on the page as a
   `rup` at level 0; [supports] and [support_check] verify that every line the `rup`
   rests on is still live. Task M2-L3 built it.

   Two search loops consume it. The default depth-first search ([Search.dfs]) writes a
   branch nogood and uses [l_levels] to skip siblings the nogood already refutes (the
   second section below). The CDCL loop ([Search.cdcl], enabled by --cdcl or
   BAGUETTE_CDCL=1, off by default) backjumps instead to the learned clause's asserting
   level, read off [l_levelled], where the clause propagates and no branch nogood is
   written (D-0219); --chrono N makes it backtrack chronologically when that jump would
   be long (D-0224).

   Consistency level: none -- this is not a propagator. Governing records:
   docs/DECISIONS.md D-0044, which decided that the learned object is a PB inequality
   with the clause as its degree-1 case, and its 2026-09-18 amendment, which raised the
   fork discussed below; D-0045's addendum, which found that a learned constraint is
   tagged with the writer's current level and so must be introduced at level 0 to
   survive the backjump (the proof-side lifetime); D-0018 point 4, which requires the
   nogood to be written before its level is wiped (the ordering); and
   docs/INVARIANTS.md I-S4, a trace line citing a hole is supported only while the hole's
   own line is live (the debt this module discharges, see the last section but one).

   The module assembles parts three earlier tasks built and adds nothing to the proof
   vocabulary: [Analysis] (M2-L2, the implication graph and the cut as data) supplies the
   cut, [Learned] (M2-L1, the learned-constraint type and its proof-side introduction and
   deletion) supplies the constraint and its level-0 introduction, [Justify.with_level]
   (M2-L1) supplies the bracket that sets the writer's level, and [Search] does the
   branching. What is new here is the minimisation, the dependency set the backjump
   rests on, and the I-S4 support check.

   ---------------------------------------------------------------------------
   The learned clause propagates, and the fork that once said otherwise
   ---------------------------------------------------------------------------

   The learned clause is sound, on the page at level 0, deleted by the retention policy
   when it is evicted, and propagating: lib/core/prop/clause.ml propagates it once
   [Search.register_learned] registers it (M2-L12), and lib/core/prop/pb.ml propagates a
   learned PB row over the order literals it names (M2-L13). What it does NOT do is drive
   the default search's backjump; see the next section, which is the part a reader will
   otherwise assume is the 1UIP cut's job.

   Why a learned constraint needs a consumer at all is the LOOP argument. A 1UIP
   *asserting* backjump undoes to the backjump level, where the clause is unit, and the
   search resumes only because something propagates that unit. Without a propagator the
   resume re-reaches the same fixpoint, re-takes the same decision and re-derives the
   same conflict: an outright loop, not a slow search.

   The history, because [l_converts] still carries it. D-0044's amendment noted that
   [Learned.to_linear_row] returns [None] on a threshold strictly inside an integer
   variable's ladder, which is exactly what a 1UIP cut over integer variables produces,
   and it made whoever assembles the cut choose between

     (i)  restricting the cut to the shapes that convert, or
     (ii) accepting a proof-only learned constraint.

   M2-L3 took (ii), and not for convenience: (i) would have silently restricted learning
   to Boolean models, so [l_converts] recorded per learned clause whether the cut
   converts, and M2-L4 had that number when it wrote the retention policy. M2-L12 then
   gave the clause a propagator, and M2-L13 removed the fork itself: D-0054 found that a
   proof line and a propagation explanation are different objects, that [to_linear_row]
   is a PROOF-side test, and that pb.ml propagates the learned row whether or not it
   converts. So (i) no longer means "restrict the cut" and (ii) no longer means
   "proof-only"; what survives of the fork is the measurement [l_converts] takes.

   ---------------------------------------------------------------------------
   The default backjump rests on the DECISION CLOSURE, not on the 1UIP cut
   ---------------------------------------------------------------------------

   In the default search it is tempting to backjump to [Analysis.backjump_level] of the
   1UIP cut and skip every branch between there and the conflict. That is right in the
   CDCL loop and WRONG in [Search.dfs], and the difference is worth stating because the
   cut offers the field:

     - a 1UIP cut carries exactly one conflict-level literal and its other literals sit at
       levels <= B. After undoing to B the clause is unit, which is a statement about what
       still HOLDS. It licenses the asserting backjump *provided the search re-enters
       level B and lets the clause propagate there*, which is what [Search.cdcl] does and
       what [Search.dfs], which re-enters through a branch nogood, does not.
     - the levels a 1UIP cut names are NOT a dependency set. A node at level j that is not
       a root rests on further facts, at levels the cut never names, because
       [Analysis.analyse] under its default scope ([At_conflict_level]) resolves the
       conflict level only. Skipping a branch on that basis would skip a subtree nothing
       had refuted, and the search would answer UNSAT on a satisfiable model.

   So the backjump of [Search.dfs] is conflict-directed backjumping over the FULL decision
   closure: [Analysis.analyse ~scope:Everywhere ~criterion:decision_closure] resolves
   every non-root node away at every level, so its cut is over decisions, declared bounds
   and factless prunings alone, and the decision levels it names really are the levels the
   conflict rests on ([Analysis.decision_levels] states that argument at the point it is
   read). [levels] below is that set, computed by [Analysis.dependency_levels], the same
   walk over memoised citations instead of over facts rebuilt at every conflict (M7-T27
   (a3), D-0124's second addendum); the walk over facts stays as its reference.

   What the search then does with it is one rule, and it is sound by a one-line argument
   rather than by CDCL's progress argument:

       a branch nogood is a clause every literal of which is FALSE under the decisions in
       force. If it names no literal of level [lvl], it is already false under the
       decisions ABOVE [lvl] -- so it refutes the sibling branch too, which differs from
       this one only at [lvl], and the sibling need not be explored.

   Nothing is skipped that a valid clause does not already refute, so there is no
   completeness obligation to discharge and no resume loop to bound.

   The closure stays right, and not merely safe, when the learned row propagates (D-0056,
   task M2-L15). The nogood is a clause over DECISIONS, and a PB row's levels answer a
   question about falsification, not about dependence: the second bullet above,
   generalised one step. M2-L15 re-asked it once M2-L13 gave the learned PB row a
   runtime propagator, which made the premise of lib/core/pb_analysis.ml's closing note
   true and its question live. Measured over the 44 models: the two sets differ on 77 of
   103 conflicts and on 76 of those the PB set is a strict SUBSET, so the PB rule would
   jump too high, not too low. [Search]'s [config.backjump_on_pb] takes it and veripb
   rejects the nogood; see lib/core/search.ml's [pb_level_verdict].

   What M2-L13 did change is [Analysis.analyse ~scope:Everywhere]'s own answer: a learned
   PB instance's pruning is a trail entry with reason facts, so the walk resolves through
   it and [l_levels] already accounts for the row's antecedents. The calculation was
   redone by the walk.

   ---------------------------------------------------------------------------
   Semantic minimisation over order literals
   ---------------------------------------------------------------------------

   The ladder makes [x >= 5] entail [x >= 4]. In a clause -- which is what a nogood is --
   that shows up as a pair of literals over one variable in one direction, one of which
   is redundant, and dropping the redundant one strictly STRENGTHENS the clause. Which
   one is redundant is decided by the fact each literal negates:

     - the cut holds the facts [x >= 4] and [x >= 5]; their conjunction is [x >= 5], so
       the clause is [~[x >= 5]] and [~[x >= 4]] is dropped -- among NEGATIVE literals
       over one variable, keep the LARGEST threshold;
     - dually the facts [x <= 3] and [x <= 1] conjoin to [x <= 1], whose negation is
       [x >= 2] -- among POSITIVE literals over one variable, keep the SMALLEST threshold.

   [Weakest] is the same reduction with both comparisons flipped, and it is not a second
   policy anyone should want: it keeps the literal whose fact is implied by the one it
   drops, so the clause claims strictly more than the cut supports and the checker
   rejects it. It exists so that a test can perform exactly that break and watch the
   rejection, which is M2-L3's test (a2) -- see test/unit/test_learn.ml.

   A direct-encoding ([Lit.Eq]) literal, [x = v], has no ladder to read, because no
   [x = v] entails another (the order encoding, not the direct one, is what disequality
   and all_different reason over: D-0019, D-0040). It is never merged with anything,
   including another [Eq] literal on the same variable.

   [Analysis.add_node] already keeps the stronger of two facts about one slot, so a cut
   coming out of [Analysis] is already reduced and [minimise] is a no-op on it. The
   reduction is NOT idle: the branch nogood is built from the DECISION stack, and
   first-fail/indomain_min branches the same variable in the same direction at several
   levels along one path ([x >= 1] at one level, [x >= 2] at the next), so the nogood
   really does carry redundant thresholds and really is shortened here. That is where the
   break bites, and it bites on a shipped model rather than on a scene built for it.

   On the 1UIP cut itself this reduction removes nothing, as measured by M19-config-T6
   (D-0241): 0 literals of 135 million, over 230 Challenge instances at 20 000 nodes.
   What does shorten a learned clause is the other two kinds, which
   [Analysis.minimise_cut] removes before this reduction runs: literals FALSE AT THE ROOT
   (7 % of them) and literals the kept ones re-derive through the implication graph,
   MiniSat's recursive minimisation (17 % more). BAGUETTE_MINIMISE selects them (default
   rec since D-0349); the soundness argument is the header of [Analysis.minimise_cut]'s section.
   Which literals the conflict then BUMPS in the activity heuristic, the learned clause's or
   the cut's before the rules, is BAGUETTE_BUMP ([bump_set] below, D-0354): the rules
   shorten road_16's learned clauses by 70 %, and the variables they drop are no
   longer credited to the conflict unless [cut] is set.

   ---------------------------------------------------------------------------
   I-S4, discharged -- and what it turns out to be about
   ---------------------------------------------------------------------------

   I-S4 says a line citing a hole is supported only while the hole's own line is live, and
   docs/INVARIANTS.md records that it holds "by the level discipline rather than by a
   check", with the explicit note that the argument does not cover a learned clause citing
   across levels. This module produces exactly such a clause, so the check is owed here.

   It splits in two, because the two halves are not equally applicable:

     - LIVE AT DERIVATION. The learned clause is a [rup]: the checker verifies it against
       the database as it stands when it reads the line. Every hole line the cut folded in
       ([Analysis.folds]) must therefore be on the page at that moment. This is a real
       obligation, it is what forces the derivation to precede the wipe that retires its
       level ([Writer.wipe_level], explicit deletions standing in for the level wipe
       VeriPB 3.0 does not have, D-0024), and [support_check] below measures it rather
       than arguing it. It is the half test (b) breaks.
     - OUTLIVES. [Trace.i_s4_verdict]'s second half -- the cited line's level must be at
       or below the citing line's -- is the *proxy* the level discipline provides for
       "the cited line is still there when the citing line is used again". It does not
       apply to this clause, and saying why is the discharge rather than a waiver: a
       [rup] names no id. There is nothing for a deletion to dangle. A [pol] citing a
       hole line across levels WOULD be a violation, and the reduction steps of PB
       conflict analysis (M2-L6) are the first thing that could write one --
       [crossings] below reports the crossings as data so that the day a [pol] replaces
       this [rup], the numbers are already there.

   So [support_check] returns the liveness verdicts and [crossings] the level crossings,
   and the caller gates on the first and records the second.

   ---------------------------------------------------------------------------
   Determinism (M2-L3's test (f))
   ---------------------------------------------------------------------------

   No [Hashtbl] is iterated here and every list is built in a fixed order: [minimise]
   folds left and preserves first-appearance order, [levels] comes out of
   [Analysis.decision_levels] which sorts, and the nogood is ordered by descending level
   to match [Search]'s own decision stack. The tables below are looked up, never
   iterated. A learned database iterated in hash order is the specific way learning
   breaks `scripts/check_determinism.sh`; this module keeps no database, and the one that
   does, lib/core/retention.ml (M2-L4), inherits this obligation. *)

module Lit = Baguette_proof.Lit
module Writer = Baguette_proof.Writer
module Encoding = Baguette_proof.Encoding

(* ------------------------------------------------------- semantic minimisation *)

(* [Strongest] is the reduction. [Weakest] is the break; see the header. *)
type policy = Strongest | Weakest

(* The slot two literals must share before either can subsume the other: one variable,
   one direction of the ladder. An [Eq] literal gets no slot -- [None] means "never
   merged", which is the honest answer for the direct encoding. *)
let slot (l : Lit.t) =
  match l.Lit.v with
  | Lit.Ge (x, _) -> Some (x, l.Lit.positive)
  | Lit.Eq _ | Lit.Bit _ -> None

let threshold (l : Lit.t) = Lit.value l.Lit.v

(* Of two clause literals in one slot, the one to keep. See the header for the two
   directions and why [Weakest] is unsound on purpose. *)
let keep policy a b =
  let va = threshold a and vb = threshold b in
  let bigger = if va >= vb then a else b in
  let smaller = if va <= vb then a else b in
  match (policy, a.Lit.positive) with
  | Strongest, false -> bigger
  | Strongest, true -> smaller
  | Weakest, false -> smaller
  | Weakest, true -> bigger

(* The reduction over a clause carrying one payload per literal -- a decision level for a
   branch nogood, [()] for a bare clause. First-appearance order is preserved, and when
   two literals merge the payload of the SURVIVOR is kept: for a nogood that is the level
   whose decision the surviving literal actually negates, which is what [Search] then
   reads to decide whether a branch can be skipped.

   The work is linear in the clause: one cell per slot, found through a table keyed by
   the slot, and the cells kept in first-appearance order. [minimise_with_reference] is
   the quadratic fold this replaced, kept as the specification test/unit/test_learn.ml
   checks this against, and the output is the same element for element: a slot's cell is
   created where the fold appended the slot's first literal, and every later literal of
   the slot replaces the cell's content exactly when the fold's [List.map] replaced it
   ([keep] does not return [m]). The table is only looked up, never iterated, so no
   output depends on its order.

   Why it matters: the branch nogood is as long as the decision stack (147 on mspsp, 226
   on openshop), once per conflict, and the fold appended with [acc @ [item]] and looked
   each slot up by a [List.map] over the whole accumulator with a POLYMORPHIC
   [slot m = Some s]. Replaced by M11-complexity-T4 (item S5 of D-0140's inventory of
   costs that grow with the run, D-0144).

   The table is created at the clause's length, and a slot hashes its name and adds the
   direction. It used to start at 16 and double, re-hashing every slot at each doubling,
   and [Hashtbl.hash] walked the pair: on 2011_roster, whose learned clauses are nearly
   all of 16 literals or more, this function was 6 % of the run's samples, a third of it
   the doublings (M16-file-review-T3, the file-by-file review of learning, D-0191).
   Neither change alters an answer, because the table is looked up, never iterated. *)
module Slot_tbl = Hashtbl.Make (struct
  type t = string * bool

  let equal (a, p) (b, q) = String.equal a b && Bool.equal p q
  let hash (a, p) = (2 * Hashtbl.hash a) + Bool.to_int p
end)

let minimise_with policy (xs : (Lit.t * 'a) list) : (Lit.t * 'a) list =
  match xs with
  | [] | [ _ ] -> xs
  | _ ->
      let cells = Slot_tbl.create (List.length xs) in
      let rev =
        List.fold_left
          (fun rev ((l, _) as item) ->
            match l.Lit.v with
            | Lit.Eq _ | Lit.Bit _ -> ref item :: rev
            | Lit.Ge (x, _) -> (
                let s = (x, l.Lit.positive) in
                match Slot_tbl.find_opt cells s with
                | Some cell ->
                    let m = fst !cell in
                    if not (Lit.equal (keep policy m l) m) then cell := item;
                    rev
                | None ->
                    let cell = ref item in
                    Slot_tbl.add cells s cell;
                    cell :: rev))
          [] xs
      in
      List.rev_map ( ! ) rev

let minimise_with_reference policy (xs : (Lit.t * 'a) list) : (Lit.t * 'a) list =
  List.fold_left
    (fun acc ((l, _) as item) ->
      match slot l with
      | None -> acc @ [ item ]
      | Some s ->
          let merged = ref false in
          let out =
            List.map
              (fun ((m, _) as other) ->
                if (not !merged) && slot m = Some s then (
                  merged := true;
                  if Lit.equal (keep policy m l) m then other else item)
                else other)
              acc
          in
          if !merged then out else out @ [ item ])
    [] xs

let minimise ?(policy = Strongest) (lits : Lit.t list) : Lit.t list =
  List.map fst (minimise_with policy (List.map (fun l -> (l, ())) lits))

(* ------------------------------------------- clause minimisation (M19-config-T6) *)

(* WHICH of [Analysis.minimise_cut]'s rules run, read once from BAGUETTE_MINIMISE (D-0241,
   which built these rules and kept the default [off] because the score did not move
   beyond the noise): [off] none, [root] the level-0 rule, [rec] the level-0 rule and the
   recursive one with the abstract-level filter, [local] the level-0 rule and the
   recursive one looking one step back only, [rec-nofilter] the recursive one without the
   filter (a measurement arm). Anything else FAILS, the discipline of BAGUETTE_CDCL: a
   run that silently used the default because the spelling was wrong is the trap
   CLAUDE.md records twice. The rules, and why the learned clause stays the `rup` it was,
   are in the header of [Analysis.minimise_cut]'s section. *)
type minimisation =
  | Min_off
  | Min_root
  | Min_rec
  | Min_rec_nofilter
  | Min_local
  | Min_break_unchecked
(* the break: [Analysis.min_config]'s [min_break_unchecked]. Tests only, so no
   spelling of BAGUETTE_MINIMISE selects it. *)

(* [rec] by default since D-0349 (2026-12-11): on fresh seeds, three draws a side, it is 10 %
   faster where both complete in both modes (one-sided 95 % bounds 0.998 and 0.999, a margin
   of a thousandth with proof) with no measurable loss in answers or incumbents (D-0347
   measured 12 % on four other draws a side). [off] (BAGUETTE_MINIMISE=off) is the
   default before it; reverting is this line. *)
let default_minimisation = Min_rec

let minimisation_name = function
  | Min_off -> "off"
  | Min_root -> "root"
  | Min_rec -> "rec"
  | Min_rec_nofilter -> "rec-nofilter"
  | Min_local -> "local"
  | Min_break_unchecked -> "break-unchecked"

let min_config = function
  | Min_off -> Analysis.min_off
  | Min_root -> { Analysis.min_off with Analysis.min_root = true }
  | Min_rec -> { Analysis.min_off with min_root = true; min_recursive = true }
  | Min_rec_nofilter ->
      {
        Analysis.min_off with
        min_root = true;
        min_recursive = true;
        min_level_filter = false;
      }
  | Min_local ->
      { Analysis.min_off with min_root = true; min_recursive = true; min_local = true }
  | Min_break_unchecked -> { Analysis.min_off with min_break_unchecked = true }

let minimisation =
  ref
    (match Sys.getenv_opt "BAGUETTE_MINIMISE" with
    | None | Some "" -> default_minimisation
    | Some ("off" | "0") -> Min_off
    | Some "root" -> Min_root
    | Some ("rec" | "1" | "on") -> Min_rec
    | Some "rec-nofilter" -> Min_rec_nofilter
    | Some "local" -> Min_local
    | Some v ->
        prerr_endline
          (Printf.sprintf
             "baguette: BAGUETTE_MINIMISE=%S is not a setting. Use off, root, local, rec \
              or rec-nofilter."
             v);
        exit 2)

(* WHICH literals a learned clause credits to the activity heuristic ([Activity.bump_lits],
   called by [Search] on [bump_lits] below), read once from BAGUETTE_BUMP (D-0354):
   [learned] the literals of the clause as learned, after the minimisation's rules, which
   is what every learned clause bumped before D-0354; [cut] the literals of the 1UIP cut
   BEFORE those rules (the clause [off] learns from the same conflict), so that the
   minimisation shortens the clause without changing which variables the conflict is
   credited to, as MiniSat and Glucose do (they bump during the 1UIP walk, before the
   clause is minimised). The two settings learn the same clauses; only the scores, and so
   the order of the activity runs, differ. Anything else FAILS, as BAGUETTE_MINIMISE does.

   Why [learned] stays the default (D-0354 section 6). On road-cons [cut] is the whole of
   the loss D-0351 found: on 2014 road_16 without proof [rec] takes 2 033 conflicts and
   196 s, [rec] with [cut] 141 conflicts and 16 s, [off] 102 and 15 s. But on the 400
   held-out instances, four seeded draws a side, [cut]'s incumbents on the unfinished
   optimisations are worse in every one of the 32 cross pairs (share 0.453 without proof,
   0.478 with) at the same time (0.976, 0.990): the minimised clause's narrower bumps
   help improve an incumbent, and road-cons is where the same focus costs. *)
type bump_set = Bump_learned | Bump_cut

let default_bump_set = Bump_learned
let bump_set_name = function Bump_learned -> "learned" | Bump_cut -> "cut"

let bump_set =
  ref
    (match Sys.getenv_opt "BAGUETTE_BUMP" with
    | None | Some "" -> default_bump_set
    | Some "learned" -> Bump_learned
    | Some "cut" -> Bump_cut
    | Some v ->
        prerr_endline
          (Printf.sprintf
             "baguette: BAGUETTE_BUMP=%S is not a setting. Use learned or cut." v);
        exit 2)

(* The measurement BAGUETTE_MINIMISE_STATS=1 prints at exit, on stderr: for every learned
   clause, its width as the 1UIP walk left it, what each rule WOULD remove from it (taken
   on the same cut whatever the setting, so one run measures every arm), what [minimise]
   below removes from it, and its width as learned. Off, none of it is computed. *)
type min_stats = Counters.min_stats = {
  mutable ms_clauses : int;
  mutable ms_lits : int; (* literals of the cut's clause, before any rule *)
  mutable ms_root : int; (* ... false at the root *)
  mutable ms_rec : int; (* ... removed by the recursive rule on top of [root] *)
  mutable ms_rec_nofilter : int; (* ... the same without the abstract-level filter *)
  mutable ms_local : int; (* ... by the one-step (local) rule on top of [root] *)
  mutable ms_dominated : int; (* ... removed by [minimise] (same variable, same side) *)
  mutable ms_learned : int; (* literals of the clauses as learned *)
  ms_hist_before : int array;
  ms_hist_after : int array;
}

(* [2] counts the widths only, without the shadow runs of every rule, so that a timed run
   can carry it: the shadow runs are three extra [Analysis.minimise_cut] per conflict. *)
let min_stats_level =
  match Sys.getenv_opt "BAGUETTE_MINIMISE_STATS" with
  | Some "1" -> 1
  | Some "2" -> 2
  | _ -> 0

let min_stats_on = min_stats_level > 0
let hist_buckets = 66

(* The value lives in [Counters] with the other counters (D-0297). *)
let min_stats = Counters.c.min_stats
let bump_hist h w = h.(min w (hist_buckets - 1)) <- h.(min w (hist_buckets - 1)) + 1

let print_min_stats () =
  let s = min_stats in
  let hist h =
    String.concat ","
      (List.filter_map
         (fun (i, n) -> if n = 0 then None else Some (Printf.sprintf "%d:%d" i n))
         (Array.to_list (Array.mapi (fun i n -> (i, n)) h)))
  in
  Printf.eprintf
    "minimise: setting=%s clauses=%d lits=%d root=%d rec=%d rec_nofilter=%d local=%d \
     dominated=%d learned=%d\n\
     minimise-hist-before: %s\n\
     minimise-hist-after: %s\n\
     %!"
    (minimisation_name !minimisation)
    s.ms_clauses s.ms_lits s.ms_root s.ms_rec s.ms_rec_nofilter s.ms_local s.ms_dominated
    s.ms_learned (hist s.ms_hist_before) (hist s.ms_hist_after)

let () = if min_stats_on then at_exit print_min_stats

(* The diagnosis of D-0283 (M19-config-T12), BAGUETTE_DIAG=1, one line on stderr at exit:
   what the SELECTED rules did to each learned clause (clauses, how many lost at least one
   literal, the cut's literals, those ROOT and RECURSIVE removed) and the CPU seconds spent
   inside [Analysis.minimise_cut] (two [Sys.time] reads per conflict, in every arm alike,
   so the [off] arm measures the clock's own cost). Unlike BAGUETTE_MINIMISE_STATS=1 it runs
   no shadow rule, so the tree and the timing are the setting's own. Unset, the only cost
   is one boolean test per conflict and no byte of any output moves. *)
let diag_on =
  match Sys.getenv_opt "BAGUETTE_DIAG" with Some ("1" | "on") -> true | _ -> false

type min_diag = Counters.min_diag = {
  mutable md_clauses : int;
  mutable md_shortened : int;
  mutable md_lits : int;
  mutable md_root : int;
  mutable md_rec : int;
  mutable md_cpu : float;
  md_lbd_raw : int array;
  md_lbd : int array;
  mutable md_asrt_moved : int;
  mutable md_asrt_drop : int;
}

let min_diag = Counters.c.min_diag

(* M19-config-T15 (D-0292), under BAGUETTE_DIAG=1 only: for each learned clause, the LBD
   and the asserting level (second-highest level, the one [Search.cdcl] jumps to) of the
   clause WITHOUT the selected rules (the 1UIP cut through [minimise_with], what [off]
   learns from this same conflict) against the clause as learned. The LBD itself needs no
   recomputation: [l_lbd] is already read off the minimised clause. *)
let lbd_of (levelled : (Lit.t * 'a) list) =
  List.length (List.sort_uniq Int.compare (List.map snd levelled))

let second_level (levelled : (Lit.t * int) list) =
  snd
    (List.fold_left
       (fun (a, b) (_, l) -> if l > a then (l, a) else if l > b then (a, l) else (a, b))
       (-1, -1) levelled)

let diag_shadow policy raw (levelled : (Lit.t * int) list) =
  let d = min_diag in
  let unmin = minimise_with policy (Analysis.lits_levelled raw) in
  let bump h n =
    let n = if n > 16 then 16 else n in
    h.(n) <- h.(n) + 1
  in
  bump d.md_lbd_raw (lbd_of unmin);
  bump d.md_lbd (lbd_of levelled);
  let s0 = second_level unmin and s1 = second_level levelled in
  if s0 <> s1 then (
    d.md_asrt_moved <- d.md_asrt_moved + 1;
    d.md_asrt_drop <- d.md_asrt_drop + (s0 - s1))

let () =
  if diag_on then
    at_exit (fun () ->
        let d = min_diag in
        Printf.eprintf
          "diag: minimise setting=%s clauses=%d shortened=%d lits=%d root=%d rec=%d \
           cpu=%.3f\n\
           %!"
          (minimisation_name !minimisation)
          d.md_clauses d.md_shortened d.md_lits d.md_root d.md_rec d.md_cpu;
        let h a = String.concat "," (Array.to_list (Array.map string_of_int a)) in
        Printf.eprintf "diag: lbd raw=%s min=%s asserting_moved=%d asserting_drop=%d\n%!"
          (h d.md_lbd_raw) (h d.md_lbd) d.md_asrt_moved d.md_asrt_drop)

(* ------------------------------------------------- the census of D-0325 (M25-gap-T4)

   Under BAGUETTE_DIAG=1 with BAGUETTE_HOLE_FACTS other than [bounds], every conflict also
   runs the 1UIP walk under the OTHER hole rule ([Analysis.holes]), so that one conflict
   is measured in the three fact languages at once:

     (i)   bounds only: a removed value folded into its remover's facts ([Fold]);
     (ii)  bounds plus `x <> v`, one literal per removed value ([Keep]);
     (iii) (ii)'s clause with every run of consecutive removed values of one variable
           counted as ONE literal `x in a..b`, and (iii-w) also every pair of opposite
           bounds of one variable as one window literal, as the interval method would
           state them. (iii) is read off (ii)'s cut, not walked: a walk over run facts
           can resolve differently (D-0325 section 2 says how much that leaves out).

   Also counted: the removed values (i) folded and the facts the folds brought, the holes a
   settled bound folded (the walk's [folds]), and per run of (ii)'s value literals its
   width. Nothing here changes what is learned: the clause of the active setting is
   computed first and the other walk is thrown away. *)
type census = {
  mutable cs_conflicts : int;
  mutable cs_bounds : int; (* literals of (i) *)
  mutable cs_values : int; (* (ii) *)
  mutable cs_runs_only : int; (* (iii): runs merged *)
  mutable cs_intervals : int; (* (iii-w): runs and windows merged *)
  mutable cs_lbd_bounds : int;
  mutable cs_lbd_values : int;
  mutable cs_shorter : int; (* conflicts where (ii) < (i) *)
  mutable cs_longer : int; (* conflicts where (ii) > (i) *)
  mutable cs_folds : int; (* removed values (i) replaced by their removers' facts *)
  mutable cs_fold_facts : int; (* facts those replacements brought *)
  mutable cs_settle_folds : int; (* settled-over holes (i) folded *)
  mutable cs_with_folds : int; (* conflicts with at least one fold in (i) *)
  mutable cs_value_lits : int; (* value literals in (ii)'s clauses *)
  mutable cs_runs : int; (* their maximal runs per variable *)
  cs_width : int array; (* runs of width 1, 2, 3-4, 5-8, 9+ *)
  mutable cs_max_bounds : int;
  mutable cs_max_values : int;
  mutable cs_cpu_other : float; (* the second walk's CPU *)
  (* The same four after BAGUETTE_MINIMISE=rec's rule ([Analysis.minimise_cut], which
     drops a literal whose cause the rest of the clause already implies), whatever the
     setting: Chuffed minimises its nogoods, and a value literal `x <> v` whose remover's
     facts are in the clause is exactly such a literal. *)
  mutable cs_bounds_min : int;
  mutable cs_values_min : int;
  mutable cs_runs_min : int;
  mutable cs_intervals_min : int;
  mutable cs_lbd_values_min : int;
}

let census =
  {
    cs_conflicts = 0;
    cs_bounds = 0;
    cs_values = 0;
    cs_runs_only = 0;
    cs_intervals = 0;
    cs_lbd_bounds = 0;
    cs_lbd_values = 0;
    cs_shorter = 0;
    cs_longer = 0;
    cs_folds = 0;
    cs_fold_facts = 0;
    cs_settle_folds = 0;
    cs_with_folds = 0;
    cs_value_lits = 0;
    cs_runs = 0;
    cs_width = Array.make 5 0;
    cs_max_bounds = 0;
    cs_max_values = 0;
    cs_cpu_other = 0.;
    cs_bounds_min = 0;
    cs_values_min = 0;
    cs_runs_min = 0;
    cs_intervals_min = 0;
    cs_lbd_values_min = 0;
  }

let census_on = diag_on && !Reason.hole_mode <> Reason.Hole_bounds

(* (iii) and (iii-w) of a clause of (ii), and its value literals and their runs. *)
let coalesce (ls : Lit.t list) =
  let eqs = Hashtbl.create 8 and lo = Hashtbl.create 8 and hi = Hashtbl.create 8 in
  let n_ge = ref 0 and n_eq = ref 0 in
  List.iter
    (fun (l : Lit.t) ->
      match l.Lit.v with
      | Lit.Eq (x, v) ->
          incr n_eq;
          Hashtbl.replace eqs x (v :: Option.value (Hashtbl.find_opt eqs x) ~default:[])
      | Lit.Ge (x, _) ->
          incr n_ge;
          Hashtbl.replace (if l.Lit.positive then hi else lo) x ()
      | Lit.Bit _ -> incr n_ge)
    ls;
  let runs = ref 0 and widths = ref [] in
  Hashtbl.iter
    (fun _ vs ->
      let vs = List.sort_uniq Int.compare vs in
      let rec go start prev = function
        | [] ->
            incr runs;
            widths := (prev - start + 1) :: !widths
        | v :: rest when v = prev + 1 -> go start v rest
        | v :: rest ->
            incr runs;
            widths := (prev - start + 1) :: !widths;
            go v v rest
      in
      match vs with [] -> () | v :: rest -> go v v rest)
    eqs;
  let windows = Hashtbl.fold (fun x () n -> if Hashtbl.mem hi x then n + 1 else n) lo 0 in
  (!n_ge + !runs, !n_ge - windows + !runs, !n_eq, !runs, !widths)

let census_record ~bounds ~values ~bounds_min ~values_min ~settle_folds
    ~folds:(hole_folds, hole_fold_facts) =
  let c = census in
  let nb = List.length bounds and nv = List.length values in
  let runs_only, intervals, n_eq, runs, widths = coalesce (List.map fst values) in
  let runs_min, intervals_min, _, _, _ = coalesce (List.map fst values_min) in
  c.cs_bounds_min <- c.cs_bounds_min + List.length bounds_min;
  c.cs_values_min <- c.cs_values_min + List.length values_min;
  c.cs_runs_min <- c.cs_runs_min + runs_min;
  c.cs_intervals_min <- c.cs_intervals_min + intervals_min;
  c.cs_lbd_values_min <- c.cs_lbd_values_min + lbd_of values_min;
  c.cs_conflicts <- c.cs_conflicts + 1;
  c.cs_bounds <- c.cs_bounds + nb;
  c.cs_values <- c.cs_values + nv;
  c.cs_runs_only <- c.cs_runs_only + runs_only;
  c.cs_intervals <- c.cs_intervals + intervals;
  c.cs_lbd_bounds <- c.cs_lbd_bounds + lbd_of bounds;
  c.cs_lbd_values <- c.cs_lbd_values + lbd_of values;
  if nv < nb then c.cs_shorter <- c.cs_shorter + 1;
  if nv > nb then c.cs_longer <- c.cs_longer + 1;
  c.cs_folds <- c.cs_folds + hole_folds;
  c.cs_fold_facts <- c.cs_fold_facts + hole_fold_facts;
  c.cs_settle_folds <- c.cs_settle_folds + settle_folds;
  if hole_folds + settle_folds > 0 then c.cs_with_folds <- c.cs_with_folds + 1;
  c.cs_value_lits <- c.cs_value_lits + n_eq;
  c.cs_runs <- c.cs_runs + runs;
  List.iter
    (fun w ->
      let b =
        if w <= 1 then 0
        else if w = 2 then 1
        else if w <= 4 then 2
        else if w <= 8 then 3
        else 4
      in
      c.cs_width.(b) <- c.cs_width.(b) + 1)
    widths;
  if nb > c.cs_max_bounds then c.cs_max_bounds <- nb;
  if nv > c.cs_max_values then c.cs_max_values <- nv

let () =
  if census_on then
    at_exit (fun () ->
        let c = census in
        let avg s = if c.cs_conflicts = 0 then 0. else float s /. float c.cs_conflicts in
        Printf.eprintf
          "diag: holes mode=%s conflicts=%d bounds=%.2f values=%.2f runs=%.2f \
           intervals=%.2f max_bounds=%d max_values=%d lbd_bounds=%.2f lbd_values=%.2f \
           shorter=%d longer=%d with_folds=%d folds=%.2f fold_facts=%.2f \
           settle_folds=%.2f value_lits=%.2f value_runs=%.2f widths=%s cpu_other=%.3f \
           bounds_min=%.2f values_min=%.2f runs_min=%.2f intervals_min=%.2f \
           lbd_values_min=%.2f\n\
           %!"
          (Reason.hole_mode_name !Reason.hole_mode)
          c.cs_conflicts (avg c.cs_bounds) (avg c.cs_values) (avg c.cs_runs_only)
          (avg c.cs_intervals) c.cs_max_bounds c.cs_max_values (avg c.cs_lbd_bounds)
          (avg c.cs_lbd_values) c.cs_shorter c.cs_longer c.cs_with_folds (avg c.cs_folds)
          (avg c.cs_fold_facts) (avg c.cs_settle_folds) (avg c.cs_value_lits)
          (avg c.cs_runs)
          (String.concat "," (Array.to_list (Array.map string_of_int c.cs_width)))
          c.cs_cpu_other (avg c.cs_bounds_min) (avg c.cs_values_min) (avg c.cs_runs_min)
          (avg c.cs_intervals_min) (avg c.cs_lbd_values_min))

(* ------------------------------------- the interval literals of D-0325 (M25-gap-T4)

   Under BAGUETTE_HOLE_FACTS=intervals the walk is [values]'s, and the learned clause it
   gives is then RESTATED, literal for literal the same constraint, over interval
   literals (lib/proof/lit.ml's [within], `x_in_a_b` = `a <= x <= b`):

     - a RUN: the value literals [x_eq_a], ..., [x_eq_b] of one variable, b > a, become
       the one literal [x_in_a_b] (their disjunction);
     - a WINDOW: the two order literals [~x_ge_a] and [x_ge_(b+1)] of one variable,
       a <= b (the facts x >= a and x <= b), become [~x_in_a_b] (`x < a \/ x > b`), which
       is [~x_eq_a] when a = b.

   The merged literal takes the place of its first member and the HIGHEST level of its
   members: it is false exactly when all of them are. Only a variable [Reason.cite_hole]
   admits (an order variable, whose ladder defines the literal), and only under
   [intervals]; the identity otherwise. What changes is not the clause's meaning but
   what it can do: a window literal forced by [Clause.Value_clause] removes a..b where
   the two order literals, both open, forced nothing, and a merged literal no longer
   counts the levels of its members for the asserting level, so the search may jump
   further back. The run's lemmas that make the restated clause RUP where the value
   clause was are [Encoding.ensure_hole_atom ~run:true]'s, written by [introduce]. *)
let to_intervals (levelled : (Lit.t * int) list) : (Lit.t * int) list =
  if !Reason.hole_mode <> Reason.Hole_intervals then levelled
  else
    let eqs = Hashtbl.create 8 and lows = Hashtbl.create 8 and highs = Hashtbl.create 8 in
    List.iter
      (fun ((l : Lit.t), lvl) ->
        match l.Lit.v with
        | Lit.Eq (x, v)
          when l.Lit.positive && Lit.interval_parts x = None && Reason.cite_hole x ->
            Hashtbl.replace eqs x
              ((v, lvl) :: Option.value (Hashtbl.find_opt eqs x) ~default:[])
        | Lit.Ge (x, k) when Reason.cite_hole x ->
            if l.Lit.positive then Hashtbl.replace highs x (k - 1, lvl)
            else Hashtbl.replace lows x (k, lvl)
        | Lit.Eq _ | Lit.Ge _ | Lit.Bit _ -> ())
      levelled;
    if Hashtbl.length eqs = 0 && Hashtbl.length lows = 0 then levelled
    else
      (* (x, v) -> the run's (a, b, level), for every value of a run of width 2 or more *)
      let run_of = Hashtbl.create 16 in
      Hashtbl.iter
        (fun x vls ->
          let vls = List.sort_uniq compare vls in
          let rec go start prev lvl = function
            | (v, l) :: rest when v = prev + 1 -> go start v (Int.max lvl l) rest
            | rest -> (
                if prev > start then
                  for v = start to prev do
                    Hashtbl.replace run_of (x, v) (start, prev, lvl)
                  done;
                match rest with (v, l) :: rest -> go v v l rest | [] -> ())
          in
          match vls with (v, l) :: rest -> go v v l rest | [] -> ())
        eqs;
      let window x =
        match (Hashtbl.find_opt lows x, Hashtbl.find_opt highs x) with
        | Some (a, la), Some (b, lb) when a <= b -> Some (a, b, Int.max la lb)
        | _ -> None
      in
      let placed = Hashtbl.create 8 in
      List.filter_map
        (fun (((l : Lit.t), _) as item) ->
          match l.Lit.v with
          | Lit.Eq (x, v) when l.Lit.positive -> (
              match Hashtbl.find_opt run_of (x, v) with
              | None -> Some item
              | Some (a, b, lvl) ->
                  if Hashtbl.mem placed (`Run (x, a)) then None
                  else (
                    Hashtbl.replace placed (`Run (x, a)) ();
                    Some (Lit.within x a b, lvl)))
          | Lit.Ge (x, _) when Reason.cite_hole x -> (
              match window x with
              | None -> Some item
              | Some (a, b, lvl) ->
                  if Hashtbl.mem placed (`Window x) then None
                  else (
                    Hashtbl.replace placed (`Window x) ();
                    Some (Lit.negate (Lit.within x a b), lvl)))
          | _ -> Some item)
        levelled

(* ------------------------------------------------------------- the learned object *)

type t = {
  l_lits : Lit.t list; (* the 1UIP clause over order literals, minimised *)
  l_clause : Learned.t; (* the same thing as D-0044's type *)
  l_cut : Analysis.t; (* the 1UIP cut it came from *)
  l_levels : int list;
      (* decision levels the conflict rests on, DESCENDING: the decision closure's,
         read through [Analysis.dependency_levels] since M7-T27 (a3) *)
  l_converts : bool;
      (* Would [Learned.to_linear_row] accept it? MEASURED, NOT USED, and since M2-L13
         that is the whole of what the predicate is for: D-0054 took it out of the
         propagation path, so this is a statistic about the SHAPE of the cut and never a
         gate on whether it may propagate. *)
  l_levelled : (Lit.t * int) list;
      (* [l_lits] with the decision level of each literal, in the same order. The CDCL
         loop reads its ASSERTING level off it (the second-highest level), which the
         decision closure's [l_levels] is not (M19-config-T10, D-0219). *)
  l_lbd : int;
      (* The retention score of lib/core/retention.ml (M2-L4): the number of distinct
         decision levels the MINIMISED clause's literals sit at -- Glucose's "literal
         block distance". Taken after minimisation on purpose: [minimise] merges two
         literals over one variable in one direction, and those two can sit at different
         levels, so an LBD read off the unminimised cut can be strictly larger than the
         clause's own. Computed here because this is where both the levels and the
         survivors are in hand; what is done with it is [Retention]'s business, not this
         module's. *)
  l_resolved : int list;
      (* D-0397, under BAGUETTE_HINTS only ([] otherwise): the trail positions of the
         entries the walk resolved, newest first, whose lines the clause's `rup` propagates
         along *)
  l_bump : Lit.t list;
      (* The literals [Search] hands [Activity.bump_lits] for this conflict: [l_lits] under
         BAGUETTE_BUMP=learned, the cut's clause before the minimisation's rules under
         [cut] (D-0354; [l_lits] itself when the rules removed nothing). *)
  l_raw : Analysis.t;
      (* D-0380: the 1UIP cut before the minimisation's rules, for D-0341's diagnostic
         (BAGUETTE_PB_VS_CLAUSE) only. *)
  l_min_supports : int list;
      (* Trail positions of the entries the minimisation's removals rest on
         (M19-config-T6, D-0241). Their lines are what the checker replays to re-derive a
         dropped literal, so [supports] counts them. Empty when nothing was dropped. *)
}

let lits t = t.l_lits
let clause t = t.l_clause

(* D-0397: the ids of the lines the clause's `rup` propagates along (under BAGUETTE_HINTS):
   those on the entries the walk resolved and on the entries a minimisation removal rests
   on ([l_min_supports]). The folds' hole lines are [supports]'s third source. *)
let resolved_lines store trace t =
  List.concat_map
    (fun p ->
      List.map (fun w -> w.Trace.w_cid) (Trace.lines_at trace (Store.trail_entry store p)))
    (t.l_resolved @ t.l_min_supports)

let cut t = t.l_cut
let levels t = t.l_levels
let converts t = t.l_converts
let lbd t = t.l_lbd
let levelled t = t.l_levelled
let bump_lits t = t.l_bump

(* D-0380: the clause of the cut before the minimisation's rules, each literal with its
   level (the same reading [l_levelled] makes of the minimised cut). *)
let raw_levelled t =
  to_intervals (minimise_with Strongest (Analysis.lits_levelled t.l_raw))

(* Under BAGUETTE_MINIMISE_STATS, the counts [min_stats] accumulates for one learned
   clause: its width as the 1UIP walk left it, and at level 1 what each rule would remove
   from that same cut, whatever the setting. *)
let measure_minimisation store raw policy =
  let width cut = List.length (Analysis.lits_levelled cut) in
  let w = width raw in
  let s = min_stats in
  s.ms_clauses <- s.ms_clauses + 1;
  s.ms_lits <- s.ms_lits + w;
  bump_hist s.ms_hist_before w;
  if min_stats_level = 1 then (
    let count cfg =
      let r = Analysis.minimise_cut ~config:(min_config cfg) store raw in
      r.Analysis.mr_root + r.Analysis.mr_recursive
    in
    let root = count Min_root in
    s.ms_root <- s.ms_root + root;
    s.ms_rec <- s.ms_rec + (count Min_rec - root);
    s.ms_rec_nofilter <- s.ms_rec_nofilter + (count Min_rec_nofilter - root);
    s.ms_local <- s.ms_local + (count Min_local - root);
    s.ms_dominated <-
      s.ms_dominated
      + (w - List.length (minimise_with policy (Analysis.lits_levelled raw))))

(* Analyse one conflict both ways: the 1UIP walk for the clause, and the decision closure
   for the levels the default search's backjump rests on. [None] when either walk fails
   or when the 1UIP walk produced nothing to learn; the caller then behaves exactly as it
   did without learning, which is why every arm here is a plain [None] and not an
   exception.

   The 1UIP postcondition is CHECKED rather than assumed: [Analysis] reports
   [stopped_by_criterion] precisely so that a caller can tell "the criterion said stop"
   from "the walk ran out of nodes first". The decision closure's postcondition holds by
   construction of [Analysis.dependency_levels], which computes the closure's level set
   over memoised citations rather than by re-walking the facts at every conflict
   (M7-T27 (a3), D-0124's second addendum); a closure that does not close is its
   [Error], and not a dependency set.

   [~closure:false] skips the decision closure and leaves [l_levels] empty
   (M19-config-T10, D-0219, the CDCL loop). That loop backjumps on the clause's own
   asserting level and never reads the closure, so it does not pay for the second walk,
   and an [Error] of that walk does not cost it the clause. The default is the walk.

   [?minimisation] picks [Analysis.minimise_cut]'s rules, applied to the 1UIP cut after
   its postcondition is checked and before [minimise] (M19-config-T6, D-0241); the
   default is [!minimisation], BAGUETTE_MINIMISE's. [l_cut] is the cut as minimised. *)
let at_conflict ?(policy = Strongest) ?(closure = true) ?minimisation:m ?on_resolve store
    (c : Store.conflict) ~(scope_of : int -> int array option)
    ~(decl : string -> (int * int) option) : t option =
  let resolved = ref [] in
  let on_resolve =
    if Rup_hints.on () then
      Some
        (fun at ->
          resolved := at :: !resolved;
          match on_resolve with Some f -> f at | None -> ())
    else on_resolve
  in
  match Analysis.analyse ?on_resolve store c ~scope_of ~criterion:Analysis.one_uip with
  | Error _ -> None
  | Ok raw -> (
      let raw_folds = Analysis.(last_folds.hole_folds, last_folds.hole_fold_facts) in
      if not (Analysis.postcondition_holds Analysis.one_uip raw) then None
      else
        (* The census of D-0325 (BAGUETTE_DIAG=1, BAGUETTE_HOLE_FACTS not [bounds]): the
           same conflict under the other hole rule, measured and thrown away. *)
        let () =
          if census_on then
            let t0 = Sys.time () in
            let active = Analysis.default_holes () in
            let other =
              match active with
              | Analysis.Fold -> Analysis.Keep
              | Analysis.Keep -> Analysis.Fold
            in
            match
              Analysis.analyse ~holes:other store c ~scope_of ~criterion:Analysis.one_uip
            with
            | Error _ -> ()
            | Ok alt ->
                let alt_folds =
                  Analysis.(last_folds.hole_folds, last_folds.hole_fold_facts)
                in
                let clause cut = minimise_with policy (Analysis.lits_levelled cut) in
                let clause_min cut =
                  clause
                    (Analysis.minimise_cut ~config:(min_config Min_rec) store cut)
                      .Analysis.mr_cut
                in
                let fold_cut, keep_cut, folds =
                  match active with
                  | Analysis.Fold -> (raw, alt, raw_folds)
                  | Analysis.Keep -> (alt, raw, alt_folds)
                in
                census_record ~bounds:(clause fold_cut) ~values:(clause keep_cut)
                  ~bounds_min:(clause_min fold_cut) ~values_min:(clause_min keep_cut)
                  ~settle_folds:(List.length (Analysis.folds fold_cut))
                  ~folds;
                census.cs_cpu_other <- census.cs_cpu_other +. (Sys.time () -. t0)
        in
        let m = match m with Some m -> m | None -> !minimisation in
        let mr =
          if diag_on then (
            let t0 = Sys.time () in
            let mr = Analysis.minimise_cut ~config:(min_config m) store raw in
            let d = min_diag in
            d.md_cpu <- d.md_cpu +. (Sys.time () -. t0);
            d.md_clauses <- d.md_clauses + 1;
            d.md_lits <- d.md_lits + List.length (Analysis.lits_levelled raw);
            d.md_root <- d.md_root + mr.Analysis.mr_root;
            d.md_rec <- d.md_rec + mr.Analysis.mr_recursive;
            if mr.Analysis.mr_root + mr.Analysis.mr_recursive > 0 then
              d.md_shortened <- d.md_shortened + 1;
            mr)
          else Analysis.minimise_cut ~config:(min_config m) store raw
        in
        if min_stats_on then measure_minimisation store raw policy;
        let cut = mr.Analysis.mr_cut in
        (* --time-limit inside the closure's walk (D-0305, the shared rule of
           lib/proof/deadline.ml). [Analysis.analyse] asks the stop per resolution step
           (D-0278); [Analysis.dependency_levels] did not, and on 2014 liner-sf tp7_10 it
           ran for over 2 s between two asks: an entry whose citations are not memoised
           yet locates the support of every fact of its reason and of its holes'
           removers. That walk calls [scope_of] once per fact it locates (its attribution
           check), so the stop is asked there, 16 units a fact: a clock read every 256
           facts. The walk writes no proof and its scratch is stamped per walk
           ([Analysis.Cells]), so a [Deadline.Stop] leaves nothing half done; it leaves
           this function as the 1UIP walk's does and [Search] lands it (`at=analysis`). *)
        let polled_scope_of id =
          Baguette_proof.Deadline.poll 16;
          scope_of id
        in
        match
          if closure then Analysis.dependency_levels store c ~scope_of:polled_scope_of
          else Ok []
        with
        | Error _ -> None
        | Ok levels ->
            (* One minimisation, read two ways. [Analysis.lits_levelled] is
               [Analysis.lits] with each literal's level attached and in the same order
               (it is 1:1 by construction -- see its comment), so [List.map fst] of this
               is exactly [minimise ~policy (Analysis.lits cut)] and the clause is
               unchanged by computing [l_lbd] from it. [test_learn.ml]'s
               [minimise_agrees_with_levelled] pins that equality rather than leaving it
               as a claim in this comment. *)
            let levelled =
              to_intervals (minimise_with policy (Analysis.lits_levelled cut))
            in
            let ls = List.map fst levelled in
            if min_stats_on && ls <> [] then (
              min_stats.ms_learned <- min_stats.ms_learned + List.length ls;
              bump_hist min_stats.ms_hist_after (List.length ls));
            if ls = [] then None
            else (
              if diag_on then diag_shadow policy raw levelled;
              let cl = Learned.of_clause ls in
              Some
                {
                  l_lits = ls;
                  l_clause = cl;
                  l_cut = cut;
                  l_levels = levels;
                  l_converts = Learned.to_linear_row cl ~decl <> None;
                  l_levelled = levelled;
                  l_lbd = List.length (List.sort_uniq Int.compare (List.map snd levelled));
                  l_bump =
                    (match !bump_set with
                    | Bump_cut when mr.Analysis.mr_root + mr.Analysis.mr_recursive > 0 ->
                        (* The clause [off] learns from this conflict, built as above. *)
                        List.map fst
                          (to_intervals
                             (minimise_with policy (Analysis.lits_levelled raw)))
                    | Bump_cut | Bump_learned -> ls);
                  l_raw = raw;
                  l_resolved = !resolved;
                  l_min_supports = mr.Analysis.mr_supports;
                }))

(* Put the learned clause on the page as a `rup` at level 0, through [Learned.introduce]
   (M2-L1), so that the backjump that follows does not wipe it.

   I-X2 (every constraint id is deleted exactly once): the id handed back is an id the
   caller must delete. The caller hands it to lib/core/retention.ml, which deletes it on
   eviction, and [Search.solve] sweeps what is left with [Retention.retire_all] before
   the conclusion.

   The origin, a comment kept per live id by the audit and matched by the mutation knob,
   is built only for a writer that keeps it. The null writer of a --no-proof run
   ([Writer.is_null]) drops [~origin] unread in [Writer.fresh], so rendering every
   literal of every learned clause into a string there was work nothing read. A writer
   that writes keeps it, so it is built exactly as before. The writer has had lazy forms
   since D-0145 ([Writer.rup_lazy]), but [Learned.introduce] takes a string, so the test
   stays here. The origin is never written to the .pbp, so neither arm can change a byte.
   Introduced by M11-complexity-T4 (item J6 of D-0140's inventory, D-0144). *)
let introduce ?hints ctx t : Writer.cid =
  let origin =
    if Writer.is_null (Justify.writer ctx) then ""
    else
      Printf.sprintf "M2-L3 1UIP learned clause (%s)"
        (String.concat " " (List.map Lit.to_string t.l_lits))
  in
  (* D-0325: an interval literal of [to_intervals] is defined first, with a run's
     lemmas. Nothing under the other settings, where the clause holds none. *)
  if
    !Reason.hole_mode = Reason.Hole_intervals && not (Writer.is_null (Justify.writer ctx))
  then
    List.iter
      (fun (l : Lit.t) ->
        match l.Lit.v with
        | Lit.Eq (owner, b) -> (
            let enc = ctx.Justify.encoding and w = Justify.writer ctx in
            match Lit.interval_parts owner with
            | Some (x, a) -> Encoding.ensure_hole_atom ~run:l.Lit.positive enc w x a b
            | None -> Encoding.ensure_hole_atom enc w owner b b)
        | Lit.Ge _ | Lit.Bit _ -> ())
      t.l_lits;
  Learned.introduce ?hints ctx t.l_clause ~origin

(* ------------------------------------------------------------------ I-S4 *)

(* One line on the page that the cut's derivation rests on: what it states, the id of the
   line, and that line's level. [s_hole] is what a hole line claims removed (one value, or
   since D-0269 a bulk entry's gap) and [No_hole] for a bound line. *)
type support = { s_hole : Trace.hole; s_var : string; s_cid : Writer.cid; s_level : int }

let support_of_written (w : Trace.written) ~var =
  {
    s_hole = w.Trace.w_hole;
    s_var = var;
    s_cid = w.Trace.w_cid;
    s_level = w.Trace.w_level;
  }

(* Every line the 1UIP cut's derivation rests on.

   THREE sources, and taking only the last would be taking I-S4's phrasing for its
   substance:

     - the line behind every node's SUPPORTING ENTRY. The learned clause is a [rup]: the
       checker re-derives it by unit propagation over the database as it stands, and what
       it propagates along are exactly the trace lines of the entries the walk resolved
       (D-0021: every pruning has a trace line; D-0039: those lines are RUP in sequence,
       not
   standalone). Retire one and the [rup] is checked against a database that no
       longer contains what makes it true.
     - the line behind every entry a minimisation removal rests on ([l_min_supports]):
       the checker replays those lines to re-derive a literal the minimisation dropped.
     - the HOLE line behind every fold ([Analysis.folds]). This is the set I-S4 is
       literally about, and it is a subset of what the derivation needs rather than the
       whole of it.

   A line this module cannot name is not reported, because that is the case I-S4 has
   nothing to say about: the step rests on the model's own rows, against which every
   trace line is RUP (I-X10), and no level wipe can retire a model row.
   [Trace.settle_facts] makes the same distinction for the same reason.

   Deduplicated by id, in first-seen order -- one entry can support several nodes. The
   ids already taken are a table and the list is built reversed and reversed once, which
   keeps the work linear on every learned clause (the I-S4 check is always on). It was a
   [List.exists] over the list so far and an [acc @ [s]], quadratic in the number of
   supports (M11-complexity-T4, item L1 of D-0140's inventory, D-0144). *)
module Int_tbl = Hashtbl.Make (Int)

let supports store trace (t : t) : support list =
  let seen = Int_tbl.create 32 in
  let rev = ref [] in
  let add s =
    if not (Int_tbl.mem seen s.s_cid) then (
      Int_tbl.replace seen s.s_cid ();
      rev := s :: !rev)
  in
  List.iter
    (fun (n : Analysis.node) ->
      if n.Analysis.support <> Store.no_support then
        let e = Store.trail_entry store n.Analysis.support in
        List.iter
          (fun w -> add (support_of_written w ~var:(Store.name store e.Store.var)))
          (Trace.lines_at trace e))
    (Analysis.nodes t.l_cut);
  List.iter
    (fun p ->
      let e = Store.trail_entry store p in
      List.iter
        (fun w -> add (support_of_written w ~var:(Store.name store e.Store.var)))
        (Trace.lines_at trace e))
    t.l_min_supports;
  List.iter
    (fun (f : Analysis.fold) ->
      match Store.var_named store f.Analysis.fold_var with
      | None -> ()
      | Some v -> (
          match
            Store.remover store ~before:f.Analysis.fold_into ~var:v f.Analysis.fold_value
          with
          | None -> ()
          | Some e -> (
              match Trace.hole_line_of trace e f.Analysis.fold_value with
              | None -> ()
              | Some w -> add (support_of_written w ~var:f.Analysis.fold_var))))
    (Analysis.folds t.l_cut);
  List.rev !rev

let describe s =
  match s.s_hole with
  | Trace.Hole h -> Printf.sprintf "the hole %s <> %d" s.s_var h
  | Trace.Gap (a, b) -> Printf.sprintf "the gap %s not in %d..%d" s.s_var a b
  | Trace.No_hole -> Printf.sprintf "the bound line for %s" s.s_var
  | Trace.Bridge (a, b) ->
      Printf.sprintf "the bridge of %s not in %d..%d (D-0325)" s.s_var a b

(* The LIVE-AT-DERIVATION half of I-S4, as messages -- empty when it holds. See the
   header for why this half applies to a [rup] and the "outlives" half does not.

   Measurable only under the audit ([Writer.is_live] is maintained there), so a run with
   the audit off reports nothing rather than a false verdict -- the same honesty
   [Trace.record_citation] shows with its [live_known]. *)
let support_check (w : Writer.t) (ss : support list) : string list =
  if not (Writer.auditing w) then []
  else
    List.filter_map
      (fun s ->
        if Writer.is_live w s.s_cid then None
        else
          Some
            (Printf.sprintf
               "I-S4: the learned clause's derivation rests on %s, whose line @c%d \
                (level %d) is ALREADY RETIRED. The derivation must precede the `w` that \
                retires its level (D-0018 point 4)."
               (describe s) s.s_cid s.s_level))
      ss

(* The level crossings, as data: a hole line above level 0 that the level-0 learned
   clause rests on. NOT a violation -- see the header -- and reported so that a [pol] of
   PB conflict analysis (M2-L6), for which it WOULD be one, does not have to discover the
   numbers. *)
let crossings (ss : support list) = List.filter (fun s -> s.s_level > 0) ss
