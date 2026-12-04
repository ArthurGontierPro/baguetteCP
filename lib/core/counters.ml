(* THE SOLVER'S COUNTERS, in one record (M22-review-T11, D-0297).

   The counters the core keeps for a report or a test, which until D-0297 were 23 top-level
   refs and two records spread over eight modules. Each is written by the module named in
   its comment and read by a report (--stats, BAGUETTE_MEMO_STATS, BAGUETTE_MINIMISE_STATS,
   BAGUETTE_DIAG, BAGUETTE_CONSISTENCY_TRACE) or by a test. No counter here decides anything
   an answer or a proof depends on.

   ONE value, [c], still process-wide: the writers are the propagators, the domain, the
   reason store and the explanation builder, which see no per-solve value they could hang
   it on, and threading one through every propagator call would cost a parameter on the hot
   path for a report. What D-0297 changes is that the counters are one value with one
   [reset], in a module of their own, instead of refs each with its own reset or none. A
   module that writes them reads [c] through a local alias ([let tally = Counters.c]).

   NOT HERE, on purpose: [Engine.runs], [Engine.wakes] and [Engine.masked_wakes]. [incr] on
   a ref is one read-modify-write instruction and a record field's update is a load, an
   add and a store; those three are on the wake loop's path, and as fields of this record
   they cost 0.03 to 0.12 % instructions per node on the scaling lane (D-0297). The probe's
   budget is counted in [Engine.runs].

   The two records of learn.ml (BAGUETTE_MINIMISE_STATS and BAGUETTE_DIAG) moved here with
   their types; learn.ml re-exports the types. Their field comments are in learn.ml. *)

let hist_buckets = 66

type min_stats = {
  mutable ms_clauses : int;
  mutable ms_lits : int;
  mutable ms_root : int;
  mutable ms_rec : int;
  mutable ms_rec_nofilter : int;
  mutable ms_local : int;
  mutable ms_dominated : int;
  mutable ms_learned : int;
  ms_hist_before : int array;
  ms_hist_after : int array;
}

type min_diag = {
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

(* pb_analysis.ml, BAGUETTE_DIAG (D-0315): what PB conflict analysis did and what it cost.
   [pd_cpu] is CPU seconds by phase and [pd_fb] fallbacks by kind, both indexed as
   pb_analysis.ml's [phase_names] and [fallback_index] say. The clock is read under
   BAGUETTE_DIAG only. *)
type pb_diag = {
  mutable pd_calls : int;
  mutable pd_learned : int;
  mutable pd_genuine : int;
  mutable pd_steps : int;
  mutable pd_steps_wasted : int;
  mutable pd_terms : int;
  mutable pd_terms_wasted : int;
  mutable pd_row_terms : int;
  mutable pd_row_max : int;
  mutable pd_conflict_terms : int;
  mutable pd_lifts : int;
  mutable pd_norow_conflict : int;
  mutable pd_norow_first : int;
  mutable pd_asserting : int;
  mutable pd_conflicting : int;
  mutable pd_cpu_learned : float;
  mutable pd_cpu_fallback : float;
  pd_cpu : float array;
  pd_fb : int array;
}

type t = {
  (* propagator.ml: passes and deductions of the global propagators *)
  mutable passes : int;
  mutable deductions : int;
  (* domain.ml: removals that forked a hole log *)
  mutable forks : int;
  (* reason.ml: stored reasons materialised into facts *)
  mutable materialisations : int;
  (* analysis.ml: citation memos built and the ints they hold *)
  mutable memo_entries : int;
  mutable memo_ints : int;
  (* justify.ml, BAGUETTE_MEMO_STATS: memo lookups, hits, line hits, level misses *)
  mutable ms_lookups : int;
  mutable ms_hits : int;
  mutable ms_line_hits : int;
  mutable ms_level_misses : int;
  (* explanation.ml, BAGUETTE_MEMO_STATS: thunks forced again, forced again to be written
     again, released *)
  mutable reforced : int;
  mutable reforced_emit : int;
  mutable released : int;
  (* prop/alldiff.ml *)
  mutable pair_builds : int;
  mutable root_hole_cancels : int;
  mutable deep_hole_cancels : int;
  mutable memo_hits : int;
  mutable quiet_skips : int;
  mutable hall_free_skips : int;
  (* oracle.ml, BAGUETTE_CONSISTENCY: fixpoints audited, support searches, tuples tried,
     instances skipped, and the families checked and owing nothing *)
  mutable oracle_nodes : int;
  mutable oracle_checks : int;
  mutable oracle_tuples : int;
  mutable oracle_skipped : int;
  oracle_checked : (string, int) Hashtbl.t;
  oracle_unobliged : (string, int) Hashtbl.t;
  (* prop/pb.ml, BAGUETTE_PB_WAKE_DIAG (D-0287): asks of a learned row's advisor, those with a
     literal of the row on the variable false, those with one falsified since its last run *)
  mutable pb_asks : int;
  mutable pb_asks_false : int;
  mutable pb_asks_new : int;
  (* learn.ml: BAGUETTE_MINIMISE_STATS and BAGUETTE_DIAG *)
  min_stats : min_stats;
  min_diag : min_diag;
  (* pb_analysis.ml: BAGUETTE_DIAG *)
  pb_diag : pb_diag;
}

let c =
  {
    passes = 0;
    deductions = 0;
    forks = 0;
    materialisations = 0;
    memo_entries = 0;
    memo_ints = 0;
    ms_lookups = 0;
    ms_hits = 0;
    ms_line_hits = 0;
    ms_level_misses = 0;
    reforced = 0;
    reforced_emit = 0;
    released = 0;
    pair_builds = 0;
    root_hole_cancels = 0;
    deep_hole_cancels = 0;
    memo_hits = 0;
    quiet_skips = 0;
    hall_free_skips = 0;
    oracle_nodes = 0;
    oracle_checks = 0;
    oracle_tuples = 0;
    oracle_skipped = 0;
    oracle_checked = Hashtbl.create 16;
    oracle_unobliged = Hashtbl.create 16;
    pb_asks = 0;
    pb_asks_false = 0;
    pb_asks_new = 0;
    min_stats =
      {
        ms_clauses = 0;
        ms_lits = 0;
        ms_root = 0;
        ms_rec = 0;
        ms_rec_nofilter = 0;
        ms_local = 0;
        ms_dominated = 0;
        ms_learned = 0;
        ms_hist_before = Array.make hist_buckets 0;
        ms_hist_after = Array.make hist_buckets 0;
      };
    min_diag =
      {
        md_clauses = 0;
        md_shortened = 0;
        md_lits = 0;
        md_root = 0;
        md_rec = 0;
        md_cpu = 0.;
        md_lbd_raw = Array.make 17 0;
        md_lbd = Array.make 17 0;
        md_asrt_moved = 0;
        md_asrt_drop = 0;
      };
    pb_diag =
      {
        pd_calls = 0;
        pd_learned = 0;
        pd_genuine = 0;
        pd_steps = 0;
        pd_steps_wasted = 0;
        pd_terms = 0;
        pd_terms_wasted = 0;
        pd_row_terms = 0;
        pd_row_max = 0;
        pd_conflict_terms = 0;
        pd_lifts = 0;
        pd_norow_conflict = 0;
        pd_norow_first = 0;
        pd_asserting = 0;
        pd_conflicting = 0;
        pd_cpu_learned = 0.;
        pd_cpu_fallback = 0.;
        pd_cpu = Array.make 16 0.;
        pd_fb = Array.make 16 0;
      };
  }

(* Every counter back to zero, for a test that measures one scene. *)
let reset () =
  c.passes <- 0;
  c.deductions <- 0;
  c.forks <- 0;
  c.materialisations <- 0;
  c.memo_entries <- 0;
  c.memo_ints <- 0;
  c.ms_lookups <- 0;
  c.ms_hits <- 0;
  c.ms_line_hits <- 0;
  c.ms_level_misses <- 0;
  c.reforced <- 0;
  c.reforced_emit <- 0;
  c.released <- 0;
  c.pair_builds <- 0;
  c.root_hole_cancels <- 0;
  c.deep_hole_cancels <- 0;
  c.memo_hits <- 0;
  c.quiet_skips <- 0;
  c.hall_free_skips <- 0;
  c.oracle_nodes <- 0;
  c.oracle_checks <- 0;
  c.oracle_tuples <- 0;
  c.oracle_skipped <- 0;
  Hashtbl.reset c.oracle_checked;
  Hashtbl.reset c.oracle_unobliged;
  c.pb_asks <- 0;
  c.pb_asks_false <- 0;
  c.pb_asks_new <- 0;
  let s = c.min_stats in
  s.ms_clauses <- 0;
  s.ms_lits <- 0;
  s.ms_root <- 0;
  s.ms_rec <- 0;
  s.ms_rec_nofilter <- 0;
  s.ms_local <- 0;
  s.ms_dominated <- 0;
  s.ms_learned <- 0;
  Array.fill s.ms_hist_before 0 hist_buckets 0;
  Array.fill s.ms_hist_after 0 hist_buckets 0;
  let d = c.min_diag in
  d.md_clauses <- 0;
  d.md_shortened <- 0;
  d.md_lits <- 0;
  d.md_root <- 0;
  d.md_rec <- 0;
  d.md_cpu <- 0.;
  Array.fill d.md_lbd_raw 0 17 0;
  Array.fill d.md_lbd 0 17 0;
  d.md_asrt_moved <- 0;
  d.md_asrt_drop <- 0;
  let p = c.pb_diag in
  p.pd_calls <- 0;
  p.pd_learned <- 0;
  p.pd_genuine <- 0;
  p.pd_steps <- 0;
  p.pd_steps_wasted <- 0;
  p.pd_terms <- 0;
  p.pd_terms_wasted <- 0;
  p.pd_row_terms <- 0;
  p.pd_row_max <- 0;
  p.pd_conflict_terms <- 0;
  p.pd_lifts <- 0;
  p.pd_norow_conflict <- 0;
  p.pd_norow_first <- 0;
  p.pd_asserting <- 0;
  p.pd_conflicting <- 0;
  p.pd_cpu_learned <- 0.;
  p.pd_cpu_fallback <- 0.;
  Array.fill p.pd_cpu 0 16 0.;
  Array.fill p.pd_fb 0 16 0
