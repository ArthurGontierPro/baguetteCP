# Autonomous mission of 2026-12-04: PB explanations and the correct backjump

Asked by the user on 2026-12-04 before leaving for several days (in French): implement the PB explanations and the
correct backjump, then push the fix onto every branch and relaunch the rest, alone or with agents. While this file
exists it sets the order of work and overrides the Stop hook's generic rule (two agents, next TODO row). Tick a step
with its commit hash when it is done and committed. When the mission ends, move this file to `docs/history/`.

## What was established with the user (do not re-argue it)

- The default search (`dfs`) learns a clause and then goes back ONE level, so learned constraints barely steer it.
  Every measurement of learning since D-0219 was taken on it and is stale (the list: the `PAUSED` handoff note of
  2026-12-04 in WORKLOG.md). The user, earlier the same day: "Il ne sert à rien de mesurer la gate PB si le backjump
  n'est pas fixé".
- After a conflict the search jumps to the HIGHEST level (closest to the root) where the learned constraint forces
  something. No threshold on the jump: `--chrono 20` came from a pilot of four instances under the fixed search,
  after Nadel and Ryvchin's 100 measured on SAT instances, and is not imported. Restarts are the arbitrary version
  of the same intuition (the user). The fixed search (`--fixed-search`) keeps `dfs`.
- EVERYTHING IN PB. One conflict analysis, the PB one, and one learned PB constraint per conflict; a clause is the
  degree-1 case. The clause walk survives only as the fallback when the PB analysis cannot finish for a reason that
  remains after step A (overflow, the time stop), and it is counted. Wallon (arXiv 2107.13085, single author: the
  first assertive PB constraint does not guarantee the highest jump) only asks for care in HOW the PB constraint is
  derived; if a clause-style derivation is better on a conflict, its result is still written as a PB constraint.
  The header of `lib/core/pb_analysis.ml` attributes that paper to "Le Berre et al.": fix it.
- Every reason enters the PB analysis as a PB constraint. The propagator's model row when it has one; otherwise the
  trace line of its trail entry (the decision-free clause "these facts imply this pruning", on the page at the
  conflict, its id through `Trace.lines_at`) as a degree-1 constraint; the conflict line for the conflict itself.
  Step F adds the inequality the explanation derives, which is where PB beats resolution: on clausal reasons the PB
  analysis IS resolution.
- Proof rules case by case: a reason's inequality enters the checker's database by the rule its derivation needs (a
  model row: nothing; a clause: the trace's `rup`; stronger: `rup` then `ia` when unit propagation finds it, `pol`
  when it needs a sum or a division). The learned constraint is a `pol`, stated by `ia` as `Pb_analysis.introduce`
  already does.
- The measurements look for bugs and for costs to explain. The jump and the single PB analysis are the design; a
  loss is examined (which instance, why, in which context) before it is used as an argument (CLAUDE.md, "A number
  holds in the context it was measured in").
- Anything written FOR THE USER follows CLAUDE.md's "No project jargon in a message to the user".

## Steps

Work in `/scratch/arthur/wt-cdcl171` on `wave171-cdcl` (claim row in WORKLOG.md, orchestrator baguette-92). One
switch, `BAGUETTE_PB_ONLY=on|off`, off until step E, acting under the CDCL loop only.

- [x] A. (`b965e5fc`, 317/317 free model tests with proofs verified on binary main-A4) Every reason as a PB constraint in `pb_analysis.ml`: the trace line of the entry, the conflict line; the
      ladder link when the trace line states a stronger bound than the pivot (x >= 7 against x >= 5); bits and value
      literals. Change the debug check "a PB derivation cites only model rows" in `search.ml`. Checks: switch off,
      byte-identical (test models' stdout, .opb, .pbp; both diff lanes) and unit tests green; switch on, the 317 free
      model tests with every proof verified, the mutation lanes refusing every corruption.
- [x] B. (`102d99a9`, 317/317 free model tests with proofs verified on main-B1) One learned constraint per conflict under the switch: the PB analysis first, the clause walk only as the
      counted fallback. LBD = the number of distinct levels among the learned constraint's falsified literals;
      activity bump = the variables of every constraint the analysis used (record both in D-0329, [AUTONOME]).
      Retention, the runtime instance and the hold of I-X11 as the clause has them today.
- [x] C. (done for order literals; a row with a value or bit literal is counted (`pb_nojump_lits`) and falls back to the clause: 20 of 3 683 conflicts on QR48, 0 on costas, so the extension waits for a case that needs it) The jump: the highest level where the learned constraint forces a literal, for every literal kind (extend
      `pb_row_jump`), with its own counter when the computation cannot conclude (today that case is counted as
      "higher", which made the pilot's "never" meaningless).
- [x] D. (BAGUETTE_CDCL_STATS: pb_sole, pb_nojump, pb_nojump_lits, pb_declined, pb_clause_reasons, pb_ladder_reasons, pb_conflict_clauses; BAGUETTE_DIAG: the analysis's fallbacks by cause, genuine rows, steps) Counters under `BAGUETTE_DIAG=1`: analyses that learn, learned constraints that are clauses against real
      inequalities, fallbacks by cause, jump lengths.
- [x] E. (campaign e1 done 20:17, D-0328 section 5, D-0330: the loop is the free search's default, merged df74db16, gate 187 running; cost: worse incumbents on unfinished optimisations, share 0.43 / 0.39) Measure and decide the default. Arms on the 400 held-out instances (`bench/tuning/heldout.lst`), 300 s, with
      and without proof: today's default twice (the noise), the loop as it is, the loop with `BAGUETTE_PB_ONLY=on`.
      The rule is written in D-0328 BEFORE the runs: the loop with the single PB analysis becomes the default unless
      a proof is rejected or a loss reveals a bug (then fix it and run again); every lost complete answer is listed
      and explained. The default changes in its own commit ([AUTONOME] D-0330), the lanes are re-recorded in their own
      commit, a fresh-clone gate runs (scripts/README.md section 4), then the merge.
- [ ] F. Reasons richer than clauses, family by family: a function that computes the inequality an `Explanation.t`
      derives (the model rows' contents by id), then alldiff (Hall sets), gcc, cumulative (agent-cumul's stage 1 on
      `wave167-cumul` belongs here), linear's own derivations. First an inventory (a read-only agent is fine; verify
      two or three of its conclusions by hand). Each family measured on the new default.
- [x] G. (all six relaunched or handed over by 2026-12-05 02:25; results to merge as they come) Push the fix onto every paused branch: merge main into `wave166-lns`, `wave167-cumul`, `wave168-defaults`,
      `wave169-holes`, `wave170-gc`, `wave172-calib`, resolve the conflicts, and re-scope each task (its measurements
      are redone on the new default; the PB gate's question changes now that every conflict is analysed in PB; the
      OCaml runtime parameters depend on the heap profile, which PB learning changes). Relaunch them as agents, two
      or three at a time, each with its D-number reserved and a brief that says what changed and why.
- [x] H. (D-0331, agent-series6, merged 6f0d5fbd, gate 192 running: 514 verified with proof against 474, sum 14 761 against 13 810; 582 / 16 429 without proof; elitserien regression handed to agent-lns2) A Challenge series on the new default, both arms (with and without proof), on a node chosen by its load
      (fataepyc-04 only if free), README and `bench/series/HISTORY.md` regenerated.
- [ ] I. The summary for the user at the top of `## Handoff notes` in WORKLOG.md, in French, without project jargon:
      what changed, the numbers with their context, the [AUTONOME] decisions, the most consequential first.

## Findings while running (newest last)

- 2026-12-04 17:00. Default `BAGUETTE_PB_SLACK=level0` reads a literal nothing falsifies as falsified at level 0, so a
  row looks conflicting at every level and the criterion stops after one elimination. Under PB_ONLY the true slack is
  forced (`pb_only` argument of `Pb_analysis.analyse`).
- Decision literals left several rungs of the decision variable at the conflict level (`No_pivot` on 997 of 1 176
  costas conflicts): a weaker rung than an entry's bound is now resolved through the ladder clause `p \/ ~claim`
  (`Pb_analysis.is_bound_claim`), read AFTER the entry (`prepare ~clause:true`).
- Cost, not correctness, is the problem. costas 14 (first solution): default 2.2 s; loop 3.3 s; PB_ONLY step A 15 s
  (605 conflicts against 1 535); step B no answer in 100 s. QR48: loop 6.6 s / 16 349 conflicts; PB_ONLY 14-22 s /
  3 153-3 683 conflicts. Profile of costas under step B: the learned PB row's propagation (`Pb.status_at`,
  `Pb.snapshot`, `Store.get`) about 45 %, every pass reads every term; the analysis 118 eliminations a conflict with
  rows of 336 terms on average. Probe `/scratch/arthur/cdcl/probe1` (40 held-out instances, 120 s, no proof,
  binary `bin/main-B2.exe` md5 51a3a726): see its summary.txt.
- 2026-12-04 17:45. The two changes are decided apart (D-0328 section 3): the jump (`--cdcl` as it is, clause plus
  the PB row beside it) is measured now on the 400 held-out instances, campaign `/scratch/arthur/cdcl/e1` (arms D, Db,
  L, both modes, binary `bin/main-E1.exe` md5 36066a91 = commit cf222a11, launched 17:24, about 4 to 5 h). E1 was
  validated first: `dune runtest --force` no failure (peak 180 MB), the free model lanes under D, L and L+PB_ONLY
  317/317 each, proofs verified (`/scratch/arthur/cdcl/valid`, `pbonly/E1*.log`). The diff lane on `main-B7`
  (`/scratch/arthur/cdcl/difflane/B7.log`) checks that the default search did not move a byte.
- PB_ONLY cost work since: `Pb.grouped_quiet` (rows with ladder groups: one domain read per variable, two binary
  searches) and `Pb.quick_quiet` (rows without groups: stop reading once non-false terms reach degree + largest
  coefficient), same answers, BAGUETTE_DEBUG cross-checks. QR48 21.9 -> 15.7 s, tpp 90 -> 40 s, same conflicts; the
  loop with clauses does 6.6 s and 7 s. QR48 shows the PB rows' strength: 3 683 conflicts against the clause's 16 349
  (weakening every non-falsified literal at the end of the analysis, tried and reverted, gives 16 002). What is left
  is the cost of propagating learned PB rows: every bound change of any variable of a row wakes it (QR48: 65 % in the
  quiet checks, 12 % in delivering wakes). The next lever is a real watch scheme for PB rows (wake only when a watched
  literal is falsified, watches summing to degree + largest coefficient), a task of its own.
- 2026-12-04 18:00. Watched propagation of learned PB rows (`BAGUETTE_PB_WAKE=watch`, commit b22991d6): a watch SET
  per instance in the engine (`Propagator.inst_watch_set`, `Engine.sync_watch_set`), sorted distinct slots handed
  by the row, used for rows WITHOUT ladder groups. QR48 under PB_ONLY 13.4 s (default wake 15.7, loop with clauses
  6.6). Rows with groups keep `grouped_quiet`, which is still half of tpp's run: the next step is a GROUP-level watch
  (a watched group records its non-false sum; the advisor asks whether it fell). Beyond propagation, the analysis
  itself costs 7.3 s on tpp (22 eliminations a conflict over rows of about 200 terms, most of them ladder rungs):
  rows written over integer terms (a variable's run of rungs as one term with a range of thresholds) is the
  redesign that would remove both costs. PB_ONLY stays a switch until then; candidates for a dedicated agent.
- 2026-12-04 18:10. Campaign e1 at 91 of 400 instances: the loop loses 4 complete answers and gains 1 without
  proof (3 lost with proof), best-objective share 0.41 on unfinished optimisation instances. The losses are the
  RE-DESCENT, not a bug: on network_50 the loop jumps up to 940 levels, undoes about 1 300 trail entries a conflict
  and takes 150 decisions a conflict against 8.5 under dfs (619 conflicts in 60 s, no solution, where dfs proves the
  optimum in 10.8 s); every assertion checked holds (614/614). The remedy that keeps the full jump is to make the
  re-descent cheap (trail saving, Hickey and Bacchus SAT 2020: keep the undone segment, replay it when the same
  decisions come back), not a threshold on the jump (the user, 2026-12-04). Decide on the full campaign.
- 2026-12-04 18:30. `BAGUETTE_JUMP_REUSE=on` (wave171-cdcl, not committed yet when written): keep the levels the
  order would take again (annotation runs: one level back; activity runs: van der Tak's rule), no threshold. It
  removes the re-descent (network_50: 3 nodes a conflict instead of 150) and keeps QR48 7.6 s, tpp 7.4 s. The losses
  remain, and isolating them shows the STRATEGIES tuned on dfs at work: network_50 is solved by the loop with
  `--restarts none` or `--search annotation` (1 809 and 1 815 conflicts) and not with the default alternation +
  Luby; mondoku likewise (1 958 conflicts without restarts); on-call-rostering is proved by dfs in 13 354
  conflicts and by no loop variant in 60 s (not explained). Next campaign after the default: the strategies on the
  loop (restarts, orders, reuse, the activity bump of every variable the analysis met, as VSIDS does).
- 2026-12-04 20:20. e1 complete: complete answers 111 / 111 / 111 (D, Db, L) without proof, verified 93 / 92 / 95 with
  proof, time 0.88 / 0.96 where both complete, best objective on unfinished optimisations L better 48 / worse 81
  and 44 / 95. Rule of D-0328 met; D-0330 decided; merged at df74db16; gate 187 running (`/scratch/arthur/gate187.status`).
  Campaign s1 (D-0329, strategies on the loop, 4 000 runs, binary main-DEF2 md5 60d9cc2c, `/scratch/arthur/cdcl/s1`)
  launched 20:18. Step G (relaunch the paused tasks, briefs in
  `/cluster/arthur/baguette-results/cdcl-pb/briefs.md`) after gate 187 is green.
- 2026-12-04 20:50. Gate 187 green (WORKLOG), main pushed to GitHub (2caa2b78). Step G started: agents relaunched on
  the new default with the briefs of `/cluster/arthur/baguette-results/cdcl-pb/briefs.md`: agent-lns2 (M19-config-T20,
  D-0320, the guide, first suspect of the incumbent cost), agent-holes2 (M25-gap-T4, D-0325), agent-cumul2
  (M25-gap-T3, D-0321/22/27). Each capped at 12 runs while s1 runs, 30 after. Still to relaunch when s1 is done:
  agent-defaults2 (M19-config-T22, M11-complexity-T25), agent-gc2 (M21-memory-T5), agent-calib2 (M17 calibration).
- 2026-12-05 02:25. Campaign s1 done (D-0329 addendum): nothing replaces the loop's strategies (no restarts and the
  annotation alone lose 22 to 42 answers; keeping the levels the order would redo improves incumbents, share 0.57
  with proof, and loses 6 answers without proof: stays a switch). Relaunched agent-defaults2 (D-0323, D-0324) and
  agent-gc2 (D-0326). wave172-calib is finished work, handed to agent-series6, which runs the Challenge series after
  D-0330 on fataepyc-04 (idle), D-0331, both arms (step H). Five measuring agents + the series agent now run.
- 2026-12-05 (agent-cumul2 done). D-0321/D-0322/D-0327 on the new default: cumulative's capacity row reaches the
  PB-only analysis only (`BAGUETTE_CUMULATIVE_ROW=auto`, default bytes unchanged; it lost answers on the clause path);
  edge-finding is the default (`BAGUETTE_CUMULATIVE=ef`: 17 against 14 complete without proof, 16 against 11 verified,
  nothing lost on 42 held-out instances and 9 guards; on a 139-instance study set +6 complete and faster, incumbents
  worse 20 / better 10). Stage 3 (checkpoint model) is a design and a checked prototype. Merged 4d513bad, gate 188
  running. A Challenge series is owed after it (combine with the next merges).
- 2026-12-05 05:00. Gate 188 green (cumulative), main on GitHub (47a7a0c5). Step F started: agent-hallrows (D-0332)
  makes alldiff then gcc hand their counting inequalities to the PB-only analysis through cumulative's `row_query`
  pattern, measured under BAGUETTE_PB_ONLY with and without the rows. The PB-only cost work (group-level watch,
  integer terms) waits for agent-defaults2 to release pb_analysis.ml.
- 2026-12-05 09:00. agent-holes2 done (D-0325): removed values behind BAGUETTE_HOLE_FACTS (values, intervals), not a
  candidate on the held-out set (-5 / -2 net), large gains on black-hole and open_stacks (intervals); default
  byte-identical. Merged 6faf95f4, gate 189 running.
- 2026-12-05 10:40. Gate 190 green (D-0325 merged; gate 189 had failed on a blank line), main on GitHub (097f5472).
  agent-pbwatch launched (D-0333): a group-level watch for learned PB rows, the first of the PB-only cost items.
  Running: agent-lns2, agent-defaults2, agent-gc2, agent-hallrows, agent-pbwatch, agent-series6 (fataepyc-04).
- 2026-12-05 12:10. agent-hallrows done (D-0332): alldiff and gcc rows for the PB-only analysis behind
  BAGUETTE_ALLDIFF_ROW / BAGUETTE_GCC_ROW, used on 99.7 % of offers, learned rows more than a clause 0.43 -> 0.73,
  not a candidate by its rule (cost of longer rows; costas 14 guard under `tight`), gcc alone favourable (+2, -0).
  Merged 6a94873b, gate 191 running. What decides PB-only now is the length of learned rows: integer terms.
- 2026-12-05 20:30. Merged and gated since 12:00: D-0332 (gate 191), D-0331 the series (gate 192), D-0326 (gate 193),
  D-0320 lns3 + budget 15 by default (gate 194, rcpsp_12 re-recorded where it combines with D-0322), D-0333 (gate
  195), D-0334 the live heap reading by default (gate 196), D-0323/D-0324 no change (gate 197 running). Running:
  agent-series7 (D-0335, the series after D-0320 and D-0322, fataepyc-04), agent-trailsave (D-0336, M19-config-T25),
  agent-intterms (D-0337, M19-config-T24). Two agents had to be resumed after waiting hours on notifications that
  never came (memory: project-state traps).

- 2026-12-05 23:10. agent-intterms done (D-0337): integer terms behind BAGUETTE_PB_TERMS=int, 0.825 / 0.853 of the
  instructions a conflict, costas 14 solved, not adopted by its rule on one codes instance run on a slower node.
  Merged 26b11ece; gate 198 failed make check's width lint on `~lo:mlo ~hi:mhi` (a segment, not a domain), fixed in
  1223411c, gate 198 relaunched. agent-pbcost launched (D-0338): settle D-0337's failed criterion, cut the remaining
  per-conflict cost, then the single PB analysis measured as the free search's default on the 400 held-out
  instances, both modes, codes as guards. Running: agent-trailsave (D-0336), agent-series7 (D-0335), agent-pbcost.
- 2026-12-06 03:45. agent-trailsave done (D-0336): trail saving behind BAGUETTE_TRAIL_SAVE, off by its rule (121 vs
  126 complete, 99 vs 102 verified). Merged 49340803, gate 199 green. The gap ledger's baseline on the loop
  (base-49340803): core 31/109 (22 before), codes 6/6, but 9 answers lost, 7 of which come back under --no-cdcl alone
  (soccer SAT 8 s under dfs, no solution in 300 s on the loop after 43 487 conflicts; both mario with no incumbent).
  agent-target launched (D-0339, M19-config-T3): the mechanism, then target and best phases, the jump kept whole.
  Running: agent-pbcost (D-0338), agent-target (D-0339), agent-series7 (D-0335).
- 2026-12-10 09:30. The weekly usage limit stopped this session and agent-target and agent-series7 from 2026-12-06 05:00
  to 2026-12-10 09:00. Meanwhile laptop sessions merged D-0340 (gates 200, 201) and wrote up D-0335 (536 verified, 610
  complete). agent-pbcost had finished (D-0338: PB_ONLY not the default, 127 vs 147 and 104 vs 127, qr72 lost; int
  terms the PB_ONLY form): merged b21e65b3, gate 202 running. agent-target's campaign tg1 had completed (T net -6/-9,
  R -9/-10, neither a default); resumed to write D-0339's results. Launched agent-pbclause (D-0341: the PB analysis's
  clause at least the 1UIP clause, then PB_ONLY again) and agent-pbwake2 (D-0342: learned PB rows' propagation under
  the default, 52 % of soccer's samples).
- 2026-12-10 12:45 (the user, back for questions: "les clauses sont incluses dans le PB, il fallait juste adapter les
  algos optimisés de clauses au PB"; are the long jump's losses a lack of nogoods or too weak explanations?). Two
  findings from the code. (1) Under PB_ONLY a learned row that is a clause is registered by
  Search.register_learned_pb as a generic Pb.Learned_pb (no watches, woken on every bound move), where the clause
  path's 1UIP clause gets Clause.Learned_clause's two watches: sent to agent-pbclause (its uip vs uiprow arms isolate
  it; make a clause row a Learned_clause instance). (2) Retention (`tiered`, D-0226) and minimisation (`off`, D-0241,
  D-0301) were chosen under dfs and never measured again since D-0330. Campaign /scratch/arthur/nogood-test (leader
  PID in leader.pid, run PIDs in pids): the 7 ledger losses --no-cdcl recovers, binary base-49340803 (md5 b9fbad78),
  arms def / keep (BAGUETTE_RETENTION=keep_all) / minrec (BAGUETTE_MINIMISE=rec) / both, 300 s, no proof, 28 runs on
  fataepyc-06. Read it against bisect-49340803's def and nocdcl.
- 2026-12-10 13:05 nogood-test done (one run each, same binary). soccer: default none in 300 s (37 676 of 44 587
  learned evicted), keep_all solution in 24 s, minimise rec 96 s, both 245 s. test-scheduling: rec optimum in 73 s
  (default 19 solutions, no optimum). network: rec optimum at 298.7 s. mario 1 and 2: 24 to 30 conflicts in 300 s in
  every arm. skill-allocation and is: unchanged. Launched agent-nogoods (D-0343, wave185-nogoods, fataepyc-04): the
  400 held-out instances, both modes, arms L, Lb, K (keep_all), M (rec), KM, D-0338's rule. A default change waits for
  D-0341's merge (bin/main.ml and learn.ml are agent-pbclause's).
- 2026-12-10 15:25 agent-pbwake2 done (D-0342): watch and keyed fail rule (i) (net -5/-2 and -5/-3), default
  unchanged; keyed (same search as watch, 0.92 to 1.00 of its instructions) behind its switch. Merged 1a3327bc, gate
  204 running (clone baguette-gate-20261210c). Stopped three orphan wait loops of agent-holes2 (since 2026-12-04, on
  dead campaigns holes1 and holes2) at the user's request.
- 2026-12-10 16:05 agent-pbclause done (D-0341): stop and jump by group, clause rows equal the 1UIP clause; P's form
  `uip` then `rowclause` built (clause rows carried by clause.ml); campaign net -17 / -20 (D-0338 -20 / -23), 2.28x
  instructions per conflict, 5 checker timeouts with proof. Not the default. Merged 3bcbe21a, gate 205 running (the
  first wait loop read setsid's parent PID; gate205.pid now holds the script's). Launched agent-pbcost2 (D-0344,
  wave186-pbcost2, fataepyc-07 then 06): the cost per conflict, the checker time, then P again as the default.
- 2026-12-10 16:45 agent-pbcost2's Bash call hung 24 min on setsid'ed perf children (all 7 runs exit 255, perf -m too
  large): TaskStop, resumed with the cause. agent-nogoods done (D-0343): no arm passes, tiered and off stay; rec +3 / -4
  (floor 1 / 2), 7 of its 12 proof losses the trajectory-fragile puzzles. Merged db88aac3, gate 206 running. Decided
  [D-0345, agent-seed, wave187-seed, fataepyc-04]: BAGUETTE_SEED (seeded tie-break of the activity order and the guide's
  LNS), seeds 1 to 3 on the held-out set as the trajectory floor, the proposed rule, then D-0343's arms re-read.
- 2026-12-10 20:45 agent-pbcost2 done (D-0344): P's conflict 3.9x L on qr72 and 6.1x on hrc (8.0 and 10.5 before),
  nine changes, eight byte-identical; one `pol` per learned row cuts veripb (25_04 273 s to 37 s). Campaign on
  fc6d7870 (changes 1 to 3 only): net -17 without proof, -9 with (D-0341 -17 / -20), qr72 bags lost; not the default.
  Merged 6f5be9f5, gate 207 running. Launched agent-pbcost3 (D-0346, wave188-pbcost3, fataepyc-06/07): counting
  propagation for rows watched over most of their terms and a dense working row (D-0344 s7 items 1, 2), then P's
  campaign on the head. Left for later: the default's PB rows beside the clause still write a line a step (D-0344 s7
  item 5), one `pol` there changes the default's proof bytes. agent-seed's campaign at 3 794 / 4 000.
- 2026-12-10 21:30 agent-seed done (D-0345): BAGUETTE_SEED (activity's last tie-break, the LNS seed; unset
  byte-identical); three seeds give net -7 / -4 / 0 without proof and -7 / -2 / 0 with; floor nb 7, m 0.121 / 0.126;
  re-read, rec and keep_all fail in both modes, defaults stay. Merged 7fd26b84, gate 208 after 207. agent-pbcost3 is
  told by its brief to add the seed arms to its campaign since D-0345 is on main.
- 2026-12-11 00:10 agent-pbcost3 done (D-0346): counting propagation (BAGUETTE_PB_WAKE=count, a search change) and a
  dense working row (byte-identical); P's conflict 1.34x L with proof (1.62), 1.62x without (2.17); campaign net -16 /
  -7, qr72 bags lost, not the default; with proof within D-0345's floor. Merged 13ba8215, gate 209 running. Launched
  agent-pbcost4 (D-0348, wave190-pbcost4): the learned rows' memory and GC, the counting asks, clausal analysis, then
  a campaign with seed arms on both sides (D-0347's rule on means if final). agent-recseed's campaign ends ~01:00.
- 2026-12-11 01:10 agent-recseed done (D-0347): rec over four draws a side, time 0.873 / 0.882 (intervals below 1),
  net +3.25 / -0.50, share 0.554 / 0.548, fails the rule on means (time a veto only). Merged cd6e0188, gate 210 running.
  Decided [D-0349]: a speed gain with no measurable loss is worth a default; the rule that says so is written before a
  confirmatory campaign on fresh seeds S4 to S6 (agent-recseed resumed, launches after agent-pbcost4's campaign,
  ~05:30, which holds 90 of the 92 slots on 04, 06 and 07 now).
- 2026-12-11 06:50 agent-pbcost4 done (D-0348): changes A to E byte-identical in both arms; B1 (a row's arrays built
  from a young block forced a whole minor collection per row over 256 terms) also speeds L; P's conflict 1.58x L
  without proof, 1.33x with; campaign on means of four draws a side net -16.25 / -7.50 (floor 3.5), qr72 bags lost by
  every draw, not the default. Merged 54b29532, gate 211 running. agent-recseed's confirmatory campaign (D-0349) runs
  on fataepyc-04 since 06:30 (~4.5 h). agent-pbcost4 resumed on D-0350 (wave192-pbcost5): P's degree-1 case as the
  clause walk (the user's "adapt the clause algorithms to PB": sudoku 1.30x, pentominoes 1.06x), the counting asks
  answered by the engine (qr72 3.11x), the gap on costas (4.05x) and hrc (2.46x); a campaign only if a held-out
  sample's price of a conflict falls by 10 % or more.
- 2026-12-11 12:00 agent-recseed done (D-0349): rec on fresh seeds S4 to S6 passes the speed rule in both modes (time
  0.898 / 0.907, one-sided bounds 0.998 / 0.999, the with-proof one at the boundary; net +2.67 / -1.00; share 0.541 /
  0.535; no rejection, no new stop). Merged ab89ca68 with the default commit 4e0d2800 and the re-record de9aaf9d; module
  maps fixed (885f91f3); gate 212 green (41 proof artefacts differ as intended). agent-pbcost4 told to rebase D-0350 on
  the new L. Challenge series owed: agent-series8 (D-0351, wave193-series8) on fataepyc-04, D-0335's settings.
- 2026-12-11 16:30 agent-pbcost4 had hung 7.7 h on one Bash call (06:49 to 14:30, nothing running); stopped and resumed.
  D-0350 done: P's clause case as the clause loop (BAGUETTE_PB_CLAUSE=walk|walkrow, a switch): P = L where every reason
  is a clause, but the 40-instance held-out sample's P/L rises (1.267 to 1.353), so not the form. The sample says P/L a
  conflict after D-0349 is 1.267 without proof and 0.996 WITH proof (the seven said 1.74 / 1.05). Merged 93379c63, gate
  213 running. agent-pbcost4 resumed on D-0352: where P's answers are lost, price or search, instance by instance.
- 2026-12-11 21:40 D-0352 done and merged (709192df, gate 214 running): P's net loss is all price (pbcost4 -76 price
  +11 search without proof, -40 +6 with), the price grows with the counted rows alive (hrc 28.8 to 67.9 M a conflict
  from 8k to 48k nodes, L 16.3), so fixed budgets understate it. Change G (BAGUETTE_PB_PROPAGATE_MAX, a switch): Q = P
  with cap 50, campaign pbcost6 net_bar -4.00 / 0.00, time 1.363 / 1.118, both qr72 bags lost with proof (rows of 79
  terms), (f) holds: not the default. Next lever (D-0352 section 7): the counting's price (engine-side counter or a cap
  on counted occurrences), then the bits rows' list path. Step F still waits on P/Q being cheap.
- 2026-12-11 21:50 agent-pbcount launched on D-0353 (the late price: the counting that grows with the rows alive,
  measured at several budgets, then RoundingSat's per-row hybrid of watched and counted rows, a retention bounding the
  counted terms alive, or the engine-side counter, as the numbers say). D-0351 merged (ab469d14): series after D-0349,
  545 verified / 642 complete (536 / 610 before), no rejection; road-cons up to 12x slower under rec, four proofs over
  the checker's 64 GB. agent-roadcons launched on D-0354 (that cause and its fix). Gate 215 after gate 214.
- 2026-12-11 23:35 D-0353 merged (40ab62aa, gate 216 running): the late price at 1/3/6 times the sample's budgets, P/L
  1.267/1.463/1.533 and Q 1.094/1.175/1.187 without proof; BAGUETTE_PB_COUNT_OPEN and BAGUETTE_PB_HYBRID (switches)
  take half of P's late growth (1.404 at b6) but leave Q at 1.167, under the 15 % condition: no campaign. What keeps Q
  above L is the analysis on rows with bits terms, which grows along a run (kidney 12.2 to 30.5 M). agent-pbbits
  launched on D-0355 (that list path, or bits rows on the integer loop). agent-roadcons (D-0354) still running.
- 2026-12-12 02:00 D-0355 merged (ee636c99, gate 217 running): bits rows on segments and static reason rows cached,
  byte-identical; Q/L at b6 1.063 without proof, 1.008 with; C = Q + open + hybrid 1.048 / 1.001, the launch condition
  missed by 0.001 with proof. Orchestrator's [AUTONOME] decision (in D-0356): launch the campaign anyway (the condition
  was a cost gate), D-0352's rule with C for Q plus (f), and a PARITY clause (net >= -nb_M, share >= 0.45, time <= 1.05
  with upper bound <= 1.15, (d), (e), (f), no codes lost, in both modes) written before the runs, by the user's
  direction. agent-pbcamp (D-0356) runs it; agent-ip7 (D-0357) fixes the counting row's I-P7 decline under P.
- 2026-12-12 03:50 D-0357 merged (4d2a8483, gate 218 running): a counting record tagged with the walk's start survived a
  backjump to the first of branch_assign's two levels; now tagged with the last trail position its count read. Touched
  P (from 257 nodes on lot-sizing) and P + open + hybrid, not Q or C (C's bytes equal at b1 with proof on the sample;
  2 kidney instances differ by a few propagator runs at b3/b6 without proof, same conflicts). Campaign pbcamp at half.
- 2026-12-12 04:40 D-0354 merged (aa7dedac, follow-up 491b665c, gate 219 running): road-cons's loss under rec is the
  activity bump (the minimised clause credits 31-69 % fewer variables), not the price; BAGUETTE_BUMP=cut repairs it but
  its seeded campaign on the 400 gives worse incumbents (share 0.453 / 0.478): a switch. A bump set in between (MiniSat's
  every variable the analysis meets) waits for pbcamp's verdict, since under C the PB rows give the bumps.
- 2026-12-12 05:30 D-0356 merged (9137c00a, gate 220 running): campaign pbcamp, C vs L, net +1.25 / +2.50, share
  0.485 / 0.496, time where both finish 1.226 [1.102, 1.373] / 1.052 [0.948, 1.169], both qr72 bags lost in both modes,
  X2_q48 orbit e1 instances gained: not the default (rule and parity both fail on time). C is level on answers for the
  first time. Step F resumed under C: agent-richrows (D-0359) re-measures D-0332's alldiff and gcc rows and cumulative's
  under C, then element's row if rows pay. agent-pbqr (D-0358) decomposes pbcamp's time where both finish, then the qr72
  bags' counting.
- 2026-12-12 06:43 D-0358 merged (e29d594e, gate 221 running): pbcamp's time where both finish is 78 % price, on short
  runs and the is family; the analysis keeps rows it holds (byte-identical); C' = C + BAGUETTE_PB_MAX_TERMS=50, sample
  price 0.91-0.95 of L's without proof, step-1 set 1.83 to 1.34, qr72 u1 4/4, def 2/4 and 1/4. agent-richrows told to
  use C' if its runs had not started. agent-pbengine (D-0360) on the counting asks (qr72 def, amaze), agent-pbsearch
  (D-0361) on the extra conflicts (costas 15, solbat, bacp, l2p, perfect_square; the bump set is a suspect after D-0354).
- 2026-12-12 07:52 D-0359 merged (af49a9da, gate 222 running): step F under C, every family's reasons enter C's
  analysis; alldiff tight +2.50 / +1.00 (passes without proof, at the floor with), gcc tight -1.00, cumulative's row
  costs perfect_square 57; no row pays in both modes; element's row a checked patch. agent-pbengine resumed after a hung
  Bash call (40 min, foreground sleep after rm -f on a glob). agent-cumrow (D-0362) explains perfect_square 57 and
  commits element's row behind its switch. Next candidate = C' + D-0360 + D-0361 levers, then rows measured on it.
- 2026-12-12 08:04 D-0361 merged (d89648cd, gate 223 after 222): C' loses conflicts to the cap 50, clause rows weaker
  than the minimised 1UIP clause (65 %) and the PB row's bump set; BAGUETTE_PB_CLAUSE=loop: C'' step-1 conflicts 1.060,
  time 1.183 (condition 1.15): no campaign. Caps 100 under loop: conflicts 0.993, price 1.22. agent-pbengine told the
  candidate is C'' + caps 100 + its counter. Note: the default L learns a PB row beside its clause on some conflicts.
- 2026-12-12 08:41 D-0362 merged (80ec0337): perfect_square 57's loss is one trajectory (the seed does not move it),
  the row's cost was Cumulative_energy.resolve's eager rungs, now lazy (byte-identical, speeds L too); element's row
  behind its switch. D-0360 merged (815d27a4): counting rows in one array and one shared undo log, byte-identical, 9-15 %
  fewer cycles on qr72; qr72 def with proof still 2 of 4. Gate 224 covers both, after gate 223. agent-qr72 (D-0363) on qr72
  def with proof; agent-pbwhere (D-0364) measures C' and C'' on pbcamp's both-finish instances; then the next campaign.
- 2026-12-12 09:59 D-0364 merged (608911f4, gate 225 running): on pbcamp's both-finish instances (130 / 105) C'/L time
  0.994 [0.883, 1.103] / 0.965 [0.875, 1.072], C'' 0.982 / 0.965 (pbcamp's C 1.226 / 1.052): parity. A campaign on the
  400 would likely pass time and be decided by qr72 def with proof (2 of 4) and the net. Next: the campaign of C' (with
  agent-qr72's lever if it reaches 3 of 4) once agent-qr72 reports; rows (alldiff tight, element) on top afterwards.
- 2026-12-12 10:39 D-0363 merged (b90dd4ed, gate 226 running): the engine answers a counting unit cell's ask from a
  dense table (byte-identical); qr72 def with proof 4 of 4 under C' (205-277 s). agent-pbcamp2 (D-0365) launched: the
  seeded campaign of C' against L on three nodes, D-0356's rule with the parity clause, runs only after gate 226 is green.
- 2026-12-12 13:36 D-0365 merged (2ede85a8, gate 227 running): 6 768 of 6 768 runs, 963 proofs VERIFIED, none rejected.
  C' beats L in both modes (net +6.25 / +5.00, share 0.543 / 0.515, time 0.988 / 0.970), (f) and (p1)-(p5) hold, but
  qr72 def with proof is 2 of 4 against 4 of 4 (about 2 % short at 300 s, load 78): the codes-lost rule refuses the
  default, nothing changed. Every C' loss is search; qr72 is where C' pays 1/0.63 of L's time a conflict. Decision
  (orchestrator): byte-identical speed-ups of C' a conflict on qr72 (D-0366, agent-qrspeed, resumed agent-qr72), then a
  NEW full seeded campaign on that binary (D-0367, the same rule word for word); a re-measurement of qr72 alone does not
  stand in for it, because a faster binary moves every instance near the limit. Rows (alldiff tight, element) after.
- 2026-12-12 13:40 agent-rows2 (D-0368) launched beside it on fataepyc-04 and -07: the rows measured on C' instead of C
  (all_different tight, cumulative's row off, element's row ported behind its switch), D-0359's rule with C' for C, so
  that D-0367's candidate set (C' alone, or C' and C' plus rows) is chosen from numbers taken on C'.
- 2026-12-12 15:11 D-0366 merged (03dbb03f, gate 228 running): byte-identical, C' 0.918 of main's cycles a conflict on
  qr72 def with proof and 0.942 without (L gains too, the trace lines' claim index filled only when read); campaign
  binary `fin` b8691741. agent-proofspeed (D-0369, resumed agent-qrspeed) launched on fataepyc-06 for the proof path's
  byte-identical costs (writer's tag table, validate_lit's interning, retention's closures). D-0367 waits for gate 228
  and for agent-rows2's verdict (its campaign holds fataepyc-04 and -07), then runs on the three nodes.
- 2026-12-12 16:19 gate 228 green (D-0366). D-0368 merged (50275b5e, gate 229 running): no richer row passes under C'
  (all_different tight under its floors and slower with proof, cumulative's row neither way, element's row under its
  floors with two heap stops a draw from its push log; the cap 50 gives up two analyses in three on those instances
  before any row is read). agent-pbcamp3 (D-0367, agent-pbcamp2 resumed) launched: C' alone against L on main after
  D-0366, the same rule word for word, fataepyc-04 and -07 at once and -06 once gate 229 and agent-proofspeed free it.
- 2026-12-12 16:27 D-0369 merged (b13667fc, gate 230 chained after gate 229): of the three proof-side targets none paid
  (the tag table's hash on ids is already as good as open addressing, the name cache saves instructions and no cycles,
  retention's wrapper is pinned by test_retention); kept: a fresh id added with `add`, L with proof 0.978 on qr72 and
  0.988 on the sample, C' unchanged. Not in D-0367's binary, which needs no change for it. pbcamp3 takes -06 after gate 230.
- 2026-12-12 20:17 D-0367 merged (857bb093): pbcamp3 6 768 of 6 768 (binary b8691741, 968 VERIFIED, none rejected),
  C' beats L in both modes (net_bar +5.00 / +5.25, share 0.538 / 0.515, time_bar 0.989 / 0.970), (f) in both, no codes
  instance lost (qr72 def 3 of 4 against 4 of 4): C' is the free search's default (7866f67f, its own commit; diff lane
  re-recorded bab09df0; module maps 8b47069c). Gate 231 running. agent-series9 (D-0370) launched: the owed Challenge
  series on fataepyc-04, its runs wait for gate 231. Owed next, under C': minimisation, retention, the bump (road-cons),
  the PB gate, lns3, restarts, the cap 50, the richer rows on a larger cap, element's push log (D-0367 section 6).
- 2026-12-12 20:45 gate 231 green (857bb093, binary 15b6deee, fixed-search artefacts identical, diff lanes equal the
  re-recorded references). agent-relearn (D-0371) launched: the learning settings measured again under C', on -07 and -06.
- 2026-12-12 20:50 agent-elemlog (D-0372) launched; 22:26 merged (385bef4f, gate 232 running): element's push log one
  flat stack per store holding only the live pushes, switch off byte-identical, switch on the same bytes on 140/140 in
  both modes; stable-goods s-d19 9.64 to 1.89 GB, table-layout p1000_m20 10.85 to 0.71 GB, both now run 300 s.
- 2026-12-12 22:53 gate 232 green. agent-dbgfix (D-0373) launched; 23:26 merged (3345869a), gate 233 green 23:53: test_pb's
  D-0338 check caught a sound over-eager watch cut on repeated literals (random draws only), fixed; test_retention's checks
  counted the I-P2 debug re-run. agent-dbgfix continued (D-0374) on test_analysis, test_engine, test_prop under debug.
- 2026-12-13 00:27 D-0374 merged (7fe9d961), gate 234 green: five defects in the tests, none in the solver; the unit suite
  is clean under BAGUETTE_DEBUG=1, and the gate scripts now run it.
- 2026-12-13 00:29 agent-defspeed (D-0375) launched. 01:32 two agents found stuck on a Bash call that hung in the harness with
  no process behind it (agent-relearn since 22:05, agent-defspeed since 00:31): stopped and resumed from their transcripts.
  agent-relearn's pilot (2 128 runs) picked two candidates, the bump `cut` and BAGUETTE_PB_CLAUSE=loop; its campaign of
  10 152 runs goes on -07 (88) and -06 (76) once its rule is pushed. Check agents' last transcript timestamp, not only
  ListAgents, when nothing of theirs runs.
- 2026-12-13 02:31 agent-relearn stuck again from 01:32, on `rm -f campjobs/*` (agent-defspeed's hang was `rm -f prof0/*`):
  a Bash call with `rm` over a glob seems to wait on a check that never returns for a subagent. Stopped and resumed,
  told to use `find -delete` or a new directory. agent-series9 ended its turn at 00:45 with no live waiter, its run on
  -04 goes on (rows A 757, C 804 at 02:30): the orchestrator waits on the run's EVENT file and resumes the agent then.
- 2026-12-13 02:54 D-0375 merged (`8d3f27f0`), gate 235 green at 03:28. agent-defspeed resumed on D-0376 (its four
  cross-session requests). agent-relearn's campaign (10 152 runs) launched at 02:32 on -06 (76) and -07 (88).
- 2026-12-13 04:24 D-0376 merged (`d53b9d9a`), gate 236 green at 04:57. Series9 at 98 % at 04:40.
- 2026-12-13 04:59 step F's next item: agent-caprows (D-0377), the rows under both caps at 100 (D-0368 section 8
  item 3). Phase 1 the price at fixed budgets now (06 at 16 procs, 04 after the series); phase 2's seeded campaign waits
  for D-0371's default and the orchestrator's go with the base commit.
- 2026-12-13 05:24 D-0370 merged (`cf850266`): 555 verified with proof (545), 654 complete without (642). Gate 237
  (doc-only) waits for fataepyc-06's load to fall under 72 (gate237_when_room.sh, PID in gate237.pid).
- 2026-12-13 05:52 caprows phase 1 (4 284 runs at fixed budgets): caps 100 cost 1.06 / 1.045 instructions a conflict
  (cycles 1.09 / 1.06), a tail of instances where many long rows count (qr72 def 7.9x cycles); the rows change nothing at
  cap 50 and little at 100 (half the analyses still give up). Stage A (5 088 runs, the 212 family instances) launched on
  -04 on base a59cfaad before D-0371's verdict, by decision: rerun if D-0371 changes the default.
- 2026-12-13 07:04 gate 237 green (D-0370, doc-only). pentominoes 07, lost in series9's three editions: one seed-0
  trajectory; in pbcamp3's four draws L solves it 1/4 in each mode, C' 2/4 without proof and 0/4 with. Not chased.
- 2026-12-13 08:13 D-0371 merged (`c3cf940f`): BAGUETTE_PB_CLAUSE=loop the default by the parity clause; gate 238
  launched. caprows' stage A (base a59cfaad) is stale: stopped, to rerun on c3cf940f after gate 238 on -06 (76) and -07
  (88). agent-series9 resumed on D-0378, the Challenge series on c3cf940f on -04 after gate 238.
- 2026-12-13 08:42 gate 238 green. 08:44 series D-0378 started on -04 (binary c7086575); caprows' stage A rerun
  started on -06 and -07 (base c3cf940f, binary 603d73e4).
- 2026-12-13 10:32 af3ddd4b on main: --help gave BAGUETTE_MINIMISE's default as off (stale since D-0349).
  Help text only; gate 239 covers it.
- 2026-12-13 11:30 D-0377 merged (8730ea7c): neither cap-100 candidate passes stage A, no default changes. Gate 239
  launched 11:30 (covers af3ddd4b too). 11:31 agent-shortrow launched (D-0379, D-0377 section 7 item 2: the working
  row kept short instead of giving up at 50 terms). Series D-0378 merges after it ends, then gate 240.
- 2026-12-13 11:59 gate 239 green (main 8730ea7c, byte-identical, binary a9686826); github pushed.
- 2026-12-13 12:47 D-0379 merged (b2e44dcf): BAGUETTE_PB_SHORT off, no candidate passes; the lever: 75 % of the PB
  rows learned in place of the 1UIP clause do not imply it. Gate 240 launched 12:47. 12:48 agent-implies launched
  (D-0380, D-0379 section 9 item 1).
- 2026-12-13 13:16 gate 240 green (main b2e44dcf, byte-identical, binary b38f5187); github pushed.
- 2026-12-13 14:05 D-0380 merged (7a4452e8): 0.86 of the non-implying rows are the clause minimisation's doing;
  BAGUETTE_PB_IMPLIES off, every candidate fails D-0380's launch rule on one completion at the budget's edge. Gate 241
  launched 14:06. 14:06 [AUTONOME] D-0381: agent-implies resumed to run the seeded campaign of `minimise` (D-0356
  section 3's rule, parity clause), fataepyc-06 and -07.
- 2026-12-13 14:37 gate 241 green (main 7a4452e8, byte-identical, binary f641ebd6); github pushed.
- 2026-12-13 17:26 D-0381 merged (8a5a088a): `minimise` at parity but three codes instances lost, no default change.
  Docs and scripts only; the gate after series D-0378's merge covers it.
- 2026-12-13 17:27 agent-longprop launched (D-0382, D-0377 section 7 item 1: long learned rows propagated at a price
  that does not grow with their length, then the cap of 100 again), fataepyc-06 and -07.
- 2026-12-13 17:52 series D-0378 done; 18:03 merged (c7eb5373): 566 verified with proof, 665 complete without (D-0370
  555 / 654), free scores 15 522 / 17 295. Gate 242 launched 18:03 (covers D-0381 too). fataepyc-04 free.
- 2026-12-13 18:32 gate 242 green (main c7eb5373, binary f641ebd6 unchanged); github pushed.
- 2026-12-13 18:54 D-0382 merged (08c26d04): BAGUETTE_PB_PARTIAL off, the launch rule fails, no default change.
  Gate 243 launched 18:55. 18:56 agent-keycopy launched (D-0383, D-0382 section 7 item 1, byte-identical).
- 2026-12-13 19:24 gate 243 green (main 08c26d04, byte-identical, binary de13c81d); github pushed.
- 2026-12-13 20:01 D-0383 merged (802694e8, docs only): the key copy slower, reverted. Gate 244 launched 20:01. 20:02
  agent-proofcost launched (D-0384, the 2026-12-03 plan's item 5: the 73 answers series D-0378 completes without
  proof and not with).
- 2026-12-13 20:30 gate 244 green (main 802694e8, binary de13c81d unchanged); github pushed.
- 2026-12-13 23:06 D-0384 merged (b08afb70): the proof arm's extra time is CPU, never the disk; twelve byte-identical speed-ups of the proof side, with proof cycles 0.867 on 20 instances, without 0.994; the 73 at 1 200 s gain 6 vs 3 and 2 vs 2 verified. Section 7 item 1 (all_different's per-value rows on small scopes, 1.2 to 9 times faster at equal nodes, 16 of 16 verified) changes the .opb rows. Gate 245 running.
- 2026-12-13 23:09 agent-amorows launched (D-0385, worktree /scratch/arthur/wt-amorows, wave228-amorows from ccc043e9): a per-value rows rule for all_different chosen outside the held-out set, then D-0356's seeded campaign on the verified count, the default changed by the rule.
- 2026-12-13 23:10 agent-checkcost launched (D-0386, worktree /scratch/arthur/wt-checkcost, wave229-checkcost from c813e2a4, fataepyc-04): where VeriPB spends its time on the proofs at the one-hour check limit, then proof-shape changes behind a switch.
- 2026-12-13 23:35 gate 245 green (main b08afb70, new binary 7211158b, artefacts byte-identical, 393/393, 377/377, scaling ok); github pushed.
- 2026-12-14 02:14 D-0386 merged (50eef3c0): rup is 58 to 99.8 % of the check at the hour, 34 to 96 % of it re-checking clauses a backjump deleted; BAGUETTE_TRACE_REUSE verifies 10 of 25 against 1 but fails criteria 4 and 5, stays off. Gate 246 running. 02:15 agent-checkcost resumed on D-0387 (the dormant set bounded, wave230-dormant from ee26192f, fataepyc-04).
- 2026-12-14 02:19 D-0385 merged (0052dc42), [AUTONOME] default change: all_different's per-value .opb rows everywhere, by the parity clause (net_bar +1.75, share_bar 0.523, time_bar 0.939 [0.891, 0.982], no codes lost, 989 of 997 proofs verified, none rejected); search unmoved without proof. Gate 247 queued behind gate 246 (artefact differences expected on the alldiff models); a Challenge series is owed after it.
- 2026-12-14 02:43 gate 246 green (main 50eef3c0, new binary e3d2c223, artefacts byte-identical, 393/393, 377/377, scaling ok); gate 247 launched (main bafa1b8b, the D-0385 merge).
- 2026-12-14 03:11 gate 247 green (main bafa1b8b, new binary 979a294f; stdout identical on 318, 69 intended artefact differences on 37 alldiff/inverse/circuit models; 393/393, 377/377 against the re-recorded reference, scaling ok); github pushed. Next: the Challenge series owed by D-0385.
- 2026-12-14 03:12 agent-series11 launched (D-0388, worktree /scratch/arthur/wt-series11, wave231-series11 from b12325b7, fataepyc-07): the Challenge series after D-0385, both arms, D-0378's settings.
- 2026-12-14 05:43 D-0387 merged (7255b9b5), [AUTONOME] default change: BAGUETTE_TRACE_REUSE on with the relative cap (REL 500): S 11 of 25 verified within the hour against 1, K and K2 none lost, checks 0.572 / 0.647, solve 1.01 to 1.04, RSS 1.03 to 1.06. The branch lacked D-0385, so the diff lane's reference is re-recorded on the merged tree (rerec248, worktree /scratch/arthur/wt-rerec, branch rerec-248), then gate 248. Series11 (running on b12325b7) measures D-0385 without the pool; a series after D-0387 is owed.
- 2026-12-14 06:09 diff lane re-recorded on the merged tree (6e390974: 393 then clean 393 of 393, debug 377 then clean 377 of 377, every proof accepted; only proof hashes and rup line counts moved, 54 files). 06:10 gate 248 launched on 6e390974.
- 2026-12-14 06:38 gate 248 green (main 6e390974, new binary caf6ebfc; stdout, exit codes and .opb identical on 318, 72 intended .pbp differences; 393/393, 377/377, scaling ok); github pushed.
- 2026-12-14 06:39 agent-series12 launched (D-0389, worktree /scratch/arthur/wt-series12, wave232-series12 from f2b82a55, fataepyc-04): the Challenge series after D-0387, beside series11 on 07.
- 2026-12-14 12:39 D-0388 merged (62aa2120): series11 on fataepyc-07, 552 verified with proof (566), 647 without (665), 33 checks at the limit (23); search identical, the node ran at 0.88 of D-0378's nodes/s and VeriPB 1.13 times slower, so the drop is the node's; alldiff models 98 to 97 with proof. Gate 249 launched 12:39 (docs only).
- 2026-12-14 13:08 gate 249 green (main 62aa2120, binary caf6ebfc unchanged, artefacts byte-identical, 393/393, 377/377, scaling ok); github pushed.
- 2026-12-14 15:10 D-0389 merged (c0d9e214): series12 on fataepyc-04, 577 verified with proof (D-0378: 566), 664 without (665), 19 checks at the limit (23); 9 of D-0387's 25 S now verified; pool alone on the 1 205 models without all_different: check 0.61 in total, .pbp 0.80, solve 1.00, memory 1.025. Gate 250 launched 15:10 (docs only).
- 2026-12-14 15:12 agent-isfam launched (D-0390, wave233-isfam from 05a44198, fataepyc-07: the `is` family, solve side and VeriPB's slow watcher) and agent-proofcost2 (D-0391, wave234-proofcost2, fataepyc-04: D-0384 redone on the binary of D-0389, byte-identical speed-ups and the runtime's parameters).
- 2026-12-14 15:38 gate 250 green (main c0d9e214, binary caf6ebfc unchanged, artefacts byte-identical, 393/393, 377/377, scaling ok); github pushed.
- 2026-12-14 18:19 D-0390 merged (a8d49fe2), [AUTONOME] BAGUETTE_CITES=read by default, byte-identical: is instructions 0.374, fresh controls 0.937 (worst 1.0086); is checks still over the hour (VeriPB's falsified-literal vector on the bits objective row and element's 16 384-literal ladders); VeriPB hybrid patch proposed, not sent (user's decision); cross-session request on trace.ml (hints for the settled follow-ups) to agent-proofcost2. Gate 251 launched 18:19.
- 2026-12-14 18:21 agent-sparse launched (D-0392, wave235-sparse from 12069e41, fataepyc-07): element results over a wide declared range with few values get no full-width order ladder (D-0390 section 8 item 1), behind a switch, measured on the verified count.
- 2026-12-14 18:47 gate 251 green (main a8d49fe2, new binary fa3187a3, artefacts byte-identical, 393/393, 377/377, scaling ok); github pushed.
- 2026-12-14 18:57 D-0391 merged (76a81010): four byte-identical proof-side changes, with proof 0.947 instructions, memory 0.939, without proof 1.000; runtime parameters fail their rule; 1 200 s rerun 11 complete / 4 verified against 7 / 3. Gate 252 launched 18:57.
- 2026-12-14 18:59 agent-proofcost3 launched (D-0393, wave236-proofcost3 from 9aeac42f, fataepyc-04): the settled follow-ups as hinted rup (isfam's request), Justify's share (proofcost2's request), elitserien's all_different explanations.
- 2026-12-14 19:26 gate 252 green (main 76a81010, new binary 41ec4df5, artefacts byte-identical, 393/393, 377/377, scaling ok); github pushed.
- 2026-12-14 21:21 D-0392 merged (12705c9e): BAGUETTE_ELEMENT_SCALE off by default; is +10.00 verified, D parity but stops +1.00 / +0.50 on two connect instances at the 8 GiB budget, so the rule fails and I do not override it after the results. Gate 253 launched 21:21. 21:21 agent-sparse resumed on D-0394 (the connect heap stops explained and fixed if the rewrite's, the same rule again), wave237-scale2 from 64b3743e. Noted: it held 1.1 TB on 07 and deleted every /tmp/baguette-mutate-* on 06 without listing them first.
- 2026-12-14 21:48 gate 253 green (main 12705c9e, new binary 83edc9e5, 321 models byte-identical, 393/393, 377/377, scaling ok); github pushed.
- 2026-12-15 01:22 D-0393 merged (023cb45c), [AUTONOME] BAGUETTE_SETTLE_HINT on by default (S 4 against 1 verified within the hour, K/K2 none lost, checks 0.907/0.951, solve 1.047/1.009; criterion 3 at its bound); Justify byte-identical 0.960; elitserien's cost is inverse's all_different (request to agent-sparse, left open). 1 200 s rerun 14 verified both sides. Gate 254 launched 01:22. agent-sparse told to merge main before any re-record.
- 2026-12-15 01:49 gate 254 green (main 023cb45c, new binary 40578c86; stdout, exit codes and .opb identical on 321, 20 intended .pbp differences; 393/393, 377/377, scaling ok); github pushed. Next: a Challenge series on fataepyc-04 for D-0390 to D-0393.
- 2026-12-15 01:50 agent-series13 launched (D-0395, wave238-series13 from c2139bad, fataepyc-04): the Challenge series after D-0393.
- 2026-12-15 01:54 D-0394 merged (b56f72b9), [AUTONOME] BAGUETTE_ELEMENT_SCALE on: the connect stops were a leak in Pb_analysis.Vread (fixed, byte-identical, live 258 MB at 6 000 nodes); D-0392's rule rerun unchanged passes (D parity, 0 stops; T +10.00). Gate 255 launched 01:54. agent-series13 told to switch to b56f72b9 and wait for gate 255 before launching.
- 2026-12-15 01:55 agent-inverse launched (D-0396, wave239-inverse from af9ed72c, fataepyc-07): per-value at-most-one root lemmas for inverse's stage-2 all_different (elitserien), behind a switch, rule before.
- 2026-12-15 02:21 gate 255 green (main b56f72b9, new binary 99c8396d; 8 intended differences on the four element-scale models, stdout identical on 321; 393/393, 377/377, scaling ok); github pushed. Series13 given the go on b56f72b9 (flambda 4797e05e).
- 2026-12-15 08:10 D-0396 merged (0d62a170): BAGUETTE_INVERSE_AMO off by default (criterion 3 fails: no verified answer gained; solve 0.61 to 0.99, checks 0.56 to 1.00, RSS 0.50 to 0.99, search unmoved). Not overridden after the results; flagged for the user. Gate 256 launched 08:10.
- 2026-12-15 08:11 agent-hints launched (D-0397, wave240-hints from 98c3cfd5, fataepyc-07): hints on the trace's ordinary rup lines, after D-0393's settled lines; rule before, gain criterion may be the check time if stated before.
- 2026-12-15 08:37 gate 256 green (main 0d62a170, new binary ac2b29c6, 325 models byte-identical, 393/393, 377/377, scaling ok); github pushed.
- 2026-12-15 10:40 D-0395 merged (704f2b2a): series13 on fataepyc-04, 589 verified with proof (577), 665 without (664); touched by the element rewrite +11 -1 (all is), others +3 -1; 15 checks at the limit (19); is 15 of 15. Gate 257 launched 10:40.
- 2026-12-15 11:07 gate 257 green (main 704f2b2a, binary ac2b29c6 unchanged, artefacts byte-identical, 393/393, 377/377, scaling ok); github pushed (README performance section from series13).

## Reserved numbers

D-0328 (the jump and the single PB analysis, their measurement and the default), D-0329 to D-0333 for this mission's
other decisions. Any other session takes D-0334 or above.

## While running

The node rules of CLAUDE.md and of the user's global instructions: `uptime` and `ps -u arthur` before a campaign, at
most 92 runs at once, each under `systemd-run --user --scope -p MemoryMax=32G`, every detached run writes its PID and
is cleaned by that PID only, `/scratch` space checked, fataepyc-07's other experiments untouched. Commit small, push
to `origin`; `github` gets main after each gated merge, as before.
