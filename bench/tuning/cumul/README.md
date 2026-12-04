# M25-gap-T3, a stronger cumulative whose explanations PB learning can use (agent-cumul, 2026-12-04)

The records are `docs/DECISIONS.md` D-0321 (stage 1, `Cumulative.pb_row`) and D-0322 (stage 2, energy
reasoning). This directory holds the tools. Campaigns run on fataepyc-06 under `/scratch/arthur/cumul/`, each
run pinned to its own core, off cores 84 to 95. Tables, lists, binaries and their md5 are kept in
`/cluster/arthur/baguette-results/cumul/`.

## Files

- `flatten.sh`: the flattened files of a list of Challenge ids (an id an earlier campaign flattened on this
  node is linked).
- `mkjobs.py`, `pool.sh`, `job.sh`: the job list (arms of one instance adjacent, order rotated), the pool
  (one worker per core, detached, `pool.pid`, stopped by a `STOP` file) and one run (own scope
  `MemoryMax=32G`, `BAGUETTE_DIAG=1`, veripb on every complete answer with proof under `MemoryMax=64G`, the
  proof deleted once checked, kept and `ALARM` written when REJECTED).
- `table.py`: complete answers, conflicts, time, proof size, checker time and the share of PB analyses that
  learn a row, per arm.
- The verdict tables are made by `bench/tuning/pb/analyse.py` (D-0307's measures and rule).

## The sets

- **study** (`lists/study.ids`): the instances of the scheduling families of `bench/gap/gap.tsv` and of the
  tuning set (`bench/tuning/set.lst`) whose flattened file calls `baguette_cumulative`, the held-out
  instances removed. Used to look and to choose.
- **verdict** (`lists/heldout_cumul.ids`): the 42 instances of `bench/tuning/heldout.lst` whose flattened file
  (D-0267's, `/scratch/arthur/compare2/fzn`) calls `baguette_cumulative`. The other 358 hold no cumulative
  instance, so no setting of this task reaches them.
- **guards** (`lists/guard_cumul.ids`): the 9 instances of `bench/gap/guard.lst` that call
  `baguette_cumulative`. The 33 other guards and the 6 codes of `bench/gap/codes.lst` call none.

## The rule of the verdict for stage 1, written before any held-out run

D-0307's rule, as `bench/tuning/pb/README.md` copies it, on the verdict set. One interleaved comparison, 300 s,
arms `off` (`BAGUETTE_CUMULATIVE_ROW=off`, the behaviour before D-0321), `offb` (the same again, the noise
floor) and `row` (`BAGUETTE_CUMULATIVE_ROW=cleared`), each `--no-proof` and with proof, veripb on every
complete answer. For `row` against `off`, in EACH mode:

- (a) best-objective share on the instances neither completes (ties a half) at least `offb`'s share + 0.05;
- (b) net complete answers (VERIFIED with proof) at least -|net(`offb`)|;
- (c) solve time where both complete: geometric-mean ratio with a 95 % bootstrap interval (2 000 resamples).
  WORSE iff the interval lies entirely above 1;
- (d) resource stops (exit 5, rc 137): WORSE iff `row`'s count exceeds `off`'s by more than |`offb` - `off`|;
- (e) 0 REJECTED proofs.

`row` PASSES iff (a), (b), (e) hold and (c), (d) are not WORSE, in both modes. The guard condition: every
guard instance complete under `off` (verified, with proof) is complete under `row` (verified, with proof).
`cleared` BECOMES THE DEFAULT iff `row` passes and the guard condition holds. There is no parameter to tune
in stage 1, so the study campaign and the verdict campaign may run at the same time. All arms are the same
binary, the release build of the commit that holds this sentence.

## What came out of stage 1 (D-0321 has the tables)

The verdict campaign `v1` ran from 01:14 to 02:09 UTC on 2026-12-04, launched 18 s after the commit that holds
the rule (`7fe793e7`), on its release build (`main-s1`, md5 `75380fac`): the 42 verdict instances and the 9
guards, arms `off`, `offb`, `row`, both modes, 306 runs, no proof rejected. `row` FAILS (a) without proof
(share 0.460, threshold 0.571) and passes every point with proof, and the guard condition fails
(`2021_perfect_square_205`, SAT in 7 s under `off`, no solution in 300 s under `row`, in both modes). So
`BAGUETTE_CUMULATIVE_ROW` stays `off` by default. Tables in `/cluster/arthur/baguette-results/cumul/v1/`.

## The rule of the verdict for stage 2, written before any held-out run of stage 2

The base is `tt` (`BAGUETTE_CUMULATIVE=tt`) with stage 1's default in force, that is
`BAGUETTE_CUMULATIVE_ROW` unset (`off`). All arms below are one binary, the release build of `85346867` (md5
`c49f4560`, the same bytes as `main-s2`, the build of `612302ba`). If a fix to the code is needed after the
study, the study campaign is run again on the new build before any verdict run.

**Study** (`lists/study.ids`, 35 instances, none held out), both modes, 300 s, veripb on every complete answer
with proof. Arms `tt`, `ttb` (the same again), `ov` (`overload`), `ef`, and for information only `efg` (`ef`
with `BAGUETTE_PB_GATE=auto`), `ttr` and `efr` (`tt` and `ef` with `BAGUETTE_CUMULATIVE_ROW=cleared`: stage
1's row and the energy rules' rows handed to PB analysis, on the build with lazy premises). The study chooses
ONE candidate level, nothing else: among `ov` and `ef`, the one whose smaller best-objective share against
`tt` over the two modes is higher, `ef` on a tie. The choice is written below with the study table's path
and committed before the verdict campaign is launched. No setting of PB analysis or of the row switch is
chosen by the study: the information arms only inform the record.

**Verdict** (`lists/heldout_cumul.ids`, the 42 held-out instances, and `lists/guard_cumul.ids`, the 9 guards),
both modes, 300 s, veripb on every complete answer with proof. Arms `tt`, `ttb`, the candidate, and the other
level for information (it gets no verdict). D-0307's rule against `tt` with `ttb` as the floor, in EACH mode,
(a) to (e) as for stage 1 above. The candidate PASSES iff (a), (b), (e) hold and (c), (d) are not WORSE, in
both modes. The guard condition: every guard complete under `tt` (verified, with proof) is complete under the
candidate (verified, with proof). The candidate BECOMES THE DEFAULT iff it passes and the guard condition
holds.

**Kept apart.** The study list and the 42 held-out instances are disjoint (three guards are also study
instances, and a guard is not held out, it only checks that nothing complete is lost). The verdict outputs are not read before the
candidate is committed here, and the stage 1 campaign `v1` ran under `tt` with stage 1's binary, so it says
nothing about the energy rules.
