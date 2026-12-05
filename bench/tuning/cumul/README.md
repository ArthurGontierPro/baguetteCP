# M25-gap-T3, a stronger cumulative whose explanations PB learning can use (agent-cumul, 2026-12-04)

The records are `docs/DECISIONS.md` D-0321 (stage 1, `Cumulative.pb_row`) and D-0322 (stage 2, energy
reasoning). This directory holds the tools. Campaigns run on fataepyc-06 under `/scratch/arthur/cumul/`, each
run pinned to its own core, off cores 84 to 95. Tables, lists, binaries and their md5 are kept in
`/cluster/arthur/baguette-results/cumul/`.

## Since 2026-12-04 evening (agent-cumul2): the campaigns on the CDCL loop

Everything below "The rule of the verdict for stage 1" was measured or planned on the search before D-0330 (one level
back after each conflict) and is stale. The campaigns on today's default (`n1`, `n2`, `n3`) and their rules are in
D-0321 section 5 and D-0322 section 5. They use the tools of `bench/tuning/cdcl/` (`mkjobs.py`, `launch.sh`,
`sched.sh`, `job.sh`, `analyse.py`) with the campaign directories `/scratch/arthur/cdcl/cumul2-*`, and the lists of
`/cluster/arthur/baguette-results/cumul/lists/`.

## Files

- `flatten.sh`: the flattened files of a list of Challenge ids (an id an earlier campaign flattened on this
  node is linked).
- `mkjobs.py`, `pool.sh`, `job.sh`: the job list (arms of one instance adjacent, order rotated), the pool
  (one worker per core, detached, `pool.pid`, stopped by a `STOP` file) and one run (own scope
  `MemoryMax=32G`, `BAGUETTE_DIAG=1`, veripb on every complete answer with proof under `MemoryMax=64G`, the
  proof deleted once checked, kept and `ALARM` written when REJECTED).
- `mkjobs2.py`: the same with arms that carry their own flags (`--fixed-search`) and their own modes, for the
  factor campaigns. A list can be extended and the pool started again on the same directory, since `job.sh`
  skips a run already done.
- `candidates.py`: the Challenge instances outside the held-out set whose model names `cumulative`,
  `disjunctive` or `diffn`, the ones `flatten.sh` then flattens.
- `table.py`: complete answers, conflicts, time, proof size, checker time and the share of PB analyses that
  learn a row, per arm.
- The verdict tables are made by `bench/tuning/pb/analyse.py` (D-0307's measures and rule).

## The sets

- **study** (`lists/study.ids`, 35): the instances of the scheduling families of `bench/gap/gap.tsv` and of
  the tuning set (`bench/tuning/set.lst`) whose flattened file calls `baguette_cumulative`, the held-out
  instances removed. Replaced on 2026-12-04 by `lists/study_all.ids` (the factor study below).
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

## What came out of stage 1's first verdict campaign, and why it does not conclude

The campaign `v1` ran from 01:14 to 02:09 UTC on 2026-12-04, launched 18 s after the commit that holds the rule
above (`7fe793e7`), on its release build (`main-s1`, md5 `75380fac`): the 42 held-out instances and the 9 guards,
arms `off`, `offb`, `row`, both modes, 306 runs, no proof rejected. In plain words: 12 instances finished in
every arm, in both modes. Without proof, on the 25 instances where neither `off` nor `row` finished, `row` had
the better final solution on 4, the worse on 6, the same on 15, where `off` run again had 3 better and 2 worse
against `off`. With proof, `row` had 4 better, 2 worse, 17 the same. One guard was lost
(`2021_perfect_square_205`, solved in 7 s by `off`, nothing in 300 s by `row`, in both modes). By the rule as
written `row` fails, without proof and on the guard. The user read it on 2026-12-04 and asked that it not be
recorded as a conclusion: 12 finished instances are too few, and every setting that can change the effect of
the row has to be measured with it before concluding. Tables in `/cluster/arthur/baguette-results/cumul/v1/`.
`BAGUETTE_CUMULATIVE_ROW` stays `off` by default until the verdict below.

## The factor study (stages 1 and 2 together), 2026-12-04

The row (`BAGUETTE_CUMULATIVE_ROW`) is one factor of a design. The study measures it with the other settings that
plausibly change its effect, one factor at a time around today's default and each crossed with the row, then the
combinations of the factors that matter, then a longer time limit on the instances 300 s cuts.

**The study set** (`lists/study_all.ids`): every Challenge instance of the 16 editions outside the 400 held-out
ones whose flattened file calls `baguette_cumulative` (the models that name `cumulative`, `disjunctive` or
`diffn`, flattened with this checkout's mznlib by `flatten.sh`, kept when the file calls it). The 42 held-out
instances that call it are kept for the verdict only, and the 9 guards are in the study set too (a guard is not
held out).

**Today's default** (`tt`): `BAGUETTE_CUMULATIVE_ROW=off`, `BAGUETTE_PB_WAKE=all`, `BAGUETTE_PB_GATE=always`, PB
analysis on, `BAGUETTE_CUMULATIVE=tt`, the free search, 300 s. All arms are one binary, the release build of
`85346867`, md5 `c49f4560` (`main-s2`), the build the stage 2 study `st2` used: its outputs are the same runs and
are reused.

**First campaign `st3`, one factor at a time** (300 s, no proof unless said): `tt` and `ttb` (the same again,
the noise between two runs of one setting), `ttr` (the row); `ttw`, `ttwr` (`BAGUETTE_PB_WAKE=slack`, D-0304,
without and with the row); `tta`, `ttar` (`BAGUETTE_PB_GATE=auto`, D-0315); `nopb` (`BAGUETTE_PB_ANALYSIS=off`,
where the row has nothing to act on); `ov`, `ovr`, `ef`, `efr` (`BAGUETTE_CUMULATIVE=overload|ef`, stage 2);
`ttf`, `ttfr` (`--fixed-search`). `tt`, `ttb` and `ttr` also run with proof, veripb on every complete answer.
`table.py` gives, per arm, the finished instances, the counters (PB rows learned, propagator runs, conflicts
per second, nodes) and the instances where it differs from `tt`.

**Then**: the combinations of the two or three factors that change the outcome, both modes, with `tt` and `ttb`
again, and `tt` against the best combination at 1 200 s on the study instances that no arm finishes at 300 s and
that 1 200 s might finish.

**The verdict rule** is written here, with the combination the study points to, before any held-out run: D-0307's
points against `tt` on the 42 held-out instances and the guard condition on the 9 guards, both modes. A held-out
run of this task's arms is launched only after that commit.
