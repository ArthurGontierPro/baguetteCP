# D-0309, why the fixed search wins on some families (agent-fixed, 2026-12-02)

On fataepyc-06. The record is `docs/DECISIONS.md` D-0309. This directory holds the tools and the lists.

## Files

- `families.py`: the per-family reading of a series, fixed against free, by kind of win (D-0266's rows).
- `study.lst`: 24 study instances, 3 per family, 8 families where `--fixed-search` wins. None is held out.
- `flatten.sh`, `prep.py`: flatten a list with the worktree's mznlib, make the objective an output variable.
- `mkjobs_study.py`, `study.py`: the study's arms (the free search taken apart with existing flags, then the
  two switches of D-0309 and `BAGUETTE_PB_ANALYSIS=off`) and its tables.
- `job.sh`, `sched.sh`, `launch.sh`, `stamp.py`: one run, the scheduler (at most 32 of mine, cores 0-83, the
  node's count of solver and checker processes under 88, 2 000 GB free on `/scratch`), the detached launch with
  its pidfiles, the incumbents' timeline.
- `mkjobs_heldout.py`, `analyse.py`: the held-out comparison and its tables (D-0307's measures and rule).
- `mkjobs_extra.py`, `relaunch.sh`, `dupcheck.py`, `bygroup.py`, `percost.py`: see the last section.

## The rule of the held-out comparison, written before the runs (D-0307 section 3, copied)

One interleaved comparison on the 400 instances of `bench/tuning/heldout.lst` (D-0267's flattened files), 300 s.
Arms `off`, `offb` (off again, the floor) and `both` (`BAGUETTE_ACTIVITY_VARS=search` with
`BAGUETTE_PHASE_VARS=unannotated`), each `--no-proof` and with proof. Arms `vars` and `pval` (each switch
alone) run `--no-proof` only and are information: they get no verdict. For `both` (and `nopb`, see below) against `off`, in EACH mode:

- (a) best-objective share on the instances neither completes (ties a half) at least off-b's share + 0.05;
- (b) net complete answers (VERIFIED with proof) at least -|net(off-b)|;
- (c) solve time where both complete: geometric-mean ratio both/off with a 95 % bootstrap interval (2 000
  resamples). WORSE iff the interval lies entirely above 1;
- (d) resource stops (exit 5, rc 137): WORSE iff both's count exceeds off's by more than |off-b - off|;
- (e) 0 REJECTED proofs.

`both` is a CANDIDATE DEFAULT iff (a), (b), (e) hold and (c), (d) are not WORSE, in both modes. A candidate
changes no default here.

Arm `nopb` (`BAGUETTE_PB_ANALYSIS=off`, an existing switch, the default search otherwise) was added two minutes
after the first launch, when the study's third batch showed that the cost of PB conflict analysis is a third
mechanism. No held-out result had been read. It runs in both modes and is judged by the same rule.

The switches were chosen on `study.lst` alone. The held-out set was not run before this rule was committed.

## What ran, and the verdicts (the tables are in D-0309 section 5)

- `mkjobs_heldout.py` wrote 4 000 runs. `vars` and `pval` were stopped after 168 instances (the md5 order's first
  part) to shorten the campaign, so the main list ran 3 200 + 336. `mkjobs_extra.py` added `pact` and `bothact`
  (`BAGUETTE_PHASE_VARS=activity-runs`, alone and with `vars`) on those 168, on a later binary, not interleaved.
- `relaunch.sh` changed the parallelism three times. A relaunch started two proof runs of `both` a second time while
  their first check ran (before `job.sh` had its lock). `dupcheck.py` found them and they were run again alone.
- `both`: NOT a candidate default (objective share 0.413 without proof and 0.425 with, thresholds 0.556 and 0.566,
  net verified -4 with proof). `nopb`: passes without proof (share 0.564, time 0.818 [0.719, 0.912]), fails with
  proof on (a) by 0.012 and on (d) by one stop, so NOT a candidate default by the rule.
- `bygroup.py`: `both` wins 45 / 24 on the families where the fixed search is ahead in D-0266 and loses 63 / 121
  where the free search is. `nopb` gains on both sides (26 / 14 and 73 / 45).
- `percost.py`: on the study set, a time ratio split into the cost of a conflict and the number of conflicts.

Results: `/cluster/arthur/baguette-results/fixed/` (`study/`, `heldout/` with `tables-main.txt`, `tables-168.txt`,
`bygroup.txt` and `out.tgz`, `checks/`, the binaries and `binaries.md5`).
