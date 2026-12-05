# D-0315, PB conflict analysis that costs almost nothing where it does not help (agent-pb, 2026-12-03)

The record is `docs/DECISIONS.md` D-0315. This directory holds the tools. The campaigns ran on fataepyc-07, which
was idle (two `veripb` runs of another experiment, untouched), launched over `ssh` from fataepyc-06. Results, job
lists, binaries and their md5 are in `/cluster/arthur/baguette-results/pb/`.

## Files

- `job.sh`, `sched.sh`, `launch.sh`, `after.sh`, `stamp.py`: one run (its own scope, `MemoryMax=32G`, the checker
  64G, `perf stat` for the instructions), the scheduler (at most MAXP of mine, the node's solver and checker
  processes under NODECAP, 2 000 GB free on `/scratch`), the detached launch with its pidfiles, a launch that
  waits for another campaign's end. After D-0309's `bench/tuning/fixed/`.
- `mkjobs_where.py`, `where.py`, `phases.py`, `arms.sh`, `round2.py`: the "where does it pay" campaigns
  (`--no-proof`, `BAGUETTE_DIAG=1`): per instance and per family, an arm against another, and the analysis's CPU
  by phase.
- `percall.sh`: the cost of a conflict on the same tree (`BAGUETTE_NODE_LIMIT`) for several binaries.
- `mkjobs_verdict.py`, `analyse.py`: the verdict campaigns and their tables (D-0307's measures and rule).
- `lanes.sh`, `models_under.sh`: both differential lanes on a worktree, and every test model under a setting with
  `BAGUETTE_DEBUG=1` and the checker.

## The campaigns

| name | instances | arms | binary |
|---|---|---|---|
| `where0` | codes 22, study 24, tuning 173 | `on`, `off` | `main-diag0` (main `d62eebba` and counters) |
| `where1b` | the same | `on`, `off`, `ts`, `b2k`, `g1`, `g3`, `gi` | `main-mech4` (the implementation after D-0315's three changes) |
| `where2` | codes, study, and the tuning instances where an arm of `where1b` differs from `on` | see D-0315 section 5 | `main-verdict` |
| `verdict` | held-out 400, both modes | `def`, `defb`, `nopb`, `auto` | `main-verdict` |
| `codes` | codes 22, both modes | `def`, `defb`, `nopb`, `auto` | `main-verdict` |

The codes set is the 16 instances of codes-cp's 2 x 2 design on QR48 (`bench/x2.sh` there: basis or orbit, parity
as XOR clauses `e1` or as sums `e2`, three, two or no fixed coordinate, and weight 4) and D-0202's six (`H_*`).
The study list is `bench/tuning/fixed/study.lst`. The tuning set is the 173 instances of `bench/tuning/set.lst`
whose flattened file exists (`/scratch/arthur/lnstune/fzn`, D-0307's). The held-out set is
`bench/tuning/heldout.lst` (D-0267's flattened files). No held-out instance was run before the rule below was
committed.

## The rule of the verdict, written before the held-out runs

It is D-0307's rule (section 3 there), copied, with one condition added by the user on 2026-12-03.

One interleaved comparison on the 400 instances of `bench/tuning/heldout.lst`, 300 s, arms `def` (today's
default, every conflict analysed), `defb` (the same again, the noise floor), `nopb` (`BAGUETTE_PB_ANALYSIS=off`)
and `auto` (the mechanism, as set below), each `--no-proof` and with proof, veripb on every complete answer. For
X in {`auto`, `nopb`} against `def`, in EACH mode:

- (a) best-objective share on the instances neither completes (ties a half) at least `defb`'s share + 0.05;
- (b) net complete answers (VERIFIED with proof) at least -|net(`defb`)|;
- (c) solve time where both complete: geometric-mean ratio X/`def` with a 95 % bootstrap interval (2 000
  resamples). WORSE iff the interval lies entirely above 1;
- (d) resource stops (exit 5, rc 137): WORSE iff X's count exceeds `def`'s by more than |`defb` - `def`|;
- (e) 0 REJECTED proofs.

X PASSES THE RULE iff (a), (b), (e) hold and (c), (d) are not WORSE, in both modes.

The codes condition, on the 22 instances of the codes set, same arms, same limits, both modes, run beside the
held-out campaign on the same node:

- (f) no answer lost: every instance complete under `def` (verified, with proof) is complete under `auto`
  (verified, with proof);
- (g) no time lost beyond the noise floor: with r the geometric-mean ratio `auto`/`def` of the solve time where
  both complete and its 95 % bootstrap interval, WORSE iff that interval lies entirely above the upper end of the
  interval of `defb`/`def`.

`auto` BECOMES THE DEFAULT iff it passes the rule and (f) and (g) hold in both modes.

`auto` is `BAGUETTE_PB_GATE=auto`, which is `global:4:64:3` with a budget of 2 000 terms per analysis: over the
run, among the analyses that read a row, one that gives a row saying more than a clause takes 3 off a count and any
other adds 1, from a count of 4 on the next analyses are skipped (1, 2, 4, at most 64), and an analysis gives up
when the rows it read pass 2 000 terms. It was fixed on the tuning set (`where1b` and `where2`, D-0315 section 5)
before any held-out run: the signal's gap (0.96 and over on the 13 instances that need the analysis, 0.67 at most on
the 206 others) put the threshold at three in four, the first form of the gate (which counted every conflict) was
dropped because it closed on the codes, and the budget was kept because it beats the gate alone 19 to 14 on the
second round's 116 instances. `def` and `defb` are `BAGUETTE_PB_GATE=always`, `nopb` is `BAGUETTE_PB_ANALYSIS=off`.
All four arms are the same binary, release build of the commit that holds this sentence.

**Restarted on 2026-12-03 at 19:03 UTC, before any table of it was read.** The first launch (16:35, binary
`73d0bcd7` of `2fd6c9bd`) was cut from a main that did not yet have D-0312 (`BAGUETTE_OPT=lns2` by default). Main
moved while it ran, and the verdict has to be against today's default, so it was stopped by its `STOP` file after
2 229 of 3 376 runs and kept as `verdict-pre-d0312-*` (information, no verdict). The campaign that counts is
`verdict2`: the same job list, the same arms, the same rule and the same candidate setting, on the release build
of the branch with main merged in (`f9d72bed`, md5 `99b9b7a2`).

The campaign: `mkjobs_verdict.py` over `lists/verdict.ids` (the 400 held-out ids and the 22 codes ids, in md5 order,
so the codes runs sit among the others), 72 runs at a time on fataepyc-07, cores 0 to 95, at most 250 GB of proofs on
disk at a time, each proof deleted after its check. `analyse.py` is then run twice on the same outputs, once with the
held-out ids (the rule) and once with the codes ids ((f) and (g)).

## What came out (D-0315 section 6 has the tables)

`verdict2`, 3 376 runs, 19:03 to 22:47 UTC, no proof rejected (419 checked, 407 verified, 12 at the 3 600 s limit).

- `auto` without proof: share 0.577 (threshold 0.552), net +1, time 0.858 [0.765, 0.944], stops 4 and 4. PASSES.
- `auto` with proof: share 0.519 (threshold 0.542), net -1 (floor 1), time 0.889 [0.797, 0.964], stops 4 and 4. FAILS (a).
- `nopb`: share 0.589 and 0.532, net +3 and -1, time 0.852 and 0.906. FAILS (a) with proof.
- codes: (f) holds (11 of 11, and 10 of 10 verified), (g) holds (0.969 [0.925, 1.015] against the floor's upper end
  1.008, and 1.002 [0.979, 1.033] against 1.065). `nopb` loses 3 and 2 answers there.

`auto` does not pass the rule, so the default is unchanged.

## D-0323: the gate's parameters as factors (agent-defaults, 2026-12-04)

Why. On 2026-12-04 the user decided that `auto` becomes the default if it is better. Before the commit the guards of
`bench/gap`, which D-0315 never ran, were compared under `always` and `auto`, and guards lost their complete answer
under `auto` (D-0323 section 2; that comparison was made on the search before D-0328's backjump and is not used). So
the default stays `always`, and each parameter is measured as a factor before a default is chosen on numbers.

**Stopped on 2026-12-04 at 15:35 UTC and deleted** (D-0323 section 3): it measured a search whose backjump was about
to change. It restarts from zero on the new default's release binary, with the job list made again by `fac_prep.sh`.
The binary named below is the one of the stopped run.

The arms, one binary (the release build of main `60bcc470`, md5 `961778fe`), each `--no-proof` and with proof:

| arm | setting | what changes against `auto` |
|---|---|---|
| `alw` | `BAGUETTE_PB_GATE=always` | today's default, the base |
| `auto` | `BAGUETTE_PB_GATE=auto` | D-0315's candidate: `global:4:64:3`, budget 2 000 |
| `gate` | `auto`, `BAGUETTE_PB_BUDGET=0` | the gate alone |
| `bud` | `always`, `BAGUETTE_PB_BUDGET=2000` | the budget alone |
| `d1` | `global:4:64:1`, budget 2 000 | threshold one in two |
| `d7` | `global:4:64:7`, budget 2 000 | threshold seven in eight |
| `c8` | `global:4:8:3`, budget 2 000 | floor one analysis in 9 |
| `c512` | `global:4:512:3`, budget 2 000 | floor one analysis in 513 |
| `b500` | `auto`, `BAGUETTE_PB_BUDGET=500` | a smaller budget |
| `b50k` | `auto`, `BAGUETTE_PB_BUDGET=50000` | a budget 25 times larger |

The instances (`fac_prep.sh`): the 173 of the tuning set whose flattened file exists, the 40 guards and 6 codes
instances of `bench/gap` (5 guards are also in the tuning set and run once), and, WATCHED ONLY, the 4 held-out
instances where `auto` lost its only incumbent with proof in D-0315 (hoist PU_2_8_1 and PU_2_8_4, portal small_3,
orthorio 03). 218 instances, 4 360 runs, as the verdict's: 300 s, `job.sh`, veripb on every complete answer, in
`mkjobs_verdict.py`'s order (the runs of one instance adjacent, the arm order rotated). On fataepyc-06, cores 0 to 83.

What is read, per arm against `alw`, in counts of instances: complete answers, verified, answers lost and gained,
how many finish more than 1.5 times slower or faster, the time ratio where both finish (geometric mean and its
interval), on the tuning set and on the guards and codes apart, and the watched four listed. The tuning data
chooses ONE arm. Then that arm goes to the held-out set with a rule written here before its run, and with the guard
condition: no guard and no codes instance loses its complete answer. If it passes both it becomes the default in
its own commit; if not, the default stays and the record says which arm came closest and why.

## D-0323 section 4: the gate and the slack on the new default (agent-defaults2, 2026-12-05)

The factor plan above is dropped (D-0323 section 4 says why). The campaign `dflt2` measures `auto` (`A`), the true
slack (`T`) and both (`AT`) against the default (`L`) and the default again (`Lb`), on the 400 held-out instances, the
22 codes instances and the 40 guards of `bench/gap`, both modes, 300 s, on the CDCL loop of D-0330. D-0324's arm `R`
shares the job list. The rule is D-0323 section 4's, written there before the runs.

- `dflt2_mkjobs.py` makes the job list (every arm on every instance, `R` on the instances whose model the rung form
  changes), in mkjobs.py's order.
- `bench/tuning/cdcl/{launch,sched,job}.sh` run it, in `/scratch/arthur/cdcl/dflt2` (`lists/` holds the instance
  lists, `fzn/` one link per instance, `bin/` the binary).
- `dflt2_rule.py CAMPAIGN_DIR` prints both records' tables and verdicts. Run it with `python3 -I`, since this
  directory's `signal.py` would shadow the standard library's module.

**Verdict** (D-0323 section 5, 2026-12-05): no arm passes, `BAGUETTE_PB_GATE=always` and `BAGUETTE_PB_SLACK=level0` stay.
Tables and runs in `/cluster/arthur/baguette-results/defaults/dflt2/`.
