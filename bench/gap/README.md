# bench/gap — the standing comparison with other solvers (M25-gap, D-0316)

A workload, its cached references and a ledger, for the long-running work on where baguette is
weak against other solvers. One cycle of that work takes the largest open gap of `LEDGER.md`,
explains it, fixes it, measures, and writes it down.

## The protocol of one cycle

1. Take the top open row of `LEDGER.md`. Claim `M25-gap-T2` in `WORKLOG.md` with the family's name
   and reserve a decision record.
2. Read what is known. `gap.tsv` has every instance of the family outside the held-out set, at
   1 200 s, for baguette with and without proof, Chuffed, GCS and the best official entrant.
   `refs.tsv` has Chuffed and Gecode at 300 s under the free and the fixed search on the core
   instances, with time, nodes and failures.
3. Diagnose on the family's instances. The ledger's first cut says where to look (the tree, the
   cost of a node, memory, the proof, the checker). Turn it into a measured cause: the same tree
   against Gecode under `--fixed-search` (D-0169), the counters of `BAGUETTE_DIAG=1`, a switch,
   `perf`. A cause is a mechanism that a reader can check, with its numbers.
4. Fix it in the solver on a branch, with the usual gate (`scripts/README.md` section 4).
5. Measure on core, guards and codes with the release binary. A pass is 155 runs of at most
   300 s on 24 pinned cores, 25 minutes for the baseline:
   `(nohup setsid bench/gap/run_gap.sh BINARY LABEL > gap.log 2>&1 < /dev/null &)`, then
   `python3 -I bench/gap/read_gap.py report $KEEP/LABEL --prev $KEEP/base-e5649890`
   with `KEEP=/cluster/arthur/baguette-results/gap`. When the change touches the proof, a second
   pass with `--proof` and `--noproof $KEEP/LABEL` in the report.
6. The guards decide whether the fix may go on. No guard and no codes instance may lose its
   complete answer, and a guard that becomes more than 1.5 times slower needs an explanation in
   the record. A proof pass has no REJECTED proof.
7. A change of the solver's DEFAULT is not decided here. The held-out rule of
   `bench/tuning/README.md` decides it (`bench/tuning/heldout.lst`, 300 s, with and without
   proof), then a Challenge series confirms it.
8. Update the ledger. The row gets its status (`fixed by D-xxxx`, `explained by D-xxxx`,
   `will not fix` with the reason), the measured gap before and after with the two binaries'
   md5, and the ranked list at the top is recomputed. A gap that is explained and not fixed is a
   result. Release the claim.

## What the workload is not

It is not a verdict set. Its instances were chosen BECAUSE baguette loses on them, so a second
measurement of the same instances improves by chance alone, and a gain on `core.lst` says that a
mechanism works where it was aimed and nothing about the solver in general. No number of this
directory goes into the README's performance section, a paper or the decision of a default.

It shares no instance with `bench/tuning/heldout.lst`. `build_gap.py` drops the held-out
instances before anything is computed, `select_core.py` asserts it, and `selftest.sh` checks
`gap.tsv`, `core.lst` and `guard.lst` against the list again. The separation is by instance and
it cannot be by family: the held-out set has instances of 179 of the 197 Challenge families
(D-0252 drew two per family), so only 18 families and 120 instances lie fully outside it. Two
things compensate. `select_core.py` takes those 18 families first (25 of the 110 core instances),
and the column `family_in_heldout` of `gap.tsv` says which rows have held-out relatives. The rule
that follows for a cycle is that a fix is justified by its mechanism. A constant tuned until a
family of the core set passes is fitted to that family's held-out relatives too, so constants are
tuned on `bench/tuning/set.lst` and judged on the held-out set.

## The files

| File | What |
|---|---|
| `gap.tsv`, `SUMMARY.md` | `build_gap.py`. One row per Challenge instance outside the held-out set, the gap class and its size. The script's header defines the classes A to G |
| `core.lst` | `select_core.py`. 110 instances over the classes E, A, B, C, D, F (12, 30, 24, 12, 8, 24), 79 families, at most 3 per family |
| `guard.lst` | 40 instances where baguette is ahead of Chuffed or within 3 times of it, complete in 1 to 200 s and verified |
| `codes.lst` | the codes set of D-0202 (qr48, qr72, o7k2, each `def` and `u1`), which needs the PB explanations. Its FlatZinc files are in `/cluster/arthur/baguette-results/gap/codes/` |
| `refs.tsv` | `run_refs.sh`. Chuffed and Gecode on `core.lst`, free and fixed search, 300 s: status, time, objective, nodes, failures. Run once, cached |
| `LEDGER.md` | the table the cycles keep up to date |
| `flatten.sh` | flattens core and guards for the three solvers into `/scratch/arthur/gap/fzn` |
| `run_gap.sh`, `read_gap.py` | one pass of a binary, and its reading against the references and a previous label |
| `pool.sh`, `job.sh`, `pick_cores.py`, `common.sh` | the pinned pool. One core per run, `MemoryMax=32G`, a pidfile that stops the pass and only it, never cores 84 to 95 |
| `selftest.sh` | the tools on three tiny models of `test/models`, about 20 s |

Run outputs are in `/scratch/arthur/gap/` and can be lost. Each label's `results.tsv`,
`report.txt` and `run.conf` (binary md5, flags, environment) are copied to
`/cluster/arthur/baguette-results/gap/<label>/`.

## Reading a report

`read_gap.py report` prints, per instance, the status, the time ratio to Chuffed under the free
search, the ratios of nodes, of failures and of the cost per node, the time ratio to Gecode under
the fixed search, the change since `--prev`, and a first-cut diagnosis. The script's header gives
the exact rule. The three solvers do not count nodes the same way, so the ratios order the causes
and do not measure a tree. The family table (`--families`) ranks by the geometric mean of the time
ratio to Chuffed over the family's core instances that Chuffed completes, where an instance
baguette does not complete counts for the limit over Chuffed's time, a lower bound.

## Refreshing after a Challenge series

1. Point `build_gap.py` at the new series (the paths in its `main`) and run it. `gap.tsv` and
   `SUMMARY.md` change. Read the class counts against the previous ones in the series' record.
2. Keep `core.lst` and `guard.lst` as they are while their rows are open, so that labels stay
   comparable. Draw them again (`select_core.py`) only when enough rows are closed that the core
   set no longer shows the largest gaps, and say so in a record. Then run `flatten.sh` and
   `run_refs.sh` again (93 minutes on 16 cores on 2026-12-03), and a new baseline pass.
3. After a change of `mznlib`, delete `/scratch/arthur/gap/fzn/bag` and run `flatten.sh`. The
   references do not move.
4. Run `selftest.sh`.
