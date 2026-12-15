# Challenge series, one row each, newest first

A series is the sixteen MiniZinc Challenge editions (2011 to 2026, 1 600 instances) run on one
solver binary in arms. A row is produced by `bench/series/run_series.sh` (the clone, the release
build and its md5, the arms, `read_series.sh` for the tables), then
`tools/compare/readme_table.py SERIES_DIR` writes the README's performance section from the same
tables. Add the row here in the same commit as the regenerated README section. Since D-0281 the section opens
with one comparison table per search against GCS and Chuffed (`--free-competitors`, `--fixed-competitors`); the
command of its last regeneration is `/cluster/arthur/baguette-results/series13/readme/regen.sh` (D-0395; D-0389's is
`/cluster/arthur/baguette-results/series12/readme/regen.sh`, D-0388's is
`/cluster/arthur/baguette-results/series11/readme/regen.sh`, D-0378's is
`/cluster/arthur/baguette-results/series10/readme/regen.sh`, D-0370's is
`/cluster/arthur/baguette-results/series9/readme/regen.sh`, D-0351's is
`/cluster/arthur/baguette-results/series8/readme/regen.sh`, D-0335's is
`/cluster/arthur/baguette-results/series7/readme/regen.sh`, D-0331's is
`/cluster/arthur/baguette-results/series6/readme/regen.sh`, D-0310's is
`/cluster/arthur/baguette-results/series5/readme/regen.sh`, D-0306's is
`/cluster/arthur/baguette-results/series4/readme/regen.sh`, and
the one before it, of D-0281, is `/cluster/arthur/baguette-results/readme/regen.sh`). A series without a
`--fixed-search` arm leaves the fixed table on the last series that had one (`--fixed-series`).

**A number is copied from the series' decision record (or its published tables), never recomputed
by hand.** An empty cell means the record does not give that number in that form. Do not fill it
from memory.

Cell format of an arm: `OPT+UNSAT verified / SAT verified / REFUSED / summed score / rank range`.
The rank range is the best and worst rank over the sixteen editions in the FIXED category, scored
against that year's official entrants by `tools/compare/challenge_rank.py` (a `-f` arm is scored in
that category too, so the rows compare). The entrants number 6 to 13 per edition. An arm without
proof (`--no-proof`) is UNVERIFIED, and its counts are what the harness printed, not checked ones.
Arms: A default with proof, B the other search with proof, C default `--no-proof`, D the other search `--no-proof`.
**The default changed with D-0261.** Up to D-0227 the default was the fixed search and B and D ran `-f`. From
D-0266 on the default is the free search and B and D run `--fixed-search`. So the same SEARCH is in column B up
to D-0227 and in column A from D-0266 on (and D, then C, without proof). Each cell of a row from D-0266 on says
which search it is.

| Date | Record | Commit | Binary | Differing settings | A (default, proof) | B (other search, proof) | C (default, `--no-proof`) | D (other search, `--no-proof`) |
|---|---|---|---|---|---|---|---|---|
| 2026-12-15 | D-0395, series13 | `b56f72b9` (main: D-0394 merged, BAGUETTE_ELEMENT_SCALE on by default, an element result taking a few values over a wide range encoded through a scaled auxiliary, which moves the search on 101 instances, and the Pb_analysis cache released after each analysis; D-0393's hinted settled lines, D-0390's BAGUETTE_CITES=read and D-0391's speed-ups, byte-identical or proof-only, since D-0389) | `4797e05e` (**flambda**; the plain release build `35924a30` writes the same proofs on 10 test models) | D-0389's settings and scripts, **fataepyc-04** as D-0389 (without proof the 617 answers complete in both on the 1 499 instances the rewrite leaves alone have equal nodes), ONE pool of 92 slots for 32 drivers, each edition longest first by D-0389's times, `CHECK_STOPPED=0`, 28 big-proof slots; the same flattened files (hard links through series12's directory, mznlib unchanged) | free search, CDCL loop, `C'` with `loop`, per-value rows, trace-line pool, hinted settled lines, scaled element results: 467 / 122 / 19 / 7 752 / 1 to 5 | not run | free search, CDCL loop, `C'` with `loop`, scaled element results: 532 / 133 / 15 / 8 397 / 1 to 4 (unverified) | not run |
| 2026-12-14 | D-0389, series12 | `f2b82a55` (main: D-0387 merged, BAGUETTE_TRACE_REUSE on by default with the cap relative to the model, the trace lines a backjump deletes kept dormant and cited again; D-0385's per-value rows and D-0384's speed-ups as in D-0388) | `f4fcfd84` (**flambda**; the plain release build `ec61941e` writes the same proofs on 10 test models) | D-0378's settings and scripts, **fataepyc-04** as D-0378 (D-0388 ran on fataepyc-07; without proof the same search completes 664 here against D-0378's 665, with equal nodes on all 662 complete in both), ONE pool of 92 slots for 32 drivers, each edition longest first by D-0378's times, `CHECK_STOPPED=0`, 28 big-proof slots; the same flattened files (hard links through series10's directory, mznlib unchanged) | free search, CDCL loop, `C'` with `loop`, per-value rows, trace-line pool: 455 / 122 / 22 / 7 668 / 2 to 5 | not run | free search, CDCL loop, `C'` with `loop`: 531 / 133 / 14 / 8 379 / 1 to 4 (unverified) | not run |
| 2026-12-14 | D-0388, series11 | `b12325b7` (main: D-0385 merged, BAGUETTE_ALLDIFF_ROWS=amo the default, all_different's per-value `.opb` rows on every scope; D-0384's twelve byte-identical speed-ups of the proof side; D-0379 to D-0383 and D-0386 off by default or docs) | `4062fc3f` (**flambda**; the plain release build `ea8be77b` writes the same proofs on 10 test models) | D-0378's settings and scripts, **fataepyc-07** (D-0378 ran on fataepyc-04: the same search without proof ran at 0.88 of D-0378's nodes/s, the checker at 1.13 of its time on the same proofs, while the two binaries side by side on 07 run at 1.00; the cause on the node is not found), ONE pool of 92 slots for 32 drivers, each edition longest first by D-0378's times, `CHECK_STOPPED=0`, 28 big-proof slots; the same flattened files (a byte-identical copy, mznlib unchanged) | free search, CDCL loop, `C'` with `loop`, per-value rows: 431 / 121 / 22 / 7 441 / 2 to 5 | not run | free search, CDCL loop, `C'` with `loop`: 518 / 129 / 14 / 8 191 / 1 to 4 (unverified) | not run |
| 2026-12-13 | D-0378, series10 | `c3cf940f` (main: D-0371 merged, BAGUETTE_PB_CLAUSE=loop the free search's default, the clause loop's minimised 1UIP clause as `C'`'s clause case; D-0375 and D-0376's byte-identical speed-ups) | `c7086575` (**flambda**; the plain release build `603d73e4` writes the same proofs on 10 test models) | D-0370's settings and scripts, fataepyc-04, ONE pool of 92 slots for 32 drivers, each edition longest first by D-0370's times, `CHECK_STOPPED=0`, 28 big-proof slots; the same flattened files (mznlib unchanged) | free search, CDCL loop, `C'` with `loop`: 444 / 122 / 19 / 7 544 / 2 to 5 | not run | free search, CDCL loop, `C'` with `loop`: 532 / 133 / 14 / 8 378 / 1 to 4 (unverified) | not run |
| 2026-12-12 to 13 | D-0370, series9 | `857bb093` (main: D-0367 merged, `C'` the free search's default, one PB conflict analysis; D-0355, D-0358, D-0360, D-0362, D-0363, D-0366 and D-0369's byte-identical speed-ups) | `6d11c34b` (**flambda**; the plain release build `68fe320e` writes the same proofs on 10 test models) | D-0351's settings and scripts, fataepyc-04, ONE pool of 92 slots for 32 drivers, each edition longest first by D-0351's times, `CHECK_STOPPED=0`, 28 big-proof slots; the same flattened files (mznlib unchanged) | free search, CDCL loop, `C'`: 434 / 121 / 19 / 7 438 / 2 to 5 | not run | free search, CDCL loop, `C'`: 522 / 132 / 14 / 8 281 / 1 to 4 (unverified) | not run |
| 2026-12-11 | D-0351, series8 | `ae99548b` (main: D-0349 merged, learned-clause minimisation `rec` the default; D-0334's heap reading, D-0340's and D-0348's speed-ups) | `c90f3672` (**flambda**; the plain release build `dd137623` writes the same proofs on 10 test models) | D-0335's settings and scripts, fataepyc-04, ONE pool of 92 slots for 32 drivers, each edition longest first by D-0335's times, `CHECK_STOPPED=0`, 28 big-proof slots; the same flattened files (mznlib unchanged) | free search, CDCL loop: 432 / 113 / 19 / 7 341 / 2 to 6 | not run | free search, CDCL loop: 513 / 129 / 15 / 8 124 / 1 to 5 (unverified) | not run |
| 2026-12-05 to 06 | D-0335, series7 | `997ad258` (main: D-0320 and D-0322 merged, lns3 with the walk and `ef` the defaults) | `bae58e4f` (**flambda**; the plain release build `bd7bf148` writes the same proofs on 10 test models) | D-0331's settings, fataepyc-04, ONE pool of 92 slots for 32 drivers (one per arm and edition), each edition longest first, `CHECK_STOPPED=0`, 28 big-proof slots; D-0331's flattened files (mznlib unchanged); written up by laptop-series7doc after agent-series7 stopped | free search, CDCL loop: 417 / 119 / 22 / 7 218 / 2 to 5 | not run | free search, CDCL loop: 482 / 128 / 14 / 8 004 / 1 to 4 (unverified) | not run |
| 2026-12-05 | D-0331, series6 | `432647c` (main: the merge of D-0330 `df74db16` plus WORKLOG commits) | `0ecbf564` (**flambda**; the plain release build `584f8cc4` writes the same proofs on 10 test models, and the default writes `--cdcl`'s bytes on all 10) | D-0306's settings, fataepyc-04, 92 in all; arms A and C side by side, 32 drivers of 2 to 4 workers, one per arm and edition (A 55 workers, C 37), `CHECK_STOPPED=0`, 28 big-proof slots; D-0306's flattened files (mznlib unchanged); the free search is the CDCL loop (D-0330) | free search, CDCL loop: 398 / 116 / 20 / 7 236 / 2 to 5 | not run | free search, CDCL loop: 454 / 128 / 14 / 8 024 / 1 to 4 (unverified) | not run |
| 2026-12-02 | D-0310, series5 | `0dec27a` (main, the merge of D-0308 plus a claim) | `363c9154` (**flambda**; the plain release build `8ec382be` writes the same proofs on 10 test models) | D-0306's settings, fataepyc-04, 92 in all; the proof arm ALONE, sixteen drivers of 5 or 6 workers, one edition each, `CHECK_STOPPED=0` in every edition; D-0306's flattened files (mznlib unchanged) | free search: 371 / 103 / 19 / 6 703 / 2 to 8 | not run | not run (D-0306's stands) | not run |
| 2026-12-01 to 02 | D-0306, series4 | `9b600d7d` (main; the series commit `c3cba2be` adds harness options only) | `33fd8985` (**flambda**, D-0302; the plain release build `8d7b9b86` writes the same proofs on 10 test models) | D-0266's settings, fataepyc-04, 92 in all; arms A and C only; A's editions 2026 and 2025 with `CHECK_STOPPED=1`, the others 0; A run by several drivers (D-0306 section 3); flattened again (1 575, the same 25 fail); one checker memory death at 64 GB, on a stopped run | free search: 374 / 104 / 46 / 6 612 / 2 to 8 | not run | free search: 457 / 123 / 28 / 7 255 / 1 to 6 (unverified) | not run |
| 2026-11-28 to 29 | D-0266, series-20261128 | `676ebd0` (main after gate 141, the free search as default) | `aedfd1c6` | D-0227's settings, fataepyc-07, PAR 22 per arm, 88 in all, `CHECK_STOPPED=0`; flattened again with this commit's mznlib (757 of 1 575 differ, the same 25 fail) | free search: 375 / 105 / 55 / 6 573 / 2 to 8 | `--fixed-search`: 339 / 81 / 61 / 4 771 / 4 to 11 | free search: 452 / 122 / 40 / 7 204 / 2 to 6 (unverified) | `--fixed-search`: 413 / 97 / 40 / 5 364 / 2 to 9 (unverified) |
| 2026-11-26 to 27 | D-0227, series-20261126 | `73b4cab` (main `6c9cf97` plus the series branch, no change under `lib/` or `bin/`) | `fa2d4ee4` | D-0203's settings, fataepyc-07, PAR 22 per arm, 88 in all; `CHECK_STOPPED=0` | 311 / 79 / 65 / 4 442 / 4 to 11 | 356 / 98 / 55 / 6 277 / 2 to 8 | 352 / 92 / 44 / 4 922 / 2 to 10 (unverified) | 419 / 111 / 41 / 6 803 / 2 to 7 (unverified) |
| 2026-11-24 to 25 | D-0229, series-20261124-fnoproof, main | `36e8cc0` | `ef2f76c8` | D-0203's settings, fataepyc-04, 46 in parallel beside the next row | not run | not run | not run | 420 / 112 / 84 / 6 590 / 2 to 7 (unverified) |
| 2026-11-24 to 25 | D-0229, series-20261124-fnoproof, reference | `e1971f6` | `f244c35a` | D-0203's settings and flattened files, fataepyc-04, 46 in parallel beside the previous row | not run | not run | not run | 401 / 108 / 125 / 6 288 / 2 to 8 (unverified) |
| 2026-11-23 to 24 | D-0210, observation, 64 GiB, fataepyc-07 | `e1971f6` (harness), same source as D-0203 | `f244c35a` | bits default, no proof cap, 64 GiB address space, `--max-heap-mb 32768`; arms A and C only, PAR 40 | 304 / 76 / 60 / 4 323 / 4 to 11 (3 more OPT complete but TIMEOUT-CHECK) | not run | 344 / 86 / 48 / 4 782 / 2 to 11 (unverified) | not run |
| 2026-11-23 to 24 | D-0203, series-20261123 | `f827518` (main `f6c62db` plus the series tooling, no change under `lib/` or `bin/`) | `f244c35a` | bits default (D-0201), no proof cap, 16 GiB address space, heap budget 8 GiB, veripb 64 GB cgroup | 302 / 74 / 164 / 4 043 / 5 to 12 | 346 / 95 / 138 / 5 799 / 2 to 9 | 340 / 86 / 157 / 4 428 / 4 to 11 (unverified) | not run |
| 2026-11-20 to 22 | D-0185, m10t5 | `10b3507` | `7c880bce` | order encoding by default, 16 GB proof cap, 16 GiB address space (also covers veripb), heap budget 8 GiB | 251 / 72 / 314 / 2 789.4 / 6 to 12 | 265 / 97 / 336 / 3 580.6 / 4 to 12 | 296 / 84 / 398 / 3 237.1 / 6 to 12 (unverified) | not run |
| 2026-11-20 to 21 | D-0175, m8t4, arm `none` (order) | `ec53df4` | `492638b9` | order encoding, 16 GB proof cap, 16 GiB, heap budget 8 GiB; proof arms only, PAR 20 per arm | 245 / 70 / 320 / 2 712.4 / 6 to 12 | not run | not run | not run |
| 2026-11-20 to 21 | D-0175, m8t4, arm `w0` (`--bits-above 0`) | `ec53df4` | `492638b9` | the same binary, bits encoding on every variable | 287 / 71 / 277 / 3 441.3 / 5 to 12 | not run | not run | not run |
| 2026-11-13 to 14 | D-0133 (baseline of M8-bits-encoding-T4) | `f158c9f` | `a6327dc6` | order encoding, 16 GB proof cap, 16 GiB, 30 in parallel | 184 complete (224 verified in all) / 48 printed / 205 / 2 316.7 / 6 to 12 | not run | not run | not run |
| 2026-11-02 | D-0121 (M7-T26, sixteen editions side by side), score from D-0185's table | empty | empty | order encoding, width wall, 8 GiB heap budget, 16 GB proof cap | 169 complete, all verified / empty / 543 / 1 885.0 / 6 to 12 | not run | not run | not run |

**Other solvers on the same editions.** Not baguette, so not in the table above: the reference
solvers, run on the same instances and settings as a baguette series, same cell format. GCS's
complete answers count only when VERIFIED (`challenge_rank.py --solver=gcs --demote-gcs`); Chuffed
logs no proof and its counts are what it printed.

| Date | Record | Solver | Binary | Settings | Cell |
|---|---|---|---|---|---|
| 2026-11-30 to 12-01 | D-0281, readme-free | GCS `-f`, proof | `fzn-glasgow` `ebffdc08` | D-0211's settings and instances with `-f` (free search), fataepyc-07, PAR 32; score and ranks in the FREE category | 91 / 27 / 5 / 6 739 / 10 to 24 (179 / 56 printed; 113 TIMEOUT-CHECK) |
| 2026-11-30 | D-0281, readme-free | Chuffed `-f`, no proof | bundle 2.10.1 `d3079869` | the same, PAR 40; FREE category | 789 / 171 / 0 / 21 071 / 1 to 4 (unverified) |
| 2026-11-24 to 25 | D-0211, node07-gcs | GCS, proof | `fzn-glasgow` `ebffdc08` | D-0203's settings and instances, fataepyc-07, PAR 32 | 97 / 44 / 5 / 2 792 / 6 to 12 (210 / 69 printed; 135 TIMEOUT-CHECK) |
| 2026-11-24 | D-0211, node07-gcs | Chuffed, no proof | bundle 2.10.1 `d3079869` | the same, PAR 40 | 634 / 136 / 0 / 8 466 / 1 to 4 (unverified) |

Notes on the rows.

- D-0185 gives its B rank in the free category too (8 to 23 of 14 to 27 entrants). The cell above
  is the fixed-category reading its last column gives, which is the one the later rows use.
- D-0133 says 184 complete answers and 224 verified in all, and does not split the 224 into
  OPT+UNSAT and SAT, so the two numbers are given as the record words them.
- D-0210's ranks come from the `rank_A_*.txt` and `rank_C_*.txt` of
  `/cluster/arthur/baguette-results/node07-64g/`, the verified count and scores from the record. It
  is on branch `wave60-node07`, not yet on main when this row was written; its SAT counts were added
  to the record on 2026-11-26 and copied here then.
- D-0121 and D-0133 predate the series driver. Their rows come from the record's tables, and the
  binary of D-0121 is not recorded there.
- Scores and ranks are only comparable between rows with the same entrants and the same scoring
  script, and the counts only between rows that share a proof cap (see Differing settings).

## Per-node factor, one row per run of `scripts/factor_lane.sh` (M17-bench-series-T6, D-0256)

Run at each series (`make factor`), newest first. A cell is the geometric mean over the family's
instances of baguette's instructions per unit over the reference's, in four configurations:
**default with proof / default `--no-proof` / `--cdcl` with proof / `--cdcl --no-proof`**. The
unit is the node where the trees are the same and the failure elsewhere (always for `--cdcl`);
the lane's `factor.txt` says which, per instance. The instances and references are
`bench/factor/plan.tsv` (alldiff costas14, element jr63, linear mknap2-1, clauses QR48 with 3
fixed, sat3 three planted 3-SAT at 200 variables, cumulative rcpsp 11 at 60 and 66). Copy the row
the lane prints. A row whose lane failed says why in Settings.

| Date | Record | Commit | Binary | Settings | alldiff | element | linear | clauses | sat3 | cumulative |
|---|---|---|---|---|---|---|---|---|---|---|
| 2026-11-28 | D-0266 | `f5ebf475` (the series branch: main `d2e66b6`, the same source as `676ebd0`, plus a WORKLOG claim) | `aedfd1c6` (release, the series binary) | fataepyc-06, -j 8, 542 s; lane rc 0, 36 proofs verified | 196 / 122 / 222 / 147 | 92.6 / 38.1 / 88.8 / 37.6 | 153 / 143 / 182 / 174 | 57.3 / 30.4 / 51.6 / 26.7 | 13.2 / 9.22 / 12.5 / 8.64 | 94.6 / 17.9 / 135 / 18.1 |
| 2026-11-27 | D-0256 | `3e60e8c` (main; the branch adds only the lane) | `c79a6b06` (release) | fataepyc-06, -j 8, 389 s; lane rc 1: costas14's `--cdcl` proof REJECTED | 196 / 122 / 222 / 147 | 92.6 / 38.1 / 88.8 / 37.6 | 153 / 143 / 182 / 174 | 57.3 / 30.4 / 51.6 / 26.7 | 13.2 / 9.22 / 12.5 / 8.64 | 94.6 / 17.9 / 135 / 18.1 |
| 2026-11-23 | D-0207 (by hand, before the lane) | `3dc1a81` | `f244c35a` (release) | the same files; default only; per node on the same tree, cumulative not given | 503 / 416 / not run / not run | 115 / 59 / not run / not run | 592 / 581 / not run / not run | 66 / 37 / not run / not run | not run | not given |

The rows of D-0266 and D-0256 are equal to the three digits shown, on two binaries. Checked by D-0281
(2026-11-30): neither was copied. Each is the row its own lane printed, D-0266's in
`/cluster/arthur/baguette-results/series-20261128/factor.log` (binary `aedfd1c6`, commit `f5ebf475`, 542 s)
and D-0256's in `/scratch/arthur/factor-runs/run2/factor.txt` on fataepyc-06 (binary `c79a6b06`, 389 s;
copied to `/cluster/arthur/baguette-results/readme/factor_d0256_run2.txt`). D-0266's lane compares each of
its 36 lines with the reference recorded on `c79a6b06`, and the instructions per unit moved by 0.22 % at
most (rcpsp11_66, `--cdcl` with proof), with the same node and failure counts except sat3_200_3 under `--cdcl`
(3 357 nodes and 2 490 failures against 3 358 and 2 491). The lane runs every
configuration under `--fixed-search` (pinned in `6b127c2c`, M19-config-T1), so D-0261's change of the
default does not reach it, and nothing merged between `3e60e8c` and `676ebd0` changed the per-node work on
these nine instances. The one difference between the two runs is a verdict: costas14's `--cdcl` proof,
REJECTED on `c79a6b06`, is VERIFIED on `aedfd1c6` (D-0257).

## Calibration of the ranks (2026-12-04)
A rank puts our times (fataepyc-04, 06 and 07, all 2 x AMD EPYC 7643) among times measured on each edition's machines. Chuffed of
the MiniZinc 2.10.1 bundle (md5 `d3079869`) takes the place of the official Chuffed entry, in both categories of all sixteen
editions, from two runs on fataepyc-07 at PAR 40 next to other runs of ours (`-f` for D-0281 on 2026-11-30, the fixed search for
D-0211 on 2026-11-24). Ratio is our time (wall plus flatten) over the official one on the instances both completed, geometric mean (count).
Only counts the complete answers only ours / only the official has (free; fixed), load is the mean load on 07 during the edition,
and the last columns are baguette's free rank, published then corrected (`bench/series/calibrate_ranks.py`, data in
`/cluster/arthur/baguette-results/calib-20261204/`).

| Edition | Free rank official/ours (n) | Free ratio | Only | Fixed rank | Fixed ratio | Load free/fixed | D-0310 A | D-0306 A | D-0306 C |
|---|---|---|---|---|---|---|---|---|---|
| 2011 | 1/1 (13) | 0.67 (45) | 6/4; 2/0 | 1/1 (7) | 0.94 (48) | 29/32 | 6 → 5 | 5 → 5 | 2 → 2 |
| 2012 | 1/1 (16) | 0.78 (43) | 8/1; 2/1 | 1/1 (9) | 0.62 (43) | 34/48 | 3 → 4 | 3 → 4 | 3 → 3 |
| 2013 | 1/1 (17) | 2.41 (56) | 12/1; 9/2 | 1/1 (10) | 2.87 (50) | 63/56 | 4 → 4 | 4 → 4 | 4 → 4 |
| 2014 | 1/1 (16) | 0.95 (68) | 2/0; 7/2 | 1/1 (10) | 1.03 (52) | 65/31 | 5 → 5 | 6 → 7 | 4 → 4 |
| 2015 | 1/1 (18) | 1.45 (53) | 1/6; 1/0 | 1/1 (8) | 1.36 (57) | 42/54 | 11 → 11 | 11 → 11 | 10 → 10 |
| 2016 | 2/2 (22) | 1.05 (70) | 3/7; 3/6 | 2/2 (10) | 1.25 (63) | 43/43 | 12 → 10 | 10 → 10 | 9 → 9 |
| 2017 | 1/1 (21) | 1.10 (44) | 2/3; 1/4 | 2/3 (11) | 1.43 (38) | 66/60 | 12 → 12 | 12 → 12 | 12 → 12 |
| 2018 | 1/1 (14) | 0.62 (58) | 0/1; 2/0 | 1/1 (7) | 0.80 (35) | 43/50 | 8 → 8 | 8 → 8 | 7 → 7 |
| 2019 | 1/1 (13) | 1.12 (67) | 2/1; 0/1 | 1/1 (7) | 1.15 (51) | 47/46 | 4 → 4 | 4 → 4 | 3 → 3 |
| 2020 | 2/2 (16) | 0.92 (67) | 1/3; 1/1 | 1/1 (5) | 1.10 (47) | 71/52 | 8 → 8 | 8 → 8 | 6 → 6 |
| 2021 | 3/3 (16) | 0.56 (37) | 0/4; 0/1 | 2/2 (6) | 0.64 (26) | 52/52 | 9 → 11 | 9 → 11 | 7 → 7 |
| 2022 | 3/3 (18) | 0.47 (38) | 6/4; 2/0 | 2/2 (6) | 0.65 (28) | 49/61 | 11 → 11 | 12 → 12 | 9 → 10 |
| 2023 | 2/2 (17) | 0.41 (58) | 5/0; 0/1 | 2/2 (6) | 0.54 (46) | 62/60 | 5 → 5 | 5 → 6 | 4 → 5 |
| 2024 | 3/2 (21) | 0.56 (51) | 4/4; 5/2 | 2/2 (8) | 0.58 (28) | 35/48 | 9 → 9 | 9 → 9 | 6 → 9 |
| 2025 | 2/1 (20) | 0.49 (52) | 1/0; 2/0 | 2/1 (9) | 0.49 (38) | 43/68 | 8 → 9 | 8 → 10 | 5 → 6 |
| 2026 | 6/2 (26) | 0.53 (44) | 0/0; 1/0 | 1/1 (12) | 0.42 (37) | 57/36 | 13 → 13 | 14 → 15 | 11 → 12 |

Up to 2020 our node runs Chuffed at about the Challenge's speed (pooled 1.03 over 571 instances free, 1.18 over 484 fixed), except in
2013, where ours is 2.4 to 2.9 times slower and the official entry has 20 MiniZinc failures, so that year's Chuffed or flattening
probably differs. From 2021 our node is about twice as fast (0.50 over 280 free, 0.54 over 203 fixed), and every edition's 95 %
interval lies under 1 in both runs. The two runs differ in search, date and load, and their intervals overlap in every edition. The
ratio does not follow the edition's load (29 to 71). baguette's series ran busier (D-0310 at 92 processes, median load 89 on
fataepyc-04, D-0306 median 55), which is outside what this measures. The correction divides each complete baguette time by its
era's pooled free ratio (1.03, then 0.50 from 2021) and applies the edition's own limit (900 s in 2011 to 2014, where our runs had
1 200 s). An answer past the limit is no longer complete, and an OPT keeps its last incumbent. It brings our Chuffed within one place
of the official entry in every edition. The ranges of the README and the paper become 4 to 13 for D-0310 (3 to 13), 4 to 15 and 2
to 12 for D-0306 (3 to 14, 2 to 12), with up to 3 places lost from 2021 (2024 without proof) and one at most to the 900 s limit.
One or two places is noise, since in 2016 places 10 to 12 are 1.2 points apart. Limits are one solver and one run per search,
Chuffed's and MiniZinc's versions mixed into the ratio, mostly easy instances behind it, and no timeout turned into an answer.

D-0331 (2026-12-05, agent-series6), the same correction by `calibrate_ranks.py --arm=... --arm-trusted=...` (`/cluster/arthur/baguette-results/series6/tables/calibration.txt`): the free-category ranges become 3 to 11 with proof (3 to 10 raw) and 2 to 9 without (2 to 9 raw). The places lost are 2021 and 2022 with proof (10 to 11 each), 2024 and 2026 without (6 to 8, 8 to 9).

D-0335 (2026-12-05 to 06, agent-series7), the same correction (`/cluster/arthur/baguette-results/series7/tables/calibration.txt`, era column): the free-category ranges stay 3 to 11 with proof and 2 to 9 without (the same raw). With proof 2011 gains a place (4 to 3) and 2021, 2023 and 2024 lose one each; without proof 2015 gains one (7 to 6) and 2023, 2024 and 2026 lose one each.

D-0351 (2026-12-11, agent-series8), the same correction (`/cluster/arthur/baguette-results/series8/tables/calibration.txt`, era column): the free-category ranges are 2 to 11 with proof and 2 to 9 without, the same as raw (D-0335: 3 to 11 and 2 to 9). With proof 2015 gains a place (10 to 9) and 2011, 2021 and 2026 lose one each and 2025 two (8 to 10); without proof 2023, 2024 and 2026 lose one each and 2021 two (5 to 7).

D-0370 (2026-12-12 to 13, agent-series9), the same correction (`/cluster/arthur/baguette-results/series9/tables/calibration.txt`, era column): the free-category ranges are 2 to 11 with proof (2 to 10 raw) and 2 to 9 without (the same raw; D-0351: 2 to 11 and 2 to 9). With proof 2021, 2022 and 2023 lose a place each (7 to 8, 10 to 11, 5 to 6) and 2025 two (8 to 10); without proof 2024 loses two (6 to 8).

D-0378 (2026-12-13, agent-series9), the same correction (`/cluster/arthur/baguette-results/series10/tables/calibration.txt`, era column): the free-category ranges are 2 to 11 with proof (2 to 10 raw) and 2 to 9 without (2 to 8 raw; D-0370: 2 to 11 and 2 to 9). With proof 2022 and 2025 lose two places each (9 to 11, 5 to 7) and 2024 three (6 to 9); without proof 2022 and 2025 lose one each (8 to 9, 4 to 5).
D-0388 (2026-12-14, agent-series11), the same correction (`/cluster/arthur/baguette-results/series11/tables/calibration.txt`, era column): the free-category ranges are 2 to 11 with proof (2 to 11 raw) and 2 to 10 without (2 to 9 raw; D-0378: 2 to 11 and 2 to 9). With proof 2024 loses three places (6 to 9) and 2025 two (6 to 8); without proof 2021, 2023 and 2026 lose one each (5 to 6, 4 to 5, 9 to 10) and 2015 gains one (6 to 5).

D-0389 (2026-12-14, agent-series12), the same correction (`/cluster/arthur/baguette-results/series12/tables/calibration.txt`, era column): the free-category ranges are 2 to 10 with proof (2 to 10 raw) and 2 to 9 without (2 to 9 raw; D-0388: 2 to 11 and 2 to 10, D-0378: 2 to 11 and 2 to 9). With proof 2024 loses three places (6 to 9) and 2025 one (5 to 6); without proof 2025 loses one (4 to 5).

D-0395 (2026-12-15, agent-series13), the same correction (`/cluster/arthur/baguette-results/series13/tables/calibration.txt`, era column): the free-category ranges are 2 to 10 with proof (2 to 10 raw) and 2 to 9 without (2 to 8 raw; D-0389: 2 to 10 and 2 to 9). With proof 2022 loses a place (9 to 10) and 2024 three (6 to 9); without proof 2021, 2022, 2025 and 2026 lose one each (5 to 6, 8 to 9, 4 to 5, 8 to 9).
