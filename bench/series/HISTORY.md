# Challenge series, one row each, newest first

A series is the sixteen MiniZinc Challenge editions (2011 to 2026, 1 600 instances) run on one
solver binary in arms. A row is produced by `bench/series/run_series.sh` (the clone, the release
build and its md5, the arms, `read_series.sh` for the tables), then
`tools/compare/readme_table.py SERIES_DIR` writes the README's performance section from the same
tables. Add the row here in the same commit as the regenerated README section. Since D-0281 the section opens
with one comparison table per search against GCS and Chuffed (`--free-competitors`, `--fixed-competitors`); the
command of its last regeneration is `/cluster/arthur/baguette-results/series5/readme/regen.sh` (D-0310; D-0306's is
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
