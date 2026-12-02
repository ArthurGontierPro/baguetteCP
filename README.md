# baguette

A constraint programming solver with VeriPB proof logging and higher-order explanations.

baguette reads FlatZinc, solves, and writes a pseudo-Boolean proof that an independent checker
verifies. The proof is a primary output of every run. Every pruning the solver makes has to
justify itself in the proof, and an answer whose proof the checker rejects counts as a failed run.

Written in OCaml 5, single-threaded, deterministic.

## What it does

| Area | What baguette has |
|---|---|
| Input | FlatZinc over integers and Booleans (`docs/SPEC.md` §2.1), directly or through MiniZinc with its own library `mznlib/`. Also `.scp`, the format of CakeML's `cake_pb_cp` (D-0230), for the end-to-end verification. A `.scp` that asks for `enumerate` is refused, because baguette does not enumerate solutions (D-0280) |
| Problems | satisfaction, minimisation, maximisation, every improving solution (`-i`, or `-a` on an optimisation model) |
| Proof | VeriPB 3.0, checked by VeriPB 3.0.2. The proof covers the encoding, every propagation, every learned constraint and the final claim (UNSAT, a solution, or optimality bounds) |
| End-to-end verification | under `--e2e`, the proof can also be checked against the `.opb` produced by `cake_pb_cp`, CakeML's verified encoder, so the encoding of the model is no longer trusted. At the last recorded run (D-0276), 269 of the 304 test models verified this way and 35 were skipped (`make e2e`) |
| Integer encoding | order encoding, or a binary (bits) encoding for wide domains. Bits is the default (`--bits-above 0`), `--bits-above none` gives the order encoding everywhere |
| Linear and arithmetic | `int_lin_le`, `int_lin_eq`, `int_lin_ne` and their reified forms, `int_le`, `int_lt`, `int_eq`, `int_ne` and their reified forms, `int_times`, `int_div`, `int_mod`, `int_abs`, `int_min`, `int_max` |
| Booleans | `bool_clause`, `array_bool_and`, `array_bool_or`, `bool_eq`, `bool_not`, `bool2int`, and the rest of the Boolean family through `mznlib` |
| Global constraints, native | `all_different_int` (domain consistent: Hall intervals on the bounds, then a matching over the values), `global_cardinality` (open, closed, low/up), `array_int_element`, `array_int_maximum`/`minimum`, `cumulative` and `disjunctive` (time-table), `regular` and `table` (domain consistent), `inverse`, `member`, `circuit` (with Chuffed's no-subtour rule) |
| Global constraints, through `mznlib` | `bin_packing`, `bin_packing_capa` and `bin_packing_load` (one linear row per bin), `diffn` and `diffn_nonstrict` (pairwise rows plus two `cumulative` relaxations). The capacity rows of the two relaxations are rows of the model, so the proof uses them without deriving them (D-0213). `nvalue`, the reified `all_equal`, `alldifferent_except` and `all_different(xs, S)` (D-0233), `lex_less` and `lex_lesseq` over integers and Booleans, hence `lex_greater`, `lex_chain_*` and `lex2` (D-0239) |
| Learning | 1UIP clause learning, the clause minimised over the order ladder (MiniSat's removal of root-level and re-derivable literals exists behind `BAGUETTE_MINIMISE` and is off by default, D-0241), and pseudo-Boolean conflict analysis (linear combination plus division or rounding), with a swappable retention policy for the learned database |
| Explanations | each pruning carries a declarative reason (an `Explanation` value), turned into `pol` or `rup` steps only when the proof needs them. Reasons are hash-consed so shared sub-proofs are written once |
| Search | free search by default since D-0261 (the activity order alternating with the model's annotation at each Luby restart, phase saving). The fixed search, the annotation alone (first-fail, smallest value when there is none) with no restarts, with `--fixed-search`. A conflict-driven search, where the learned clause decides the backjump, is available with `--cdcl` (or `BAGUETTE_CDCL=1`) and off by default (D-0219) |
| Without proof | `--no-proof` runs the same search without writing a proof, as a measurement tool. Its answers are unverified |
| Limits | `--time-limit`, `--max-heap-mb` (a clean refusal before memory runs out), caps on encoding size |
| Symmetries | `tools/symmetry/` finds model symmetries with dejavu, outside the solver (`make sym`) |

Floats, set variables and multi-objective optimisation are out of scope (`docs/SPEC.md` §1).

## Performance on the MiniZinc Challenge

All sixteen editions of the MiniZinc Challenge (2011 to 2026, 1 600 instances, 1 575 flattened), run with the Challenge's own settings: 1 200 s per instance, 16 GiB of memory, one thread, on an AMD EPYC 7643. An answer with a proof counts only when VeriPB verifies the proof. Measured on 2026-12-01/02 (`docs/DECISIONS.md` D-0306, flambda binary `33fd8985`, commit `c3cba2b`).

### Free search: baguette, GCS and Chuffed

baguette's default search (the free search since D-0261) against GCS `-f` and Chuffed `-f`, on the same 1 600 instances. A complete answer with a proof counts only when VeriPB verifies the proof. GCS does not learn in these runs (its `--restarts`, which keeps nogoods across restarts, is off by default and was not set), while Chuffed and baguette learn from conflicts. Chuffed logs no proof.

| Instances | baguette, with proof (`33fd8985`, 2026-12-01/02, D-0306) | GCS `-f`, with proof (`ebffdc08`, 2026-11-30/01, D-0281) | baguette, `--no-proof` (`33fd8985`, 2026-12-01/02, D-0306) | Chuffed `-f`, no proof (`d3079869`, 2026-11-30, D-0281) |
|---|---|---|---|---|
| Complete answers (optimal, UNSAT, or a solution of a satisfaction model) | 524 | 235 | 580 (unverified) | 960 (unverified) |
| of which the proof is verified | 478 | 118 | not applicable | not applicable |
| of which VeriPB hit its time limit (3 600 s) | 46 | 113 | not applicable | not applicable |
| of which VeriPB failed (its memory, or another error) | 0 | 4 | not applicable | not applicable |
| Solver timeout at 1 200 s with a solution, not complete | 825 | 700 | 804 | 541 |
| Solver timeout, no solution | 180 | 596 | 163 | 65 |
| Incompatible: not flattened by the solver's own library | 25 | 19 | 25 | 19 |
| Incompatible: refused by the solver | 1 | 5 | 1 | 0 |
| Memory: a clean refusal | 45 | 0 | 27 | 0 |
| Memory: a crash | 0 | 39 | 0 | 7 |
| Crash | 0 | 6 | 0 | 8 |
| **Proofs rejected by VeriPB** | **0** | **0** | not applicable | not applicable |
| Instances that call a global the solver's library does not redefine, so MiniZinc decomposes it | 554 | 70 | 554 | 612 |

The rows from the complete answers to the crashes add up to the 1 600 instances (checked when this table was written); the "of which" rows split the complete answers. The last row is not an outcome. It counts the instances whose model calls at least one global constraint (`tools/compare/challenge_globals.py`, with that solver's library) for which the library has no `fzn_` redefinition, so that MiniZinc's standard library decomposes it. A redefinition can itself be a decomposition (baguette's `bin_packing`, `diffn`, `nvalue` and `lex` are), so the row is a lower bound.

Rank in the free-search category of each edition, each solver inserted alone among that year's official entrants by `tools/compare/challenge_rank.py` (a complete answer whose proof is not verified is demoted, for GCS as for baguette):

| Edition | 2026 | 2025 | 2024 | 2023 | 2022 | 2021 | 2020 | 2019 | 2018 | 2017 | 2016 | 2015 | 2014 | 2013 | 2012 | 2011 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| official entrants | 26 | 20 | 21 | 17 | 18 | 16 | 16 | 13 | 14 | 21 | 22 | 18 | 16 | 17 | 16 | 13 |
| baguette, with proof | 14 | 8 | 9 | 5 | 12 | 9 | 8 | 4 | 8 | 12 | 10 | 11 | 6 | 4 | 3 | 5 |
| GCS, with proof | 24 | 17 | 22 | 14 | 18 | 16 | 15 | 13 | 15 | 22 | 22 | 19 | 16 | 16 | 14 | 10 |
| baguette, without proof | 11 | 5 | 6 | 4 | 9 | 7 | 6 | 3 | 7 | 12 | 9 | 10 | 4 | 4 | 3 | 2 |
| Chuffed, without proof | 2 | 1 | 2 | 2 | 3 | 4 | 2 | 1 | 1 | 2 | 3 | 2 | 2 | 1 | 1 | 1 |

Score summed over the sixteen editions: 13 620 baguette with proof, 6 739 GCS with proof, 14 952 baguette without proof, 21 071 Chuffed without proof.

### Fixed search: baguette, GCS and Chuffed

All four follow the model's search annotation (baguette `--fixed-search`, GCS and Chuffed without `-f`), on the same 1 600 instances. The same tree for all three is the controlled measure of propagation and proof logging. Chuffed logs no proof.

| Instances | baguette, with proof (`aedfd1c6`, 2026-11-28/29, D-0266) | GCS, with proof (`ebffdc08`, 2026-11-24/25, D-0211) | baguette, `--no-proof` (`aedfd1c6`, 2026-11-28/29, D-0266) | Chuffed, no proof (`d3079869`, 2026-11-24, D-0211) |
|---|---|---|---|---|
| Complete answers (optimal, UNSAT, or a solution of a satisfaction model) | 455 | 279 | 510 (unverified) | 770 (unverified) |
| of which the proof is verified | 420 | 141 | not applicable | not applicable |
| of which VeriPB hit its time limit (3 600 s) | 35 | 135 | not applicable | not applicable |
| of which VeriPB failed (its memory, or another error) | 0 | 3 | not applicable | not applicable |
| Solver timeout at 1 200 s with a solution, not complete | 774 | 756 | 749 | 614 |
| Solver timeout, no solution | 285 | 490 | 276 | 192 |
| Incompatible: not flattened by the solver's own library | 25 | 18 | 25 | 19 |
| Incompatible: refused by the solver | 1 | 5 | 1 | 0 |
| Memory: a clean refusal | 60 | 0 | 39 | 0 |
| Memory: a crash | 0 | 43 | 0 | 0 |
| Crash | 0 | 9 | 0 | 5 |
| **Proofs rejected by VeriPB** | **0** | **0** | not applicable | not applicable |
| Instances that call a global the solver's library does not redefine, so MiniZinc decomposes it | 554 | 70 | 554 | 612 |

The rows from the complete answers to the crashes add up to the 1 600 instances (checked when this table was written); the "of which" rows split the complete answers. The last row is not an outcome. It counts the instances whose model calls at least one global constraint (`tools/compare/challenge_globals.py`, with that solver's library) for which the library has no `fzn_` redefinition, so that MiniZinc's standard library decomposes it. A redefinition can itself be a decomposition (baguette's `bin_packing`, `diffn`, `nvalue` and `lex` are), so the row is a lower bound.

Rank in the fixed-search category of each edition, each solver inserted alone among that year's official entrants by `tools/compare/challenge_rank.py` (a complete answer whose proof is not verified is demoted, for GCS as for baguette):

| Edition | 2026 | 2025 | 2024 | 2023 | 2022 | 2021 | 2020 | 2019 | 2018 | 2017 | 2016 | 2015 | 2014 | 2013 | 2012 | 2011 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| official entrants | 12 | 9 | 8 | 6 | 6 | 6 | 5 | 7 | 7 | 11 | 10 | 8 | 10 | 10 | 9 | 7 |
| baguette, with proof | 11 | 9 | 7 | 4 | 7 | 6 | 4 | 4 | 6 | 10 | 7 | 7 | 8 | 6 | 5 | 7 |
| GCS, with proof | 12 | 10 | 9 | 7 | 7 | 7 | 6 | 8 | 7 | 12 | 11 | 9 | 11 | 10 | 9 | 8 |
| baguette, without proof | 7 | 9 | 5 | 3 | 6 | 3 | 2 | 3 | 6 | 8 | 7 | 7 | 6 | 6 | 4 | 4 |
| Chuffed, without proof | 1 | 1 | 2 | 2 | 2 | 2 | 2 | 2 | 1 | 4 | 3 | 2 | 1 | 1 | 1 | 1 |

Score summed over the sixteen editions: 4 771 baguette with proof, 2 792 GCS with proof, 5 364 baguette without proof, 8 466 Chuffed without proof.

### The series: baguette's two arms

| Outcome per instance | Default search, with proof | Default search, `--no-proof` |
|---|---|---|
| Optimal or UNSAT, proof verified | 374 | 457 (unverified) |
| Satisfiable, proof verified | 104 | 123 (unverified) |
| Complete answer, VeriPB hit its time limit (3 600 s) | 46 | not applicable |
| Solution found, not proved optimal, proof verified | 48 | not applicable |
| Solution found, not proved optimal, proof not verified | 777 | 804 |
| Timeout at 1 200 s, no solution | 180 | 163 |
| Refused by the solver (its memory budget, or a model it does not take) | 46 | 28 |
| Crash | 0 | 0 |
| **Proofs rejected by VeriPB** | **0** | not applicable |
| Optimisation runs that printed an objective value (optimal ones included) | 1 217 | 1 245 |

The first rows down to the rejected proofs add up to the 1 575 instances, checked when this table was written. A check that ran out of time or memory is the checker's limit, not a rejected proof, so it is counted apart.

What proof logging costs, over the instances both runs complete, comparing the run without proof to the run with proof:

| | median ratio (no proof / proof) |
|---|---|
| wall time | 0.47 |
| peak memory | 0.78 |
| nodes per second | 1.95 |

Without proof, 18 instances that hit the memory budget or a crash with proof become ordinary attempts, and 7 of them end with a complete answer.

The 478 verified proofs (all proof arms) have a median size of 232 MB, the largest is 21.9 GB and together they were 644.8 GB. They are deleted once checked, their sizes stay in the tables.

baguette's score summed over the sixteen editions, each arm in the category of its search: 13 620 with proof (free category), 14 952 without proof (free category).

The series before this one, D-0266 (release `aedfd1c6`, commit `676ebd0`, the same settings, four arms), verified 480 answers with proof under the free search and 420 under `--fixed-search`, and completed 574 and 510 without proof.

How to read these numbers.

- Since D-0261 the default is the free search, and the fixed search is `--fixed-search`. This series ran the two
  arms of the free search only, with proof and with `--no-proof`. The fixed table above therefore keeps baguette's
  `--fixed-search` arms of the series before (D-0266, binary `aedfd1c6`, 2026-11-28 and 29), as its column
  headers say, and it compares an older baguette than the free table does.
- This series ran a flambda build, `33fd8985` (`make release-flambda`, D-0302), where the series before ran the
  plain release build. Its commit `c3cba2b` is main `9b600d7d` plus two commits that touch the series harness only.
  The plain release build of the same commit is `8d7b9b86`. On 10 test models the two builds write the same bytes
  of answer, `.opb` and `.pbp` (D-0306). That comparison was made on these 10 models and on no Challenge instance.
- The series ran on fataepyc-04 (the same processor), where the instances were flattened again with this commit's
  mznlib, which is the mznlib of the series before. 1 575 flatten and the same 25 do not.
- Against the series before (D-0266, binary `aedfd1c6`) and under the same search, the verified answers with proof go from 480
  to 478 and the complete answers without proof from 574 to 580. The summed scores in the free category go from
  13 503 to 13 620 and from 14 797 to 14 952. In the fixed category, where `bench/series/HISTORY.md` scores every
  arm, they go from 6 573 to 6 612 and from 7 204 to 7 255. On the instances complete in both series the median
  wall time is 0.94 of what it was with proof (474 instances) and 0.90 without (570), nodes per second rise by a
  median of 1.07 and 1.13, and peak memory falls to 0.82 and 0.81. These ratios mix the flambda build with the
  changes of main since `676ebd0`, and this series cannot separate the two. Node load alone moves about 12 answers
  on 1 575 (D-0252, D-0267), so the difference of two verified answers is within the noise.
- The proof arm did not check the proofs of stopped runs the same way in every edition. In the editions 2026 and
  2025 the proof of a run stopped by the time limit with a solution was checked too, because a harness variable
  was left at its default by mistake. In the other 14 editions such a proof was not checked, as in the series
  before. This changes two rows only, those of a solution found and not proved optimal. 48 of these solutions have
  a verified proof here against 20 in the series before, and 22 of the 48 are runs stopped by the time limit. No
  complete answer is counted differently.
- No proof was rejected. One check ended on the checker's memory. On `2023_multi-agent-graph-coverage_rnd_n75_p1000_c50_s1`
  VeriPB was killed at its 64 GB limit after 142 s, on a 23.7 GB proof. The solver's heap budget had stopped that
  run at 367 s with a solution and no optimality claim, so the instance is counted with the solutions whose proof
  is not verified, and no table has a row for it.
- More runs end before 1 200 s with a solution and no optimality claim than in the series before. They are 72 with proof
  and 52 without, against 49 and 10. The one run read in each arm was stopped by the heap budget during the search.
  The rise has not been investigated. The comparison table counts these runs in its row of solver timeouts with a
  solution, although they stopped earlier than 1 200 s.
- The editions 2011 to 2014 had a limit of 900 s and baguette ran them with 1 200 s, so their ranks and
  scores favour baguette. A fair comparison on these four editions needs a run at 900 s.
- The solver has 16 GiB of address space, and it refuses an instance when its own heap reaches 8 GiB, or before
  the search when a lower bound of its encoding's heap already exceeds what the run has (D-0263). Of the 46
  refusals with proof, 45 are that budget and 1 is a declaration the solver does not take. The series before
  counted 55 refusals with proof and 40 without, and this one counts 46 and 28.
- GCS and Chuffed were not run again for this series. In the free table their columns are the runs of D-0281
  (2026-11-30 and 12-01, on fataepyc-07, the same settings, each instance flattened with the solver's own
  library). In the fixed table they are the runs of D-0211 (2026-11-24 and 25). Each column names its binary and
  date. GCS and Chuffed are run again when their binary changes, so a column can be older than the series.
- Verified answer for verified answer, baguette has 478 complete answers with a verified proof in the free search and
  GCS 118. 103 are verified in both, 375 in baguette only and 15 in GCS only. In the fixed search, with baguette's
  arms of D-0266, the counts are 420 and 141, with 127 in both, 293 in baguette only and 14 in GCS only. GCS verifies
  fewer answers under `-f` than under the annotation (118 against 141), and it does not learn in either run.
- About half of GCS's complete answers cannot be checked within the hour (113 of 235 in the free search, 135 of 279 in the
  fixed one), against 46 of 524 for baguette in the free search and 35 of 455 in the fixed one. GCS wrote 164 TB of
  proof over the free campaign, all of it deleted once its run ended or was checked. baguette's proof arm wrote
  16.1 TB here.
- Chuffed, which logs nothing, is the scale. Without proof, baguette completes 580 answers against Chuffed's 960 in the
  free search and 510 against 770 in the fixed one.
- A node is still expensive. On the factor lane's plan a node with proof costs from 13 to 196 times the instructions
  of the reference solver's (`make factor`, the row of `bench/series/HISTORY.md`). That lane was last run on
  `aedfd1c6`, the binary of the series before.
- The scoring script reproduces the organisers' pairwise scores exactly for 2013 to 2026, but not for
  2012 (816 of 81 200 differ) and 2011 (137 of 60 000), so the ranks and the part of the summed
  scores from these two editions are approximate, in every series.

`bench/series/HISTORY.md` has one row per series.

## Getting started

```sh
scripts/bootstrap.sh     # once: installs opam, OCaml 5, dune, dependencies
make build
make test
make release             # optimised binary in _build_release/default/bin/main.exe
```

## Usage

```sh
baguette model.fzn                          # solve, keep the proof as ./model.opb and ./model.pbp
baguette model.fzn --proof out              # solve, write the proof as out.opb and out.pbp
veripb out.opb out.pbp                      # verify
baguette model.fzn --fixed-search           # the fixed search: the model's annotation, no restarts
baguette model.fzn --no-proof               # solve without a proof (the answer is unverified)
```

Every run writes its proof and keeps it. Without `--proof` the two files are named after the
model and go in the current directory, replacing those of an earlier run of the same model.

`baguette --help` lists every option.

The exit status is 0 when the run solved the model (SAT or UNSAT) or was stopped by
`--time-limit`, 2 for a usage error or a malformed model, 3 for a model outside the supported
subset, 4 for an internal invariant failure, 5 when a resource budget (`--max-heap-mb`, the
encoding caps) was exhausted before any solution was printed, and 6 when a file could not be
written (a missing directory or a full disk), in which case the proof is incomplete (D-0248).

### From MiniZinc

`tools/baguette.msc` registers baguette as a MiniZinc solver, with its own library for the
global constraints it handles natively.

```sh
export MZN_SOLVER_PATH=$PWD/tools
minizinc --solver baguette model.mzn data.dzn                  # solve, keep ./baguette-proof-<date>-<time>-<pid>.opb, .pbp
minizinc --solver baguette --proof out model.mzn data.dzn      # and write out.opb, out.pbp
minizinc --solver baguette -t 300000 -s model.mzn data.dzn     # 300 s limit, statistics
```

MiniZinc hands baguette a temporary `.fzn` and not the name of the `.mzn`, so without
`--proof` the proof is kept as `./baguette-proof-YYYYMMDD-HHMMSS-PID.opb` and `.pbp` (the run's start
time and process id, so two runs never share it), and baguette says so on stderr. `--no-proof` works through MiniZinc too.

baguette accepts the MiniZinc standard flags `-a -i -f -n -p -r -s -t -v`. It runs on one
thread and draws no random numbers, so `-p` and `-r` are accepted and change nothing. `-f`
changes nothing either, because the free search is already the default. MiniZinc runs without
`-f` still get the free search, so a run that must follow the model's annotation (the fixed
category of the MiniZinc Challenge) passes `--fixed-search`:

```sh
minizinc --solver baguette --fixed-search model.mzn data.dzn
```

### Search

By default (since D-0261) baguette runs the free search, as Chuffed does under `-f`. The search
alternates between the model's annotation and an activity order at each Luby restart, and it
keeps the last value of each variable (phase saving). It is the same as `--search alternate
--restarts luby --phase-saving`, and `-f` names it too.

With `--fixed-search` baguette follows the model's search annotation alone. A model without
one is searched first-fail with the smallest value first. There are no restarts. This is the
fixed search of the MiniZinc Challenge, and it was the default until D-0261.

On either search, `--search`, `--restarts` and `--phase-saving` replace their own part of it.
The free search is stronger in aggregate (the Challenge series above, D-0266: 375 verified optima
and UNSAT answers against 339), but not on every model, because a good annotation can lose its proof
of optimality under it. In that series 41 instances end optimal under `--fixed-search` and at the
time limit under the default, and 82 the other way round. Both write a proof the checker verifies.

`--cdcl` replaces the default depth-first search with the CDCL loop of lazy clause
generation: after a conflict, the learned clause sends the search back to the level where it
asserts a literal and propagates there, and no branch nogood is written. It is off by default
(D-0219). With it, `--chrono T` goes back a single level whenever the jump would skip more
than T levels (chronological backtracking, D-0224).

An `all_different` is stated in the `.opb` by one clause per pair of variables and shared
value while that table has at most 16 000 000 rows, and by one at-most-one row per value above
(`BAGUETTE_ALLDIFF_ROWS=auto`, the default, D-0272 amendment); `pairs` and `amo` force one
form, and `--e2e` uses the pairwise rows.

`BAGUETTE_ARITH_SPLIT=bits` gives the case variable of `int_times` and `int_div` a binary split
(one Boolean per bit) instead of one guard Boolean and one group of rows per value, which is
`values`, the default (D-0276).

`BAGUETTE_PROBE=root` probes at the root before the first decision: each bound literal of a
small domain is tried on its own, and one that fails is asserted negated at level 0, with
the failed node's nogood as its proof (failed-literal probing, D-0250). It is off by default.

## Documentation

| | |
|---|---|
| `docs/SPEC.md` | what the solver must do (normative) |
| `docs/ARCHITECTURE.md` | how it is put together |
| `docs/PROOF-FORMAT.md` | the VeriPB contract and encoding |
| `docs/INVARIANTS.md` | properties every change must preserve |
| `docs/ROADMAP.md` | milestones |
| `docs/DECISIONS.md` | why things are the way they are |
| `docs/GLOSSARY.md` | vocabulary |
| `docs/REFERENCES.md` | one line per decision, task and invariant the code cites |
| `bench/challenge/README.md` | how the Challenge runs are made and where they are kept |
| `bench/series/HISTORY.md` | the results of every Challenge series |
| `scripts/README.md` | the operating manual for the compute node (runs, gates, lanes) |

Contributors, Claude sessions included, start with `CLAUDE.md`.
