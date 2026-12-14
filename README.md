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
| Proof | VeriPB 3.0, checked by VeriPB 3.0.2. The proof covers the encoding, every propagation, every learned constraint and the final claim (UNSAT, a solution, or optimality bounds). For a satisfiable answer to a satisfaction problem the proof holds the solution alone, because that claim is checked against the solution and the model (D-0313); `BAGUETTE_SAT_PROOF=full` keeps the search's derivation in it |
| End-to-end verification | under `--e2e`, the proof can also be checked against the `.opb` produced by `cake_pb_cp`, CakeML's verified encoder, so the encoding of the model is no longer trusted. At the last recorded run (D-0276), 269 of the 304 test models verified this way and 35 were skipped (`make e2e`) |
| Integer encoding | order encoding, or a binary (bits) encoding for wide domains. Bits is the default (`--bits-above 0`), `--bits-above none` gives the order encoding everywhere |
| Linear and arithmetic | `int_lin_le`, `int_lin_eq`, `int_lin_ne` and their reified forms, `int_le`, `int_lt`, `int_eq`, `int_ne` and their reified forms, `int_times`, `int_div`, `int_mod`, `int_abs`, `int_min`, `int_max` |
| Booleans | `bool_clause`, `array_bool_and`, `array_bool_or`, `bool_eq`, `bool_not`, `bool2int`, and the rest of the Boolean family through `mznlib` |
| Global constraints, native | `all_different_int` (domain consistent: Hall intervals on the bounds, then a matching over the values), `global_cardinality` (open, closed, low/up), `array_int_element`, `array_int_maximum`/`minimum`, `cumulative` and `disjunctive` (time-table), `regular` and `table` (domain consistent), `inverse`, `member`, `circuit` (with Chuffed's no-subtour rule) |
| Global constraints, through `mznlib` | `bin_packing`, `bin_packing_capa` and `bin_packing_load` (one linear row per bin), `diffn` and `diffn_nonstrict` (pairwise rows plus two `cumulative` relaxations). The capacity rows of the two relaxations are rows of the model, so the proof uses them without deriving them (D-0213). `nvalue`, the reified `all_equal`, `alldifferent_except` and `all_different(xs, S)` (D-0233), `lex_less` and `lex_lesseq` over integers and Booleans, hence `lex_greater`, `lex_chain_*` and `lex2` (D-0239) |
| Learning | 1UIP clause learning, the clause minimised over the order ladder (MiniSat's removal of root-level and re-derivable literals exists behind `BAGUETTE_MINIMISE` and is off by default, D-0241), and pseudo-Boolean conflict analysis (linear combination plus division or rounding), with a swappable retention policy for the learned database |
| Explanations | each pruning carries a declarative reason (an `Explanation` value), turned into `pol` or `rup` steps only when the proof needs them. Reasons are hash-consed so shared sub-proofs are written once |
| Search | free search by default since D-0261 (the activity order alternating with the model's annotation at each Luby restart, phase saving). The fixed search, the annotation alone (first-fail, smallest value when there is none) with no restarts, with `--fixed-search`. In an optimisation the free search is guided by the incumbent since D-0312: its value is tried first, and neighbourhoods around it are searched between restarts once the free search stops improving (`BAGUETTE_OPT=lns3` with `BAGUETTE_LNS_REPLACE=on` since D-0320, `lns2` of D-0307 before), and `BAGUETTE_OPT=off` removes the guide. After a conflict the free search jumps back to the level where the learned clause asserts a literal (the CDCL loop, the default since D-0330); `--no-cdcl` gives the depth-first search that goes back one level, and `--fixed-search` keeps it unless `--cdcl` is given |
| Without proof | `--no-proof` runs the same search without writing a proof, as a measurement tool. Its answers are unverified |
| Limits | `--time-limit`, `--max-heap-mb` (a clean refusal before memory runs out), caps on encoding size |
| Symmetries | `tools/symmetry/` finds model symmetries with dejavu, outside the solver (`make sym`) |

Floats, set variables and multi-objective optimisation are out of scope (`docs/SPEC.md` §1).

## Performance on the MiniZinc Challenge

All sixteen editions of the MiniZinc Challenge (2011 to 2026, 1 600 instances, 1 575 flattened), run with the Challenge's own settings: 1 200 s per instance, 16 GiB of memory, one thread, on an AMD EPYC 7643. An answer with a proof counts only when VeriPB verifies the proof. Measured on 2026-12-14 (`docs/DECISIONS.md` D-0389, flambda binary `f4fcfd84`, commit `f2b82a5`).

### Free search: baguette, GCS and Chuffed

baguette's default search (the free search since D-0261) against GCS `-f` and Chuffed `-f`, on the same 1 600 instances. A complete answer with a proof counts only when VeriPB verifies the proof. GCS does not learn in these runs (its `--restarts`, which keeps nogoods across restarts, is off by default and was not set), while Chuffed and baguette learn from conflicts. Chuffed logs no proof.

| Instances | baguette, with proof (`f4fcfd84`, 2026-12-14, D-0389) | GCS `-f`, with proof (`ebffdc08`, 2026-11-30/01, D-0281) | baguette, `--no-proof` (`f4fcfd84`, 2026-12-14, D-0389) | Chuffed `-f`, no proof (`d3079869`, 2026-11-30, D-0281) |
|---|---|---|---|---|
| Complete answers (optimal, UNSAT, or a solution of a satisfaction model) | 596 | 235 | 664 (unverified) | 960 (unverified) |
| of which the proof is verified | 577 | 118 | not applicable | not applicable |
| of which VeriPB hit its time limit (3 600 s) | 19 | 113 | not applicable | not applicable |
| of which VeriPB failed (its memory, or another error) | 0 | 4 | not applicable | not applicable |
| Solver timeout at 1 200 s with a solution, not complete | 778 | 700 | 745 | 541 |
| Solver timeout, no solution | 179 | 596 | 152 | 65 |
| Incompatible: not flattened by the solver's own library | 25 | 19 | 25 | 19 |
| Incompatible: refused by the solver | 1 | 5 | 1 | 0 |
| Memory: a clean refusal | 21 | 0 | 13 | 0 |
| Memory: a crash | 0 | 39 | 0 | 7 |
| Crash | 0 | 6 | 0 | 8 |
| **Proofs rejected by VeriPB** | **0** | **0** | not applicable | not applicable |
| Instances that call a global the solver's library does not redefine, so MiniZinc decomposes it | 554 | 70 | 554 | 612 |

The rows from the complete answers to the crashes add up to the 1 600 instances (checked when this table was written); the "of which" rows split the complete answers. The last row is not an outcome. It counts the instances whose model calls at least one global constraint (`tools/compare/challenge_globals.py`, with that solver's library) for which the library has no `fzn_` redefinition, so that MiniZinc's standard library decomposes it. A redefinition can itself be a decomposition (baguette's `bin_packing`, `diffn`, `nvalue` and `lex` are), so the row is a lower bound.

Rank in the free-search category of each edition, each solver inserted alone among that year's official entrants by `tools/compare/challenge_rank.py` (a complete answer whose proof is not verified is demoted, for GCS as for baguette):

| Edition | 2026 | 2025 | 2024 | 2023 | 2022 | 2021 | 2020 | 2019 | 2018 | 2017 | 2016 | 2015 | 2014 | 2013 | 2012 | 2011 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| official entrants | 26 | 20 | 21 | 17 | 18 | 16 | 16 | 13 | 14 | 21 | 22 | 18 | 16 | 17 | 16 | 13 |
| baguette, with proof | 10 | 5 | 6 | 5 | 9 | 7 | 4 | 3 | 4 | 6 | 9 | 8 | 4 | 2 | 2 | 2 |
| GCS, with proof | 24 | 17 | 22 | 14 | 18 | 16 | 15 | 13 | 15 | 22 | 22 | 19 | 16 | 16 | 14 | 10 |
| baguette, without proof | 8 | 4 | 6 | 4 | 9 | 5 | 4 | 3 | 3 | 3 | 7 | 5 | 3 | 2 | 2 | 2 |
| Chuffed, without proof | 2 | 1 | 2 | 2 | 3 | 4 | 2 | 1 | 1 | 2 | 3 | 2 | 2 | 1 | 1 | 1 |

Score summed over the sixteen editions: 15 742 baguette with proof, 6 739 GCS with proof, 17 293 baguette without proof, 21 071 Chuffed without proof.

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
| Optimal or UNSAT, proof verified | 455 | 531 (unverified) |
| Satisfiable, proof verified | 122 | 133 (unverified) |
| Complete answer, VeriPB hit its time limit (3 600 s) | 19 | not applicable |
| Solution found, not proved optimal, proof verified | 0 | not applicable |
| Solution found, not proved optimal, proof not verified | 778 | 745 |
| Timeout at 1 200 s, no solution | 179 | 152 |
| Refused by the solver (its memory budget, or a model it does not take) | 22 | 14 |
| Crash | 0 | 0 |
| **Proofs rejected by VeriPB** | **0** | not applicable |
| Optimisation runs that printed an objective value (optimal ones included) | 1 236 | 1 259 |

The first rows down to the rejected proofs add up to the 1 575 instances, checked when this table was written. A check that ran out of time or memory is the checker's limit, not a rejected proof, so it is counted apart.

What proof logging costs, over the instances both runs complete, comparing the run without proof to the run with proof:

| | median ratio (no proof / proof) |
|---|---|
| wall time | 0.44 |
| peak memory | 0.80 |
| nodes per second | 2.02 |

Without proof, 8 instances that hit the memory budget or a crash with proof become ordinary attempts, and 2 of them end with a complete answer.

The 577 verified proofs (all proof arms) have a median size of 92 MB, the largest is 28.1 GB and together they were 593.7 GB. They are deleted once checked, their sizes stay in the tables.

baguette's score summed over the sixteen editions, each arm in the category of its search: 15 742 with proof (free category), 17 293 without proof (free category).

The series before this one, D-0388 (flambda `4062fc3f`, commit `b12325b`, 2026-12-14, on fataepyc-07), ran the same search and wrote the same proof without keeping the lines a backjump deletes, on a machine where the same search ran slower: it verified 552 answers with proof and completed 647 without. The one before it, D-0378 (flambda `c7086575`, commit `c3cf940`, 2026-12-13), ran on fataepyc-04 as this one does: 566 and 665.

How to read these numbers.

- Since D-0261 the default is the free search, and the fixed search is `--fixed-search`. Since D-0330 the free search
  jumps back, after a conflict, to the level where the learned constraint propagates, where it used to go back one
  level. Since D-0320 the incumbent guides the search of an optimisation through lns3, with neighbourhoods of 15
  conflicts that are walked again after a jump, and since D-0322 cumulative adds edge-finding to its time-table. Since
  D-0349 the learned clause is minimised. Since D-0367 every conflict of the free search goes to one pseudo-Boolean
  conflict analysis over every reason, and the row it learns is the only constraint kept, a clause being its degree-1
  case. Since D-0371 that clause case is the minimised 1UIP clause of the clause-learning loop. Since D-0385 the model
  file that the proof starts from writes each all_different as one row per value. Since D-0387 a line of the proof
  that a backjump would delete stays in the checker's memory, up to a number set by the size of the model, and is
  cited again when the solver needs the same clause, so the checker does not check it a second time. The fixed table
  above keeps baguette's `--fixed-search` arms of an older series (D-0266, binary `aedfd1c6`, 2026-11-28 and 29), as
  its column headers say, and it compares an older baguette than the free table does.
- The two baguette columns of the free table are the two arms of one series, D-0389 (flambda binary `f4fcfd84` of main
  `f2b82a5`, 2026-12-14), run side by side on fataepyc-04 on the same 1 575 flattened files as the series before. The
  plain release build of the same commit is `ec61941e`, and on 10 test models the two builds write the same bytes of
  answer, `.opb` and `.pbp`. That comparison was made on these 10 models and on no Challenge instance.
- The series before, D-0388 (flambda `4062fc3f`, 2026-12-14), ran the same search without D-0387 on fataepyc-07, a
  machine where the same search ran slower than on fataepyc-04. This series ran on fataepyc-04, the machine of the
  series before that, D-0378 (flambda `c7086575`, 2026-12-13). Without proof the search is the same in the three
  series, and here it completes 664 answers against 665 in D-0378 and 647 in D-0388, with the same number of nodes as
  D-0378 on every answer both complete. So the 18 answers D-0388 lost without proof were the machine's, and D-0378 is
  the series to compare with. Against D-0378 the proof changes by D-0387's reuse of deleted lines, by D-0385's rows
  on the models with an all_different, and the side of the solver that writes the proof is faster (D-0384, which
  leaves every byte of the proof the same).
- With proof, against D-0378, the verified answers go from 566 to 577 (12 gained, 1 lost) and the summed score in the
  free category from 15 522 to 15 742. Nine of the twelve are answers both series complete whose check now ends
  within the hour, where in D-0378 it did not: two `ma-path-finding`, `team-assignment`, `sudoku_opt`, `nside`,
  `mapping`, `code-generator`, `carpet-cutting` and one `is`. The three others (`cable_tree_wiring`,
  `pillars-and-planks`, `mondoku`) and the one lost (`opd`) are answers found near the time limit, which move this way
  between two runs. Without proof the complete answers go from 665 to 664 (2 gained, 3 lost) and the summed score
  from 17 295 to 17 293.
- On the models without an all_different (1 205 of the 1 575), the proof differs from D-0378's only by D-0387. There,
  on the 467 answers both verify, the checker takes 0.87 of D-0378's time at the median and 0.61 in total, and 0.60
  in total on the checks that took 10 minutes or more. The proof files are 0.80 of D-0378's in total, and the solver's
  time is the same (1.00).
- 19 complete answers have a proof whose check does not end within the hour (23 in D-0378, 33 in D-0388): seven `is`,
  three `mario`, three `groupsplitter` and one each of `elitserien` handball, `prize-collecting`, `kidney-exchange`,
  `code-generator`, `flowshop-workers` and `sdn-chain`. They are counted with the solutions whose proof is not
  verified. No proof was rejected. Two checks ended on the checker's memory (64 GB), on two `road-cons` runs that
  stopped with a solution and no optimality claim, one of them the same as in D-0378.
- On the optimisation instances that neither run completes, the best solution found with proof is better than in
  D-0378 on 129 and worse on 36 (632 equal). Without proof, where the search is the same, it is better on 44 and worse
  on 28 (671 equal), which is what two runs of one search give.
- The editions 2011 to 2014 had a limit of 900 s and baguette ran them with 1 200 s, so their ranks and scores favour
  baguette. `bench/series/HISTORY.md` has a calibration of the ranks against our node, measured with Chuffed. With it,
  the free-category ranks of this series stay 2 to 10 with proof and 2 to 9 without, as published.
- The solver has 16 GiB of address space, and it refuses an instance when its own heap reaches 8 GiB, or before the
  search when a lower bound of its encoding's heap already exceeds what the run has (D-0263). Of the 22 refusals with
  proof, 21 are that budget and 1 is a declaration the solver does not take, the same 22 as in D-0388. Without proof
  the refusals are 14, of which 13 are the budget.
- GCS and Chuffed were not run again. In the free table their columns are the runs of D-0281 (2026-11-30 and 12-01, on
  fataepyc-07, the same settings, each instance flattened with the solver's own library). In the fixed table they are
  the runs of D-0211 (2026-11-24 and 25). Each column names its binary and date.
- Verified answer for verified answer, baguette has 577 complete answers with a verified proof in the free search and
  GCS 118. 108 are verified in both, 469 in baguette only and 10 in GCS only. In the fixed search, with baguette's
  arms of D-0266, the counts are 420 and 141, with 127 in both, 293 in baguette only and 14 in GCS only.
- About half of GCS's complete answers cannot be checked within the hour (113 of 235 in the free search, 135 of 279 in
  the fixed one), against 19 of 596 for baguette in the free search and 35 of 455 in the fixed one. GCS wrote 164 TB
  of proof over the free campaign. baguette's proof arm wrote 17.0 TB here. All of it was deleted once checked.
- Chuffed, which logs nothing, is the scale. Without proof, baguette completes 664 answers against Chuffed's 960 in
  the free search and 510 against 770 in the fixed one.
- A node is still expensive. On the factor lane's plan a node with proof costs from 13 to 196 times the instructions
  of the reference solver's (`make factor`, the row of `bench/series/HISTORY.md`). That lane was last run on
  `aedfd1c6`.
- The scoring script reproduces the organisers' pairwise scores exactly for 2013 to 2026, but not for 2012 (816 of 81
  200 differ) and 2011 (137 of 60 000), so the ranks and the part of the summed scores from these two editions are
  approximate, in every series.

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
baguette model.fzn --full-proof             # keep every derivation line, a SAT answer's too
```

Every run writes its proof and keeps it. Without `--proof` the two files are named after the
model and go in the current directory, replacing those of an earlier run of the same model.

The proof of a satisfiable answer to a satisfaction problem holds its solution and no
derivation, because the checker judges that claim against the solution and the model alone
(D-0313). `--full-proof` keeps every line the search wrote, those of a satisfiable answer
included, for debugging or analysing a derivation (D-0323). It is the same as
`BAGUETTE_SAT_PROOF=full`. Refutations and optimisations always keep their whole derivation.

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

The free search runs the CDCL loop of lazy clause generation by default since D-0330 (it was
`--cdcl`, off, from D-0219): after a conflict, the learned clause sends the search back to the
level where it asserts a literal and propagates there, and no branch nogood is written.
`--no-cdcl` gives the depth-first search that goes back one level, and the fixed search keeps
that depth-first search unless `--cdcl` is given. `--chrono T` goes back a single level
whenever the jump would skip more than T levels (chronological backtracking, D-0224); it is
off, and the user rejected a threshold on the jump (2026-12-04).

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
