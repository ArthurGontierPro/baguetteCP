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

All sixteen editions of the MiniZinc Challenge (2011 to 2026, 1 600 instances, 1 575 flattened), run with the Challenge's own settings: 1 200 s per instance, 16 GiB of memory, one thread, on an AMD EPYC 7643. An answer with a proof counts only when VeriPB verifies the proof. Measured on 2026-11-28/29 (`docs/DECISIONS.md` D-0266, release binary `aedfd1c6`, commit `676ebd0`).

| Outcome per instance | Default search, with proof | `--fixed-search`, with proof | Default search, `--no-proof` | `--fixed-search`, `--no-proof` |
|---|---|---|---|---|
| Optimal or UNSAT, proof verified | **375** | 339 | 452 (unverified) | 413 (unverified) |
| Satisfiable, proof verified | **105** | 81 | 122 (unverified) | 97 (unverified) |
| Complete answer, VeriPB hit its time limit (3 600 s) | 45 | 35 | not applicable | not applicable |
| Solution found, not proved optimal, proof verified | 20 | 24 | not applicable | not applicable |
| Solution found, not proved optimal, proof not verified | 792 | 750 | 798 | 749 |
| Timeout at 1 200 s, no solution | 183 | 285 | 163 | 276 |
| Refused, memory budget reached | 55 | 61 | 40 | 40 |
| Crash | 0 | 0 | 0 | 0 |
| **Proofs rejected by VeriPB** | **0** | **0** | not applicable | not applicable |
| Optimisation runs that printed an objective value (optimal ones included) | 1 204 | 1 124 | 1 235 | 1 144 |

The first rows down to the rejected proofs add up to the 1 575 instances, checked when this table was written. A check that ran out of time or memory is the checker's limit, not a rejected proof, so it is counted apart.

What proof logging costs, over the instances both runs complete, comparing the run without proof to the run with proof:

| | median ratio (no proof / proof) |
|---|---|
| wall time | 0.48 |
| peak memory | 0.78 |
| nodes per second | 1.88 |

Without proof, 15 instances that hit the memory budget or a crash with proof become ordinary attempts, and 2 of them end with a complete answer.

The 900 verified proofs (all proof arms) have a median size of 262 MB, the largest is 21.9 GB and together they were 1348.4 GB. They are deleted once checked, their sizes stay in the tables.

Rank in the fixed-search category of each edition, scored against that year's official entrants by `tools/compare/challenge_rank.py` (the free-search arm is scored in this category too, so the rows compare):

| Edition | 2026 | 2025 | 2024 | 2023 | 2022 | 2021 | 2020 | 2019 | 2018 | 2017 | 2016 | 2015 | 2014 | 2013 | 2012 | 2011 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| entrants | 13 | 10 | 9 | 7 | 7 | 7 | 6 | 8 | 8 | 12 | 11 | 9 | 11 | 11 | 10 | 8 |
| with proof | 6 | 4 | 3 | 3 | 3 | 3 | 2 | 3 | 3 | 8 | 3 | 6 | 3 | 4 | 3 | 4 |
| `--fixed-search`, with proof | 11 | 9 | 7 | 4 | 7 | 6 | 4 | 4 | 6 | 10 | 7 | 7 | 8 | 6 | 5 | 7 |
| without proof | 3 | 3 | 2 | 2 | 3 | 2 | 2 | 3 | 3 | 6 | 3 | 6 | 2 | 3 | 3 | 3 |
| `--fixed-search`, without proof | 7 | 9 | 5 | 3 | 6 | 3 | 2 | 3 | 6 | 8 | 7 | 7 | 6 | 6 | 4 | 4 |

The other entrants do not log proofs. baguette's score summed over the sixteen editions is 6 573 with proof, 4 771 with proof under `--fixed-search`, 7 204 without proof, 5 364 without proof under `--fixed-search`.

The series before this one, D-0227 (release `fa2d4ee4`, the same settings, the instances flattened with the mznlib of its day), verified 390 answers with proof under the fixed search (its default then) and 454 under `-f`, and completed 444 and 530 without proof.

How to read these numbers.

- Since D-0261 the default is the free search, and the fixed search is `--fixed-search`. So the "Default search"
  columns above are the free search, and they answer what the `-f` columns of the series before answered. The
  `--fixed-search` columns answer what its "Default search" columns answered.
- This series ran the release binary `aedfd1c6`, built from main `676ebd0` (gate 141). Since the series before it
  carries the free search as the default (D-0261), the conflicts of gcc and int_lin_ne with facts (D-0234, D-0238),
  lex, nvalue, arg_max and the variable-count gcc through mznlib (D-0233, D-0239, D-0240, D-0247), the merged gcc
  cover (D-0260), the early refusal of a wide encoding and the time limit before the search (D-0263), and the
  per-node work of D-0241 to D-0246. The instances were flattened again with this commit's mznlib. 757 of the 1 575
  differ from the series before outside their header comments, and the same 25 do not flatten. The proofs of runs
  stopped by the time limit were not checked, as in the series before.
- Against the series before (D-0227, binary `fa2d4ee4`), each arm against the arm with the same search: the verified
  answers with proof rise from 454 to 480 (free search) and from 390 to 420 (fixed search), and the complete answers
  without proof from 530 to 574 and from 444 to 510. The summed scores rise from 6 277 to 6 573, from 4 442 to 4 771,
  from 6 803 to 7 204 and from 4 922 to 5 364. Nodes per second rise by a median of 1.35 to 1.68 and peak memory falls
  to 0.49 to 0.75 of what it was. Only 1 to 5 complete answers per arm are lost, most of them found after 600 s in the
  series before. Node load alone moves about 3 answers in 400 (D-0252, D-0267), so a difference of a dozen answers
  over the series is within the noise, and these differences are larger (D-0266).
- The default against `--fixed-search`, both with proof: 480 verified answers against 420, 6 573 points against 4 771.
  The free search wins on 719 instances and loses on 367 (489 ties). It loses most on `neighbours`, `tpp`,
  `kidney-exchange` and `is`.
- The editions 2011 to 2014 had a limit of 900 s and baguette ran them with 1 200 s, so their ranks and
  scores favour baguette. A fair comparison on these four editions needs a run at 900 s.
- The solver has 16 GiB of address space, and it refuses an instance when its own heap reaches 8 GiB, or before
  the search when a lower bound of its encoding's heap already exceeds what the run has (D-0263, the two
  `arithmetic-target` instances that refuse that way had no answer before either).
- The free search is not a legal entry in the fixed category, because that category requires the model's annotation
  to be followed. The default arms are ranked there so that the rows compare. Their ranks in the free category are below.
- Against the other solvers that log proofs, GCS verified 141 answers in the same editions and scored 2 792 (D-0211,
  on the flattened files of D-0203), against 480 and 6 573 for the default arm here, which scores above GCS in all
  sixteen editions. Chuffed, which logs nothing, scored 8 466, and scores above the default arm in every edition.
- A node is still expensive. On the factor lane's plan a node with proof costs from 13 to 196 times the instructions
  of the reference solver's (`make factor`, the row of `bench/series/HISTORY.md`).
- The scoring script reproduces the organisers' pairwise scores exactly for 2013 to 2026, but not for
  2012 (816 of 81 200 differ) and 2011 (137 of 60 000), so the ranks and the part of the summed
  scores from these two editions are approximate, in every series.

Rank of the default search with proof in the free-search category, against that year's official free-search
entrants, from the same runs (`rank_Afree_<year>.txt` of the series). The entrants include baguette.

| Edition | 2026 | 2025 | 2024 | 2023 | 2022 | 2021 | 2020 | 2019 | 2018 | 2017 | 2016 | 2015 | 2014 | 2013 | 2012 | 2011 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| entrants | 27 | 21 | 22 | 18 | 19 | 17 | 17 | 14 | 15 | 22 | 23 | 19 | 17 | 18 | 17 | 14 |
| default, with proof | 15 | 10 | 9 | 5 | 13 | 10 | 8 | 5 | 8 | 12 | 10 | 12 | 5 | 4 | 3 | 5 |
| the series before (D-0227, `-f`) | 16 | 11 | 9 | 5 | 15 | 11 | 8 | 5 | 8 | 12 | 14 | 12 | 7 | 6 | 4 | 6 |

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
minizinc --solver baguette model.mzn data.dzn                  # solve, keep ./baguette-proof.opb, .pbp
minizinc --solver baguette --proof out model.mzn data.dzn      # and write out.opb, out.pbp
minizinc --solver baguette -t 300000 -s model.mzn data.dzn     # 300 s limit, statistics
```

MiniZinc hands baguette a temporary `.fzn` and not the name of the `.mzn`, so without
`--proof` the proof is kept as `./baguette-proof.opb` and `.pbp`, and baguette says so on
stderr. `--no-proof` works through MiniZinc too.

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
