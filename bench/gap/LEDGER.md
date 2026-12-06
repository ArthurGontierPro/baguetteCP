# The gap ledger (M25-gap, D-0316)

One row per family of `core.lst`. The cycles of M25-gap-T2 keep it up to date (`README.md` is the
protocol). A row is `open`, `explained by D-xxxx` (the cause is measured, nothing is fixed),
`fixed by D-xxxx`, or `will not fix` with the reason.

**Baseline.** Label `base-3e01228e`, main `3e01228e`, release binary
`ca85bd3770aa5a436071d04371b2dbc6`, 2026-12-03 on fataepyc-06, `--no-proof`, 300 s, 24 pinned
cores, 155 runs in 25 minutes with the node at a load of 54 to 74 (D-0317 section 1). Tables in
`/cluster/arthur/baguette-results/gap/base-3e01228e/`. Core, 109 instances run: 22 complete for
baguette, 68 for Chuffed under the free search. Guards 39 of 40 complete: `2014_mario_mario_t_hard_5`
is at the limit since the `lns2` default of D-0312 (277 s alone, 46 s under `BAGUETTE_OPT=off`,
D-0319 section 5), and a pass on a loaded node times it out. Codes 4 of 6, as before. The first baseline was `base-e5649890` (main
`e5649890`, release `6d8a065bb38f27fc80984585b5269cb6`): core 19 of 109, guards 40 of 40, codes 4
of 6, first cut over the 109: slower per node 49, more nodes 36, ahead 7, memory 6, even 6, both 5.
The gap column of the rows below is still the first baseline's unless a row says otherwise. Two
answers sit at the limit and move with the node's load (`ghoulomb` 3-9-16 near 296 s, `nonogram`
dom_14 near 254 s), so a status change above 250 s is read as noise.

**Baseline on the CDCL loop** (2026-12-06, the orchestrator). Label `base-49340803`, main `49340803` (the loop is the
free search's default since D-0330, lns3 since D-0320, cumulative `ef` since D-0322), release binary
`b9fbad781bf7754cff363d6b26d5ff6e`, `--no-proof`, 300 s, 24 pinned cores, node load about 55. Against `base-3e01228e`:
core 31 of 109 complete (22 before), 23 status changes, 17 gained and 6 lost; guards 36 of 40 (39 before), 3 lost;
codes 6 of 6 (4 before, qr72 both now UNSAT in about 95 s). Seven of the 9 losses read against switches on the same binary
(`/scratch/arthur/bisect-gap/`, 300 s, one run each): soccer-computational xIGData_24_16_14_2 (SAT, 10 s before),
skill-allocation 1m_2, test-scheduling t50m20r10-17, mario t_hard_1 and t_hard_2 (no incumbent at all in 300 s),
network_50 MODEL2204150001 and is vWQp9idqMs all complete under `--no-cdcl` (8, 26, 15, 254, 122, 161 and 274 s) and
under none of `BAGUETTE_OPT=lns2` with the old walk and budget, `BAGUETTE_OPT=off`, `BAGUETTE_CUMULATIVE=tt`,
`BAGUETTE_HEAP_READ=cycle`, except test-scheduling and is under the old guide. The loop itself loses them. The two not
read (pattern-set-mining ionosphere and nside MEDIUM_200_50) were at 267 s and 210 s before. On soccer
it runs 43 487 conflicts without a solution where `dfs` finds one after 3 763: the search goes elsewhere, it is not
only a dearer conflict. Handed to M19-config-T3 (target and best phases, D-0339). The gap column of the rows below is
still the first baseline's.

**How to read a row.** Gap is the geometric mean, over the family's core instances that Chuffed
completes at 300 s, of baguette's time over Chuffed's. `>` marks a lower bound, where baguette does
not complete and the instance counts for 300 s over Chuffed's time. `-` means Chuffed completes
none of them, and the gap is then in the objective (class F) or needs a proof pass (classes C and
D). The first cut is `read_gap.py`'s, per instance. It says where to look and it is not a cause.
When Chuffed answers in under a second its cost per node is mostly start-up time, so there the
cut `more nodes` only states that baguette had already visited more nodes than Chuffed needed.

## The ten largest open gaps

Ranked by the gap column, rows that are open only. Ranks 1 to 3 of the first list are closed as
explained, `black-hole` by D-0317, `open_stacks` by D-0318 and `nonogram` by D-0319, as `is` was
by D-0309.

| Rank | Family | Core instances | Gap | First cut, with the baseline's ratios to Chuffed (nodes, cost per node) |
|---|---|---|---|---|
| 1 | cable_tree_wiring | 2020 A031 | >1364 | more nodes. 22 times the nodes, 62 times per node |
| 2 | test-scheduling | 2023 t30m20r3-20 | >968 | more nodes. 18 times the nodes, 53 times per node |
| 3 | ship-schedule | 2012 7ShipsMixed | >817 | slower per node. 0.11 of Chuffed's nodes when stopped, 7 129 times per node |
| 4 | wwtpp-real | 2011 ex04020_2400_100 | >733 | more nodes. 34 times the nodes, 22 times per node. Chuffed proves UNSAT in 0.4 s |
| 5 | maximum-dag | 2016 25_03 | >730 | more nodes. 72 times the nodes, 10 times per node |
| 6 | mrcpsp | 2016 j30_1_10, 2023 j30_33_5 | >696 | more nodes on one, both on the other (complete, 638 times slower, 4.3 times the nodes, 148 times per node) |
| 7 | stack-cuttingstock | 2019 d3 | >671 | more nodes. 17 times the nodes, 39 times per node |
| 8 | carpet-cutting | 2 instances | >642 | slower per node on both |
| 9 | traveling-tppv | 1 instance | >493 | more nodes. A candidate for D-0317's cause (a tour as a permutation): run `clauses.py` first |
| 10 | mapping | 3 instances | >459 | both 1, more nodes 1, slower per node 1 |

## What the cycles found (M25-gap-T2)

- **A removed value is not a fact a reason can state** (D-0317, D-0318). Every hole a propagator
  reads is replaced by the facts of its remover, so reasons are transitive closures down to
  bounds. On a permutation model the learned clauses restate the decisions (`open_stacks`: 24.5
  of 39.3 literals are pairs of bounds on the schedule. `black-hole`: 134 literals a clause, a
  tree 0.90 of Gecode's) and a node costs hundreds of times Gecode's. With the same models
  written over value Booleans baguette proves `open_stacks` in 0.57 s (697 conflicts, Chuffed
  276) and solves `black-hole` layout_25 in 129 s. The fix is ROADMAP M25-gap-T4 (a third fact
  "x differs from v"), with the options in D-0317 section 4 for the user.
- **A core instance can measure a direction and not the solver** (D-0319). The two `nonogram`
  `dom` instances are solved with no failure when the minimum is tried first and by nobody under
  the annotation's maximum first. Chuffed's free search wins them because its VSIDS runs do not
  take the annotation's value order. Before a cycle on a `more nodes` row, rewrite the
  annotation's value choice and run both solvers under the fixed search.
- **The ordinary nonograms are a learning gap** (D-0319). non_med_3 under the fixed search:
  Chuffed 74 failures, Gecode none in 60 s, baguette over 3 838 conflicts with clauses of 406
  literals. The hypothesis is that a nogood needs the STATE of the automaton as one literal,
  which is a value literal again (M25-gap-T4).
- **`lns2` (the default since D-0312) costs where the first incumbent is poor** (D-0319
  section 5). `mario_t_hard_5`: 277 s against 46 s under `BAGUETTE_OPT=off`. Over the 37
  optimisation instances both baselines prove, the time ratio has a geometric mean of 1.23, with
  factors beyond 2 both ways.
- **How to test a row for that cause in a minute**: a proof of 3 000 nodes under `--fixed-search`
  and `/cluster/arthur/baguette-results/cycle/clauses.py FZN PBP`. Clauses made of pairs
  `~x_ge_v x_ge_(v+1)` on the decision variables are the signature.

## What earlier records already explain

- D-0309 explains `is` (a conflict costs 16 times more under the free search because of PB
  conflict analysis) and names `kidney-exchange` (the activity branches on variables that the
  annotation does not name). The baseline agrees on `is`: slower per node on both instances, with
  0.28 and 0.30 of Chuffed's nodes when stopped. D-0315 is claimed on it.
- D-0311 explains class D. The SAT answers (`pentominoes`, `pentominoes-int`, `perfect_square`)
  wait on `rup` lines without hints, and D-0313 (a solution-only proof) is claimed. The OPT
  answers (`nside`, `mario`, `roster-sickness`, `ma-path-finding`) carry big-M reified rows, and
  D-0314 (rung clauses) is claimed.
- D-0308 removed most of class E. Of the 11 class E instances that were run, 6 now reach the limit
  instead of being refused (`liner-sf-repositioning`, `crosswords`, `largescheduling`,
  `groupsplitter`, `ma-path-finding`, `hitori`). Five remain: three refusals of the encoding
  (`code-generator`, `MZNC_connect`, `arithmetic-target`) and two heap-budget stops during the
  search (`proteindesign12`, `ihtc-2024-marte`). A sixth, `proteindesign12` 1HZ5 of class F, stops
  on the heap budget too.
- D-0169 is the precedent for a `slower per node` row: the same tree against Gecode under the
  fixed search, instructions per node, four cuts.

## The rows

| Family | Classes | Core | Complete, baguette / Chuffed | Gap | First cut | Status |
|---|---|---|---|---|---|---|
| black-hole | A | 1 | 0 / 1 | >2885 | more nodes 1 | explained by D-0317, the node made 0.70 as costly, the gap open. Before and after: 300 s without a solution under `ca85bd37` and under `c344b6c3` (the same tree at 4 001 nodes in 1 132 G and 794 G instructions). Cause: a removed value is not a fact, so reasons hold a hundred facts and clauses 134 literals (a tree 0.90 of Gecode's, a node 800 times Gecode's). Fix: ROADMAP M25-gap-T4 |
| open_stacks | A | 1 | 0 / 1 | >2655 | more nodes 1 | explained by D-0318, not fixed. Gap unchanged (`ca85bd37`). The clauses name the exact prefix of the schedule (24.5 of 39.3 literals) because a removed value is not a fact. Over value Booleans the same binary proves the optimum in 0.57 s and 697 conflicts. Fix: ROADMAP M25-gap-T4 |
| nonogram | AB | 2 | 0 / 2 | >2467 | more nodes 2 | explained by D-0319, not fixed. Gap unchanged (`ca85bd37`). The two `dom` instances are a value-order artefact (0 failures with the minimum first, in baguette and in Chuffed) and should leave `core.lst` at the next draw. The ordinary nonograms are a learning gap (non_med_3, fixed search: Chuffed 74 failures, baguette over 3 838) that waits for M25-gap-T4. A switch for the activity runs' value order was measured and not kept |
| is | AB | 2 | 0 / 2 | >1583 | slower per node 2 | explained by D-0309, not fixed. a conflict costs 16 times more under the free search because of PB conflict analysis (D-0309). D-0315 (adaptive PB analysis) is claimed |
| cable_tree_wiring | A | 1 | 0 / 1 | >1364 | more nodes 1 | open |
| test-scheduling | A | 1 | 0 / 1 | >968 | more nodes 1 | open |
| ship-schedule | B | 1 | 0 / 1 | >817 | slower per node 1 | open |
| wwtpp-real | A | 1 | 0 / 1 | >733 | more nodes 1 | open |
| maximum-dag | B | 1 | 0 / 1 | >730 | more nodes 1 | open |
| mrcpsp | AB | 2 | 1 / 2 | >696 | more nodes 1, both 1 | open |
| stack-cuttingstock | B | 1 | 0 / 1 | >671 | more nodes 1 | open |
| carpet-cutting | AB | 2 | 1 / 2 | >642 | slower per node 2 | open |
| traveling-tppv | A | 1 | 0 / 1 | >493 | more nodes 1 | open |
| mapping | ABF | 3 | 1 / 2 | >459 | both 1, more nodes 1, slower per node 1 | open |
| kidney-exchange | B | 1 | 0 / 1 | >410 | more nodes 1 | open. D-0309 names it: the activity branches on variables the annotation does not name. `BAGUETTE_ACTIVITY_VARS=search` exists, off |
| rect-euler | A | 1 | 0 / 1 | >402 | more nodes 1 | open |
| solbat | B | 1 | 0 / 1 | >384 | more nodes 1 | open |
| travelling-thief | AB | 2 | 1 / 2 | >378 | both 1, more nodes 1 | open |
| sudoku_opt | B | 1 | 1 / 1 | 371 | both 1 | open |
| cyclic-rcpsp | B | 1 | 0 / 1 | >341 | more nodes 1 | open |
| seat-moving | B | 1 | 1 / 1 | 334 | both 1 | open |
| chessboard | B | 1 | 0 / 1 | >328 | more nodes 1 | open |
| team-assignment | B | 1 | 0 / 1 | >300 | more nodes 1 | open |
| ghoulomb | B | 1 | 0 / 1 | >284 | more nodes 1 | open |
| depot-placement | A | 1 | 0 / 1 | >279 | slower per node 1 | open |
| arithmetic-target | AE | 2 | 0 / 1 | >209 | memory 1, slower per node 1 | open. class E still there: refused, the encoding does not fit |
| multi-knapsack | ABF | 3 | 0 / 3 | >152 | more nodes 2, slower per node 1 | open |
| spot5 | B | 1 | 0 / 1 | >136 | more nodes 1 | open |
| tiny-cvrp | A | 1 | 0 / 1 | >131 | more nodes 1 | open |
| elitserien | AB | 2 | 0 / 2 | >129 | more nodes 2 | open |
| prize-collecting | AB | 2 | 0 / 2 | >125 | more nodes 2 | open |
| amaze | A | 1 | 0 / 1 | >123 | more nodes 1 | open |
| rotating-workforce-scheduling | A | 1 | 0 / 1 | >102 | more nodes 1 | open |
| liner-sf-repositioning | AEF | 3 | 0 / 1 | >101 | slower per node 2, even 1 | open. class E gone: the refusal of the series was the resident reading, fixed by D-0308, and the run now reaches the limit |
| mspsp | A | 1 | 0 / 1 | >93 | more nodes 1 | open |
| amaze2 | A | 1 | 0 / 1 | >92 | more nodes 1 | open |
| hoist-benchmark-for-minizinc | AF | 2 | 0 / 1 | >67 | more nodes 1, slower per node 1 | open |
| proteindesign12 | AEF | 3 | 0 / 1 | >49 | memory 2, slower per node 1 | open. class E still there: heap budget reached during the search (9.6 GB resident) |
| cable-tree-wiring | AF | 2 | 0 / 1 | >44 | more nodes 1, slower per node 1 | open |
| groupsplitter | ABE | 3 | 2 / 2 | 23 | slower per node 3 | open. class E gone: the refusal of the series was the resident reading, fixed by D-0308, and the run now reaches the limit |
| stochastic-fjsp | B | 1 | 0 / 1 | >12 | slower per node 1 | open |
| roster-sickness | BD | 2 | 1 / 1 | 11 | even 1, slower per node 1 | open. class D explained by D-0311 (big-M reified rows). D-0314 (rung clauses) is claimed |
| gt-sort | AF | 2 | 0 / 1 | >8.24 | slower per node 2 | open. the class E instance n9_ub10 does not flatten in 600 s here and is not run |
| rel2onto | AF | 2 | 0 / 1 | >5.71 | slower per node 2 | open |
| minimal-decision-sets | C | 1 | 0 / 1 | >3.46 | slower per node 1 | open. needs a `--proof` pass to size, the baseline ran without proof |
| pentominoes-int | D | 1 | 1 / 1 | 3.26 | slower per node 1 | open. class D explained by D-0311 (SAT answer, `rup` lines without hints). D-0313 (solution-only proof) is claimed. needs a `--proof` pass to size, the baseline ran without proof |
| pattern-set-mining-k1 | C | 1 | 0 / 1 | >2.92 | more nodes 1 | open. needs a `--proof` pass to size, the baseline ran without proof |
| network_50_cstr | C | 1 | 1 / 1 | 2.51 | slower per node 1 | open. needs a `--proof` pass to size, the baseline ran without proof |
| nmseq | C | 1 | 0 / 1 | >1.85 | slower per node 1 | open. needs a `--proof` pass to size, the baseline ran without proof |
| pentominoes | D | 1 | 1 / 1 | 1.74 | slower per node 1 | open. class D explained by D-0311 (SAT answer, `rup` lines without hints). D-0313 (solution-only proof) is claimed. needs a `--proof` pass to size, the baseline ran without proof |
| flowshop-workers | C | 2 | 1 / 1 | >1.57 | slower per node 1, ahead 1 | open. needs a `--proof` pass to size, the baseline ran without proof |
| nside | D | 2 | 1 / 2 | >1.39 | slower per node 1, ahead 1 | open. class D explained by D-0311 (big-M reified rows). D-0314 (rung clauses) is claimed. needs a `--proof` pass to size, the baseline ran without proof |
| work-task-variation | F | 1 | 0 / 1 | >1.19 | slower per node 1 | open |
| blocks-world | F | 1 | 0 / 1 | >1.05 | slower per node 1 | open |
| perfect_square | D | 1 | 1 / 1 | 0.50 | ahead 1 | open. class D explained by D-0311 (SAT answer, `rup` lines without hints). D-0313 (solution-only proof) is claimed. needs a `--proof` pass to size, the baseline ran without proof |
| mario | CD | 2 | 1 / 1 | 0.49 | ahead 1, slower per node 1 | open. class D explained by D-0311 (big-M reified rows). D-0314 (rung clauses) is claimed. needs a `--proof` pass to size, the baseline ran without proof |
| MZNC_connect | EF | 2 | 0 / 0 | - | slower per node 1, memory 1 | open. class E still there: refused at once |
| aircraft-disassembly | F | 1 | 0 / 0 | - | slower per node 1 | open |
| cargo | C | 1 | 0 / 0 | - | even 1 | open. needs a `--proof` pass to size, the baseline ran without proof |
| celar | F | 1 | 0 / 0 | - | slower per node 1 | open |
| cgt | F | 1 | 0 / 0 | - | slower per node 1 | open |
| code-generator | E | 1 | 0 / 0 | - | memory 1 | open. class E still there: refused, the encoding does not fit the heap budget |
| collaborative-construction | F | 1 | 0 / 0 | - | even 1 | open |
| community-detection | F | 1 | 0 / 0 | - | slower per node 1 | open |
| crosswords | E | 1 | 0 / 0 | - | slower per node 1 | open. class E gone: the refusal of the series was the resident reading, fixed by D-0308, and the run now reaches the limit |
| evm-super-compilation | F | 1 | 0 / 0 | - | slower per node 1 | open |
| gametes | F | 1 | 0 / 0 | - | slower per node 1 | open |
| gfd-schedule | C | 1 | 0 / 0 | - | even 1 | open. needs a `--proof` pass to size, the baseline ran without proof |
| hitori | EF | 2 | 0 / 0 | - | slower per node 2 | open. class E gone: the refusal of the series was the resident reading, fixed by D-0308, and the run now reaches the limit |
| ihtc-2024-marte | E | 1 | 0 / 0 | - | memory 1 | open. class E still there: heap budget reached during the search, and Chuffed dies at 16 GiB too |
| largescheduling | E | 1 | 0 / 0 | - | slower per node 1 | open. class E gone: the refusal of the series was the resident reading, fixed by D-0308, and the run now reaches the limit |
| ma-path-finding | CDE | 3 | 2 / 0 | - | ahead 2, even 1 | open. class D explained by D-0311 (big-M reified rows). D-0314 (rung clauses) is claimed. class E gone: the refusal of the series was the resident reading, fixed by D-0308, and the run now reaches the limit |
| multiple-constant-multiplication | F | 1 | 0 / 0 | - | slower per node 1 | open |
| road-cons | C | 1 | 1 / 0 | - | ahead 1 | open. needs a `--proof` pass to size, the baseline ran without proof |
| roster-shifts-bool | F | 1 | 0 / 0 | - | slower per node 1 | open |
| skill-allocation | C | 1 | 0 / 0 | - | slower per node 1 | open. needs a `--proof` pass to size, the baseline ran without proof |
| steiner-tree | F | 1 | 0 / 0 | - | more nodes 1 | open |
| vrp | F | 1 | 0 / 0 | - | slower per node 1 | open |
| wordpress | F | 1 | 0 / 0 | - | slower per node 1 | open |
