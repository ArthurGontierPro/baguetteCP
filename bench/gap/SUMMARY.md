# The gap table in numbers (written by build_gap.py, do not edit)

1200 Challenge instances outside `bench/tuning/heldout.lst`, 197 families. 18 of these families have no held-out instance.

| Class | Meaning | Primary | Carrying the flag |
|---|---|---|---|
| E | refused or stopped on memory | 22 | 22 |
| A | Chuffed under 60 s, baguette not complete | 151 | 151 |
| B | both complete, baguette over 10 times slower | 213 | 213 |
| C | complete without proof, lost with proof | 13 | 39 |
| D | complete, not verified in the hour | 10 | 38 |
| F | worse objective than Chuffed at the limit | 345 | 430 |
| G | baguette ahead | 141 | 154 |
| s | both complete, baguette slower by at most 10 times | 167 | - |
| n | nothing to compare | 138 | - |

A to F together: 754 instances with a gap, G 141, s 167, n 138.

## Per family (primary class)

| Family | n | E | A | B | C | D | F | G | s | n |
|---|---|---|---|---|---|---|---|---|---|---|
| carpet-cutting | 22 |  | 5 | 4 |  |  | 13 |  |  |  |
| triangular | 18 |  | 1 |  |  |  | 17 |  |  |  |
| elitserien | 17 |  | 3 | 13 |  |  |  |  | 1 |  |
| groupsplitter (*) | 15 | 1 | 3 | 4 |  |  | 7 |  |  |  |
| spot5 | 17 |  | 1 | 1 |  |  | 13 | 2 |  |  |
| vrp (*) | 15 |  |  |  |  |  | 15 |  |  |  |
| proteindesign12 (*) | 15 | 1 | 4 |  |  |  | 9 | 1 |  |  |
| solbat | 18 |  |  | 14 |  |  |  | 2 | 2 |  |
| vrplc | 13 |  | 2 |  |  |  | 11 |  |  |  |
| is | 13 |  | 7 | 5 |  |  |  |  | 1 |  |
| mapping | 18 |  | 3 | 3 |  |  | 6 | 3 |  | 3 |
| nonogram | 17 |  | 3 | 9 |  |  |  |  | 5 |  |
| traveling-tppv | 12 |  | 2 |  |  |  | 10 |  |  |  |
| accap | 12 |  | 1 | 1 |  |  | 8 |  |  | 2 |
| black-hole | 13 |  | 10 |  |  |  |  |  | 3 |  |
| code-generator | 13 | 5 | 3 | 1 |  |  | 1 | 1 | 2 |  |
| gbac | 18 |  |  |  |  |  | 10 | 8 |  |  |
| gfd-schedule | 17 |  |  | 8 | 2 |  |  | 1 | 6 |  |
| mario | 12 |  |  | 2 | 1 | 1 | 6 | 1 |  | 1 |
| neighbours | 12 |  | 1 | 1 |  |  | 8 | 1 | 1 |  |
| liner-sf-repositioning | 9 | 1 | 2 |  |  |  | 6 |  |  |  |
| multi-knapsack | 13 |  | 6 | 2 |  |  | 1 |  |  | 4 |
| radiation | 18 |  | 2 | 4 |  |  | 3 | 3 | 3 | 3 |
| hrc | 8 |  | 1 | 7 |  |  |  |  |  |  |
| train | 14 |  | 1 |  |  |  | 7 | 5 |  | 1 |
| concert-hall-cap | 7 |  | 2 |  |  |  | 5 |  |  |  |
| depot-placement | 7 |  | 5 | 2 |  |  |  |  |  |  |
| kidney-exchange | 7 |  | 1 | 6 |  |  |  |  |  |  |
| ma-path-finding | 7 | 3 |  |  | 1 | 3 |  |  |  |  |
| mrcpsp | 7 |  | 3 | 4 |  |  |  |  |  |  |
| prize-collecting | 7 |  | 6 | 1 |  |  |  |  |  |  |
| rcpsp-wet | 7 |  |  | 2 |  |  | 5 |  |  |  |
| ship-schedule | 12 |  | 1 | 6 |  |  |  |  | 5 |  |
| team-assignment | 7 |  |  | 3 |  |  | 4 |  |  |  |
| celar | 7 |  |  |  |  |  | 6 | 1 |  |  |
| community-detection | 8 |  |  | 2 |  |  | 4 |  |  | 2 |
| cyclic-rcpsp | 7 |  | 3 | 2 |  |  | 1 |  | 1 |  |
| diameterc-mst | 7 |  |  |  |  |  | 6 |  |  | 1 |
| jp-encoding | 7 |  |  |  |  |  | 6 | 1 |  |  |
| lot-sizing | 7 |  |  |  |  |  | 6 |  |  | 1 |
| opd | 7 |  | 4 |  |  |  | 2 |  |  | 1 |
| project-planning | 8 |  | 1 | 5 |  |  |  |  | 2 |  |
| racp | 8 |  | 2 |  |  |  | 4 |  | 2 |  |
| stripboard | 8 |  |  |  |  |  | 6 |  | 2 |  |
| tower | 8 |  |  | 3 |  |  | 3 |  | 1 | 1 |
| cable-tree-wiring (*) | 5 |  | 2 |  |  |  | 3 |  |  |  |
| cgt (*) | 5 |  |  |  |  |  | 5 |  |  |  |
| nside | 7 |  |  | 1 |  | 2 | 2 | 1 | 1 |  |
| sdn-chain | 7 |  |  | 5 |  |  |  |  | 2 |  |
| seat-moving | 7 |  | 1 | 1 |  |  | 3 | 1 | 1 |  |
| table-layout | 8 | 1 |  | 4 |  |  |  | 2 | 1 |  |
| wordpress (*) | 5 |  |  |  |  |  | 5 |  |  |  |
| amaze | 9 |  | 2 | 1 |  |  | 1 |  | 5 |  |
| community-detection-2021 | 4 |  | 1 |  |  |  | 3 |  |  |  |
| fast-food | 7 |  | 1 | 3 |  |  |  | 1 | 2 |  |
| largescheduling | 8 | 1 |  |  |  |  | 3 |  |  | 4 |
| pattern-set-mining | 7 |  |  | 1 |  |  | 3 | 1 | 1 | 1 |
| peacable_queens | 7 |  | 1 |  |  |  | 3 | 1 |  | 2 |
| rcpsp-wet-diverse | 4 |  | 1 |  |  |  | 3 |  |  |  |
| roster-shifts-bool (*) | 5 |  |  |  |  |  | 4 |  |  | 1 |
| steiner-tree (*) | 5 |  |  | 1 |  |  | 3 |  | 1 |  |
| stochastic-vrp | 7 |  | 1 | 2 |  |  | 1 |  | 3 |  |
| tpp | 10 |  |  | 4 |  |  |  |  | 6 |  |
| travelling-thief (*) | 5 |  | 1 | 1 |  |  | 2 |  | 1 |  |
| warehouse | 4 |  |  |  |  |  | 4 |  |  |  |
| wmsmc-int | 4 |  |  |  |  |  | 4 |  |  |  |
| MZNC_connect | 3 | 1 |  |  |  |  | 2 |  |  |  |
| aircraft-disassembly (*) | 5 |  |  |  |  |  | 3 | 2 |  |  |
| arithmetic-target | 3 | 1 | 2 |  |  |  |  |  |  |  |
| blocks-world | 3 |  |  |  |  |  | 3 |  |  |  |
| cable_tree_wiring | 3 |  | 1 |  |  |  | 2 |  |  |  |
| compression | 3 |  | 1 | 2 |  |  |  |  |  |  |
| evm-super-compilation | 3 |  |  | 1 |  |  | 2 |  |  |  |
| filters | 18 |  |  | 3 |  |  |  |  | 9 | 6 |
| fjsp | 3 |  | 1 | 2 |  |  |  |  |  |  |
| fox-geese-corn | 7 |  |  | 1 |  |  | 2 | 2 |  | 2 |
| gametes | 3 |  | 1 | 1 |  |  | 1 |  |  |  |
| graph-clear | 3 |  | 1 | 1 |  |  | 1 |  |  |  |
| gt-sort (*) | 5 | 1 | 1 |  |  |  | 1 |  |  | 2 |
| hitori | 3 | 1 |  | 1 |  |  | 1 |  |  |  |
| hoist-benchmark | 3 |  | 2 |  |  |  | 1 |  |  |  |
| hoist-benchmark-for-minizinc | 3 |  | 2 |  |  |  | 1 |  |  |  |
| java-auto-gen | 3 |  |  | 2 |  |  | 1 |  |  |  |
| kitchen | 3 |  | 1 | 1 |  |  | 1 |  |  |  |
| maximum-dag | 3 |  |  | 3 |  |  |  |  |  |  |
| multiple-constant-multiplication | 3 |  |  |  |  |  | 3 |  |  |  |
| open_stacks | 3 |  | 2 | 1 |  |  |  |  |  |  |
| opt-cryptanalysis | 8 |  |  |  |  |  | 3 |  |  | 5 |
| orthorio | 3 |  |  |  |  |  | 3 |  |  |  |
| p1f | 3 |  | 1 | 1 |  |  | 1 |  |  |  |
| p1f-pjs | 8 |  | 2 |  |  |  | 1 | 1 |  | 4 |
| parity-learning | 5 |  | 2 |  |  |  | 1 |  |  | 2 |
| pentominoes | 7 |  |  | 2 |  | 1 |  |  | 4 |  |
| rcpsp | 3 |  | 2 |  |  |  | 1 |  |  |  |
| rel2onto (*) | 5 |  | 1 |  |  |  | 2 | 1 |  | 1 |
| roster-sickness (*) | 5 |  |  | 1 |  | 1 | 1 | 1 | 1 |  |
| routing-flexible | 3 |  | 2 |  |  |  | 1 |  |  |  |
| soccer-computational | 8 |  | 1 | 2 |  |  |  | 3 | 2 |  |
| stack-cuttingstock | 3 |  |  | 1 |  |  | 2 |  |  |  |
| sudoku_opt | 3 |  | 2 | 1 |  |  |  |  |  |  |
| surface-based-tsp | 3 |  |  | 2 |  |  | 1 |  |  |  |
| tc-graph-color | 3 |  | 3 |  |  |  |  |  |  |  |
| tower_challenge | 3 |  |  | 1 |  |  | 2 |  |  |  |
| vaccine | 3 |  | 1 | 1 |  |  | 1 |  |  |  |
| valve-network | 3 |  |  | 1 |  |  | 2 |  |  |  |
| yumi-dynamic | 8 | 1 |  |  |  |  | 2 |  |  | 5 |
| amaze2 | 4 |  | 1 | 1 |  |  |  |  |  | 2 |
| cargo | 12 |  |  |  | 1 |  | 1 | 9 |  | 1 |
| chessboard | 3 |  |  | 1 |  |  | 1 |  |  | 1 |
| collaborative-construction | 3 |  |  | 1 |  |  | 1 |  |  | 1 |
| community-detection-rnd | 3 |  | 1 |  |  |  | 1 |  | 1 |  |
| crosswords | 3 | 1 |  |  |  |  | 1 |  |  | 1 |
| fbd1 | 3 |  |  | 1 |  |  | 1 |  |  | 1 |
| fillomino | 8 |  |  | 2 |  |  |  |  | 6 |  |
| flowshop-workers | 3 |  |  |  | 2 |  |  | 1 |  |  |
| freepizza | 3 |  |  | 1 |  |  | 1 | 1 |  |  |
| ghoulomb | 3 |  | 1 | 1 |  |  |  |  |  | 1 |
| harmony | 2 |  |  | 1 |  |  | 1 |  |  |  |
| javarouting | 2 |  |  |  |  |  | 2 |  |  |  |
| median-string | 3 |  |  | 2 |  |  |  | 1 |  |  |
| minimal-decision-sets | 3 |  |  | 1 | 1 |  |  |  | 1 |  |
| mondoku | 3 |  |  | 1 |  |  | 1 |  | 1 |  |
| mqueens | 3 |  |  | 1 |  |  | 1 |  |  | 1 |
| multi-agent-graph-coverage | 3 |  | 1 |  |  |  | 1 | 1 |  |  |
| nfc | 8 |  | 1 |  |  |  | 1 | 2 |  | 4 |
| nmseq | 8 |  |  | 1 | 1 |  |  |  |  | 6 |
| oocsp_racks | 7 |  |  | 2 |  |  |  | 1 | 4 |  |
| openshop | 2 |  |  | 2 |  |  |  |  |  |  |
| pentominoes-zayenz | 4 | 2 |  |  |  |  |  |  | 1 | 1 |
| pillars-and-planks | 3 |  | 1 |  |  |  | 1 |  | 1 |  |
| portal | 3 |  |  |  |  |  | 2 |  | 1 |  |
| products-and-shelves | 3 |  |  | 2 |  |  |  | 1 |  |  |
| rect-euler | 3 |  | 1 |  |  |  | 1 | 1 |  |  |
| rotating-workforce | 7 |  | 1 | 1 |  |  |  |  |  | 5 |
| rubik | 3 |  | 1 | 1 |  |  |  |  | 1 |  |
| smelt | 2 |  |  | 1 |  |  | 1 |  |  |  |
| stable-goods | 2 |  |  | 1 |  |  | 1 |  |  |  |
| still-life-wastage | 3 |  |  | 2 |  |  |  |  | 1 |  |
| sudoku_fixed | 3 |  | 1 | 1 |  |  |  |  | 1 |  |
| tdtsp | 14 |  |  |  |  |  | 2 | 11 |  | 1 |
| tiny-cvrp | 2 |  | 1 |  |  |  | 1 |  |  |  |
| wwtpp-real | 3 |  | 2 |  |  |  |  |  |  | 1 |
| yumi-static | 7 |  |  |  |  |  | 2 | 3 |  | 2 |
| EchoSched | 2 |  |  |  |  |  | 1 |  | 1 |  |
| amaze3 (*) | 5 |  |  | 1 |  |  |  |  | 4 |  |
| atp-stage2 | 3 |  |  | 1 |  |  |  | 2 |  |  |
| bacp | 3 |  |  | 1 |  |  |  |  | 2 |  |
| costas-array | 8 |  |  | 1 |  |  |  |  | 1 | 6 |
| gcc-benchmark | 4 |  |  | 1 |  |  |  |  | 3 |  |
| generalized-peacable-queens | 3 |  |  |  |  |  | 1 |  |  | 2 |
| grid-colouring | 7 |  |  | 1 |  |  |  |  | 3 | 3 |
| ihtc-2024-kletzander | 2 |  |  |  |  |  | 1 | 1 |  |  |
| ihtc-2024-marte | 4 | 1 |  |  |  |  |  | 3 |  |  |
| java-routing | 2 |  |  |  |  |  | 1 | 1 |  |  |
| l2p | 3 |  |  | 1 |  |  |  |  | 2 |  |
| league | 8 |  |  | 1 |  |  |  | 3 | 2 | 2 |
| monitor-placement-1id | 3 |  |  | 1 |  |  |  |  | 2 |  |
| monomatch | 3 |  |  | 1 |  |  |  |  |  | 2 |
| mspsp | 5 |  | 1 |  |  |  |  |  | 4 |  |
| network_50_cstr | 3 |  |  |  | 1 |  |  | 1 |  | 1 |
| on-call-rostering | 7 |  |  |  |  |  | 1 | 4 | 1 | 1 |
| open-stacks | 3 |  |  | 1 |  |  |  |  | 1 | 1 |
| pattern-set-mining-k1 | 1 |  |  |  | 1 |  |  |  |  |  |
| pattern-set-mining-k2 | 2 |  |  |  |  |  | 1 |  |  | 1 |
| pennies-opt | 3 |  |  | 1 |  |  |  |  | 1 | 1 |
| pentominoes-int | 3 |  |  |  |  | 1 |  |  | 2 |  |
| perfect_square | 3 |  |  |  |  | 1 |  | 1 | 1 |  |
| physician-scheduling | 2 |  |  |  |  |  | 1 | 1 |  |  |
| road-cons | 8 |  |  |  | 1 |  |  | 7 |  |  |
| rotating-workforce-scheduling | 3 |  | 1 |  |  |  |  |  | 1 | 1 |
| saeling | 3 |  |  |  |  |  | 1 |  | 1 | 1 |
| skill-allocation | 8 |  |  |  | 1 |  |  | 2 | 2 | 3 |
| speck-optimisation | 3 |  |  |  |  |  | 1 |  | 1 | 1 |
| steiner-systems | 3 |  | 1 |  |  |  |  |  | 1 | 1 |
| stochastic-fjsp (*) | 5 |  |  | 1 |  |  |  | 2 | 2 |  |
| test-scheduling | 7 |  | 1 |  |  |  |  | 3 | 1 | 2 |
| tsptw | 3 |  | 1 |  |  |  |  |  |  | 2 |
| whirlpool | 3 |  | 1 |  |  |  |  |  |  | 2 |
| word-equations | 3 |  |  | 1 |  |  |  | 1 | 1 |  |
| work-task-variation (*) | 5 |  |  |  |  |  | 1 | 3 |  | 1 |
| ATSP | 3 |  |  |  |  |  |  | 2 | 1 |  |
| atsp | 3 |  |  |  |  |  |  | 2 | 1 |  |
| bnn-planner | 3 |  |  |  |  |  |  | 2 | 1 |  |
| city-position | 4 |  |  |  |  |  |  | 4 |  |  |
| cryptanalysis (*) | 5 |  |  |  |  |  |  |  |  | 5 |
| cvrp | 2 |  |  |  |  |  |  | 2 |  |  |
| opt-cryptoanalysis | 4 |  |  |  |  |  |  |  | 3 | 1 |
| ptv | 3 |  |  |  |  |  |  | 2 | 1 |  |
| rectangle-packing | 2 |  |  |  |  |  |  |  | 2 |  |
| roster | 13 |  |  |  |  |  |  | 2 | 11 |  |
| steelmillslab | 7 |  |  |  |  |  |  | 6 | 1 |  |
| train-scheduling (*) | 5 |  |  |  |  |  |  |  |  | 5 |
| unit-commitment | 3 |  |  |  |  |  |  | 2 |  | 1 |
| vrp-submission | 3 |  |  |  |  |  |  | 2 |  | 1 |
| workforce-alloc | 3 |  |  |  |  |  |  | 1 |  | 2 |
| zephyrus | 12 |  |  |  |  |  |  |  | 7 | 5 |
| zephyrus-2016 | 3 |  |  |  |  |  |  |  | 3 |  |

(*) a family with no instance in the held-out set.
