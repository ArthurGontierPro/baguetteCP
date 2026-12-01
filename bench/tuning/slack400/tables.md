runs done 2400 of 2400; instances with the three arms: N 400, P 400
proof bytes written (.pbp + .opb): 3.709 TB

## --no-proof (400 instances)

| arm | complete | verified | incumbent only | share vs off | wins/losses | (1) complete +/- | net |
|---|---|---|---|---|---|---|---|
| off | 107 | - | 236 | 0.500 | 0+/0- | +0/-0 | +0 |
| off-b | 107 | - | 237 | 0.507 | 34+/28- | +1/-1 | +0 |
| slack | 110 | - | 235 | 0.489 | 69+/78- | +4/-1 | +3 |

floor |net(off-b)| = 0

(2) both complete: geometric-mean ratio arm/off, 95 %% bootstrap interval

| arm | solve time | instructions |
|---|---|---|
| off-b | 1.008 [0.979, 1.038] n=106 | 1.000 [1.000, 1.000] n=106 |
| slack | 0.966 [0.899, 1.028] n=106 | 0.937 [0.879, 0.991] n=106 |

(2') neither completes: instructions per node, arm/off (added in D-0304, not part of the rule)

- off-b: 1.000 [0.996, 1.004] n=283
- slack: 0.912 [0.880, 0.945] n=280

(3) optimisation instances neither completes: share of wins on the best objective at 300 s

| arm | instances | wins/losses/ties | share |
|---|---|---|---|
| off-b | 272 | 13/6/253 | 0.513 |
| slack | 270 | 45/51/174 | 0.489 |

(4) stops on resources

| arm | exit 5 (heap budget) | rc 137 (memory scope) | outer timeout rc 124 |
|---|---|---|---|
| off | 7 | 0 | 0 |
| off-b | 6 | 0 | 0 |
| slack | 7 | 0 | 0 |

complete answers gained (+) and lost (-) against off:
- off-b: +2023_sudoku_fixed_sudoku_p20 (sudoku_fixed, SAT); -2013_ghoulomb_4-9-10 (ghoulomb, MIN)
- slack: +2011_depot-placement_ts225_6 (depot-placement, MIN); +2014_fillomino_7x7_0 (fillomino, SAT); +2017_steelmillslab_bench_19_5 (steelmillslab, MIN); +2023_sudoku_fixed_sudoku_p20 (sudoku_fixed, SAT); -2011_costas-array_16 (costas-array, SAT)

rule, slack, --no-proof: (1) net +3, floor 0 [ok]; (2) time 0.966 [0.899, 1.028] n=106 [FAILS]; (3) share 0.489 against off-b 0.513 [ok]; (4) 7 against 7 [ok] => fails this mode

learned PB rows, --no-proof: off's learned_pb runs per node (bins) against slack/off: time on instances both complete, instructions per node on instances neither completes, verdicts

| off's learned-row runs per node | instances | both complete: time gm | neither: instr/node gm [95 %%] | wins/losses | slack's runs per node, median |
|---|---|---|---|---|---|
| 0 (no learned row ran) | 149 | 0.993 [0.952, 1.037] n=51 | 0.998 [0.985, 1.007] n=87 | 12/12 | 0.0 |
| (0, 10] | 73 | 0.972 [0.903, 1.046] n=24 | 0.989 [0.974, 1.005] n=49 | 11/10 | 0.3 |
| (10, 100] | 82 | 0.944 [0.648, 1.212] n=17 | 0.965 [0.908, 1.031] n=64 | 23/20 | 5.0 |
| (100, 1000] | 67 | 0.870 [0.609, 1.174] n=11 | 0.810 [0.740, 0.884] n=54 | 15/25 | 21.6 |
| > 1000 | 29 | 0.969 [0.789, 1.105] n=3 | 0.647 [0.531, 0.838] n=26 | 8/11 | 115.2 |

families, --no-proof: the five each arm wins most and loses most (sum of verdicts against off, instances)
- off-b: wins physician-scheduling +2/3, carpet-cutting +1/3, solbat +1/2, filters +1/2, mspsp +1/1; loses pentominoes -2/3, oocsp_racks -2/3, test-scheduling -2/3, nside -2/3, costas-array -1/2; families won/lost 30/21
- slack: wins physician-scheduling +3/3, seat-moving +2/3, vrplc +2/2, harmony +2/3, pattern-set-mining +1/3; loses pentominoes -2/3, prize-collecting -2/3, filters -2/2, project-planning -2/3, celar -2/3; families won/lost 35/35

## with proof (400 instances)

| arm | complete | verified | incumbent only | share vs off | wins/losses | (1) complete +/- | net |
|---|---|---|---|---|---|---|---|
| off | 89 | 83 | 247 | 0.500 | 0+/0- | +0/-0 | +0 |
| off-b | 89 | 84 | 247 | 0.495 | 27+/31- | +1/-0 | +1 |
| slack | 90 | 85 | 246 | 0.491 | 65+/72- | +4/-2 | +2 |

floor |net(off-b)| = 1

(2) both complete: geometric-mean ratio arm/off, 95 %% bootstrap interval

| arm | solve time | instructions |
|---|---|---|
| off-b | 1.019 [0.992, 1.049] n=83 | 1.000 [1.000, 1.000] n=83 |
| slack | 1.017 [0.932, 1.089] n=81 | 0.953 [0.880, 1.006] n=81 |

(2') neither completes: instructions per node, arm/off (added in D-0304, not part of the rule)

- off-b: 0.995 [0.989, 1.000] n=295
- slack: 0.957 [0.932, 0.984] n=292

(3) optimisation instances neither completes: share of wins on the best objective at 300 s

| arm | instances | wins/losses/ties | share |
|---|---|---|---|
| off-b | 288 | 13/11/264 | 0.503 |
| slack | 286 | 47/42/197 | 0.509 |

(4) stops on resources

| arm | exit 5 (heap budget) | rc 137 (memory scope) | outer timeout rc 124 |
|---|---|---|---|
| off | 6 | 0 | 0 |
| off-b | 6 | 0 | 0 |
| slack | 6 | 0 | 0 |

(5) proofs

| arm | complete answers | VERIFIED | unverified | REJECTED | veripb time ratio | proof size ratio |
|---|---|---|---|---|---|---|
| off | 89 | 83 | 6 | 0 |  |  |
| off-b | 89 | 84 | 5 | 0 | 0.992 [0.966, 1.019] n=83 | 1.000 [1.000, 1.000] n=83 |
| slack | 90 | 85 | 5 | 0 | 0.952 [0.881, 1.012] n=81 | 0.972 [0.902, 1.027] n=81 |

complete answers gained (+) and lost (-) against off:
- off-b: +2013_nonogram_dom_10 (nonogram, SAT)
- slack: +2011_depot-placement_ts225_6 (depot-placement, MIN); +2011_solbat_sb_13_13_5_3 (solbat, SAT); +2013_nmseq_99 (nmseq, SAT); +2020_minimal-decision-sets_breast-cancer_train4 (minimal-decision-sets, MIN); -2011_costas-array_16 (costas-array, SAT); -2017_steelmillslab_bench_13_0 (steelmillslab, MIN)

rule, slack, with proof: (1) net +2, floor 1 [ok]; (2) time 1.017 [0.932, 1.089] n=81 [FAILS]; (3) share 0.509 against off-b 0.503 [ok]; (4) 6 against 6 [ok]; (5) ok => fails this mode

learned PB rows, with proof: off's learned_pb runs per node (bins) against slack/off: time on instances both complete, instructions per node on instances neither completes, verdicts

| off's learned-row runs per node | instances | both complete: time gm | neither: instr/node gm [95 %%] | wins/losses | slack's runs per node, median |
|---|---|---|---|---|---|
| 0 (no learned row ran) | 160 | 1.058 [1.004, 1.120] n=36 | 0.992 [0.971, 1.004] n=101 | 15/13 | 0.0 |
| (0, 10] | 80 | 1.030 [0.972, 1.095] n=21 | 0.989 [0.971, 1.008] n=59 | 10/12 | 0.3 |
| (10, 100] | 74 | 0.899 [0.549, 1.215] n=12 | 0.988 [0.943, 1.045] n=60 | 18/18 | 3.7 |
| (100, 1000] | 66 | 0.956 [0.737, 1.181] n=10 | 0.958 [0.871, 1.064] n=54 | 16/25 | 25.0 |
| > 1000 | 20 | 1.247 [1.042, 1.494] n=2 | 0.634 [0.566, 0.708] n=18 | 6/4 | 115.2 |

families, with proof: the five each arm wins most and loses most (sum of verdicts against off, instances)
- off-b: wins harmony +2/3, costas-array +1/2, ship-schedule +1/3, filters +1/2, league +1/3; loses gfd-schedule -2/3, carpet-cutting -1/3, wwtpp-real -1/2, amaze -1/2, mspsp -1/1; families won/lost 19/23
- slack: wins harmony +3/3, tpp +2/2, cargo +2/3, nmseq +2/2, code-generator +2/2; loses fast-food -3/3, prize-collecting -3/3, rectangle-packing -3/3, mapping -2/2, radiation -2/2; families won/lost 31/34

## The verdict

- slack: not a candidate

REJECTED proofs: none
