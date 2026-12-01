# D-0300: the campaign

runs done: 984.

REJECTED proofs: none. VERIFIED: 162, check timed out or failed: 4.

Proof written (.pbp + .opb, every one deleted after its check): 1.28 TB.

# Part A: the learned PB row's wake, BAGUETTE_PB_WAKE=slack (72 instances)

## --no-proof

| arm | complete | verified | verified +/- vs off | learned_pb runs/node (median) |
|---|---|---|---|---|
| off | 35 | - | +0 / -0 | 121.3 (n=50) |
| offb | 36 | - | +1 / -0 | 121.3 (n=50) |
| pw | 36 | - | +2 / -1 | 13.0 (n=50) |
| pwt | 36 | - | +5 / -4 | 3.8 (n=49) |

noise floor (verified answers, max of off-b's gains and losses against off): 1

Both arms complete:

| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm |
|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 35 | 35 | 0.991 | [0.956, 1.027] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 |
| slack vs off | 34 | 21 | 0.891 | [0.723, 1.049] | 0.885 | [0.729, 1.016] | 0.951 | [0.803, 1.078] | 0.931 |
| slack+two vs off | 31 | 13 | 0.842 | [0.561, 1.212] | 0.808 | [0.553, 1.123] | 0.934 | [0.680, 1.250] | 0.864 |
| slack+two vs slack | 32 | 13 | 0.981 | [0.739, 1.318] | 0.961 | [0.770, 1.222] | 1.018 | [0.826, 1.300] | 0.944 |

Neither arm complete:

| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |
|---|---|---|---|---|---|
| off-b vs off (NOISE) | 36 | 0.998 | [0.989, 1.005] | 0.999 | 2/0/25 |
| slack vs off | 35 | 0.806 | [0.717, 0.896] | 0.907 | 6/5/15 |
| slack+two vs off | 32 | 0.787 | [0.701, 0.878] | 0.896 | 6/8/9 |
| slack+two vs slack | 32 | 0.997 | [0.941, 1.049] | 1.000 | 5/7/11 |

## with proof

| arm | complete | verified | verified +/- vs off | learned_pb runs/node (median) |
|---|---|---|---|---|
| off | 23 | 23 | +0 / -0 | 142.6 (n=47) |
| offb | 25 | 25 | +2 / -0 | 148.5 (n=47) |
| pw | 23 | 23 | +2 / -2 | 11.4 (n=47) |
| pwt | 25 | 25 | +4 / -2 | 3.2 (n=46) |

noise floor (verified answers, max of off-b's gains and losses against off): 2

Both arms complete:

| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm |
|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 23 | 23 | 1.010 | [0.982, 1.045] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 |
| slack vs off | 21 | 13 | 0.885 | [0.683, 1.053] | 0.865 | [0.680, 1.010] | 0.913 | [0.723, 1.074] | 0.947 |
| slack+two vs off | 21 | 11 | 0.778 | [0.470, 1.254] | 0.771 | [0.478, 1.225] | 0.896 | [0.582, 1.374] | 0.861 |
| slack+two vs slack | 22 | 11 | 0.923 | [0.653, 1.364] | 0.950 | [0.704, 1.362] | 0.989 | [0.737, 1.435] | 0.961 |

Neither arm complete:

| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |
|---|---|---|---|---|---|
| off-b vs off (NOISE) | 47 | 1.005 | [0.999, 1.010] | 1.014 | 0/0/31 |
| slack vs off | 47 | 0.886 | [0.821, 0.947] | 0.948 | 4/4/24 |
| slack+two vs off | 45 | 0.872 | [0.806, 0.938] | 0.967 | 6/7/18 |
| slack+two vs slack | 46 | 1.007 | [0.957, 1.070] | 1.001 | 8/6/17 |

## The rule (coordinator, 2026-11-30)

| arm | lost beyond the floor? (N, P) | wall gm [95 %] N | instr gm [95 %] N | wall gm [95 %] P | instr gm [95 %] P | candidate |
|---|---|---|---|---|---|---|
| pw | ok -1 (floor 1); ok -2 (floor 2) | 0.891 [0.719, 1.046] | 0.885 [0.731, 1.019] | 0.885 [0.664, 1.051] | 0.865 [0.658, 1.012] | no |
| pwt | FAILS -4 (floor 1); ok -2 (floor 2) | 0.842 [0.551, 1.230] | 0.808 [0.550, 1.141] | 0.778 [0.457, 1.244] | 0.771 [0.469, 1.218] | no |

# Part B: probing with the yield stop, BAGUETTE_PROBE=yield, K = 300 (81 instances)

## --no-proof

| arm | complete | verified | verified +/- vs off | learned_pb runs/node (median) | pass CPU s, median [q1, q3] | yield stop hit | failed literals, median |
|---|---|---|---|---|---|---|---|
| off | 42 | - | +0 / -0 | 27.2 (n=53) | - | - | - |
| offb | 43 | - | +1 / -0 | 27.2 (n=53) | - | - | - |
| root | 42 | - | +3 / -3 | 28.5 (n=48) | - | - | - |
| yld | 42 | - | +2 / -2 | 40.3 (n=50) | - | - | - |

noise floor (verified answers, max of off-b's gains and losses against off): 1

Both arms complete:

| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm |
|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 42 | 42 | 0.985 | [0.954, 1.016] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 |
| root vs off | 39 | 11 | 1.056 | [0.695, 1.568] | 1.083 | [0.719, 1.578] | 0.630 | [0.335, 1.019] | 1.719 |
| yield vs off | 40 | 16 | 1.008 | [0.770, 1.254] | 1.029 | [0.800, 1.261] | 0.833 | [0.670, 0.994] | 1.236 |
| yield vs root | 40 | 28 | 0.946 | [0.652, 1.431] | 0.960 | [0.682, 1.439] | 1.323 | [0.828, 2.527] | 0.726 |

Neither arm complete:

| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |
|---|---|---|---|---|---|
| off-b vs off (NOISE) | 38 | 0.994 | [0.987, 1.001] | 0.982 | 0/1/28 |
| root vs off | 36 | 1.056 | [0.999, 1.129] | 0.948 | 6/11/10 |
| yield vs off | 37 | 1.056 | [1.007, 1.122] | 0.941 | 3/10/15 |
| yield vs root | 37 | 1.001 | [0.965, 1.038] | 0.990 | 4/7/14 |

Instances off solves in under 20 s (17): the share of the run in the pass, and against off (instances the arm completes too):

| arm | share of the run in the pass, median [q1, q3] | n both | wall gm | instr gm | nodes gm |
|---|---|---|---|---|---|
| root | - | 17 | 1.747 | 1.666 | 0.479 |
| yld | - | 17 | 1.480 | 1.471 | 0.873 |
| offb | - | 17 | 0.999 | 1.000 | 1.000 |

## with proof

| arm | complete | verified | verified +/- vs off | learned_pb runs/node (median) | pass CPU s, median [q1, q3] | yield stop hit | failed literals, median |
|---|---|---|---|---|---|---|---|
| off | 29 | 28 | +0 / -0 | 27.2 (n=51) | - | - | - |
| offb | 31 | 30 | +2 / -0 | 27.2 (n=51) | - | - | - |
| root | 28 | 27 | +2 / -3 | 19.6 (n=46) | - | - | - |
| yld | 30 | 29 | +2 / -1 | 30.0 (n=48) | - | - | - |

noise floor (verified answers, max of off-b's gains and losses against off): 2

Both arms complete:

| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm |
|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 29 | 29 | 0.993 | [0.960, 1.024] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 |
| root vs off | 26 | 7 | 0.830 | [0.496, 1.301] | 0.869 | [0.522, 1.359] | 0.466 | [0.193, 0.845] | 1.863 |
| yield vs off | 28 | 9 | 1.024 | [0.792, 1.281] | 1.031 | [0.812, 1.266] | 0.852 | [0.692, 1.029] | 1.210 |
| yield vs root | 27 | 20 | 1.229 | [0.853, 1.992] | 1.182 | [0.829, 1.919] | 1.762 | [1.037, 3.962] | 0.671 |

Neither arm complete:

| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |
|---|---|---|---|---|---|
| off-b vs off (NOISE) | 50 | 0.999 | [0.989, 1.006] | 1.009 | 0/0/32 |
| root vs off | 50 | 1.032 | [0.990, 1.080] | 0.969 | 9/8/17 |
| yield vs off | 50 | 1.040 | [1.009, 1.076] | 0.968 | 6/6/22 |
| yield vs root | 50 | 1.007 | [0.974, 1.039] | 0.995 | 3/6/24 |

Instances off solves in under 20 s (15): the share of the run in the pass, and against off (instances the arm completes too):

| arm | share of the run in the pass, median [q1, q3] | n both | wall gm | instr gm | nodes gm |
|---|---|---|---|---|---|
| root | - | 15 | 1.099 | 1.112 | 0.383 |
| yld | - | 15 | 1.382 | 1.348 | 0.955 |
| offb | - | 15 | 1.015 | 1.000 | 1.000 |

## The rule (coordinator, 2026-11-30)

| arm | lost beyond the floor? (N, P) | wall gm [95 %] N | instr gm [95 %] N | wall gm [95 %] P | instr gm [95 %] P | candidate |
|---|---|---|---|---|---|---|
| root | FAILS -3 (floor 1); FAILS -3 (floor 2) | 1.056 [0.699, 1.542] | 1.083 [0.717, 1.548] | 0.830 [0.499, 1.318] | 0.869 [0.523, 1.368] | no |
| yld | FAILS -2 (floor 1); ok -1 (floor 2) | 1.008 [0.776, 1.253] | 1.029 [0.802, 1.260] | 1.024 [0.785, 1.285] | 1.031 [0.807, 1.277] | no |

