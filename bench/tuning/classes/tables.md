# D-0287: the classes campaign

runs done: 720 of 720.

REJECTED proofs: none. VERIFIED: 115, check timed out or failed: 1.

## --no-proof

| arm | complete | verified | gained / lost vs off (verified) | learned_pb runs/node (median) | eff/node (median) |
|---|---|---|---|---|---|
| off | 35 | - | +0 / -0 | 121.3 (n=50) | 0.110 |
| offb | 35 | - | +0 / -0 | 121.3 (n=50) | 0.110 |
| cls | 34 | - | +7 / -8 | 40.9 (n=48) | 0.000 |
| two | 35 | - | +5 / -5 | 30.3 (n=50) | 0.000 |
| new | 32 | - | +0 / -3 | 52.2 (n=50) | 0.100 |

noise floor (verified answers, max of off-b's gains and losses against off): 0

Both arms complete:

| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm |
|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 35 | 35 | 1.025 | [1.000, 1.052] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 |
| classes vs off | 27 | 1 | 1.240 | [0.766, 2.083] | 1.174 | [0.777, 1.846] | 1.343 | [0.874, 2.100] | 0.874 |
| two vs off | 30 | 13 | 0.802 | [0.530, 1.165] | 0.809 | [0.563, 1.132] | 0.931 | [0.683, 1.259] | 0.869 |
| new vs off | 32 | 21 | 0.935 | [0.805, 1.062] | 0.953 | [0.836, 1.063] | 0.948 | [0.857, 1.021] | 1.006 |
| two vs off-b | 30 | 13 | 0.781 | [0.523, 1.129] | 0.809 | [0.563, 1.132] | 0.931 | [0.683, 1.259] | 0.869 |
| new vs off-b | 32 | 21 | 0.913 | [0.792, 1.032] | 0.953 | [0.836, 1.063] | 0.948 | [0.857, 1.021] | 1.006 |
| two vs classes | 32 | 2 | 0.680 | [0.470, 0.961] | 0.726 | [0.525, 0.976] | 0.724 | [0.522, 1.000] | 1.002 |

Neither arm complete:

| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |
|---|---|---|---|---|---|
| off-b vs off (NOISE) | 37 | 0.980 | [0.950, 1.000] | 1.010 | 4/1/22 |
| classes vs off | 30 | 0.876 | [0.720, 1.081] | 1.130 | 8/4/9 |
| two vs off | 32 | 0.842 | [0.771, 0.913] | 1.114 | 9/5/9 |
| new vs off | 37 | 1.125 | [1.011, 1.256] | 0.887 | 8/5/14 |
| two vs off-b | 32 | 0.860 | [0.794, 0.927] | 1.097 | 8/6/9 |
| new vs off-b | 37 | 1.147 | [1.033, 1.278] | 0.879 | 5/6/16 |
| two vs classes | 35 | 0.944 | [0.801, 1.088] | 0.994 | 7/8/8 |

Propagator runs per node by cost class (diag: classes), ratio gm against off:

| arm | n | cheap | row | learned_row | global | instr per node, global >= 1 run/node | instr per node, no global |
|---|---|---|---|---|---|---|---|
| offb | 72 | 0.991 | 0.993 | 0.997 | 0.999 | 0.992 (14) | 0.974 (23) |
| cls | 72 | 1.603 | 0.770 | 0.297 | 0.414 | 0.802 (20) | 0.908 (25) |
| two | 72 | 1.146 | 1.142 | 0.308 | 0.410 | 0.755 (18) | 0.829 (24) |
| new | 72 | 0.902 | 0.987 | 0.332 | 0.989 | 1.029 (15) | 1.181 (25) |

## with proof

| arm | complete | verified | gained / lost vs off (verified) | learned_pb runs/node (median) | eff/node (median) |
|---|---|---|---|---|---|
| off | 23 | 23 | +0 / -0 | 133.1 (n=47) | 0.110 |
| offb | 24 | 23 | +0 / -0 | 137.3 (n=47) | 0.110 |
| cls | 21 | 21 | +3 / -5 | 28.4 (n=46) | 0.000 |
| two | 27 | 27 | +6 / -2 | 31.2 (n=47) | 0.000 |
| new | 21 | 21 | +0 / -2 | 39.0 (n=47) | 0.080 |

noise floor (verified answers, max of off-b's gains and losses against off): 0

Both arms complete:

| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm |
|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 23 | 23 | 1.002 | [0.972, 1.035] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 |
| classes vs off | 18 | 1 | 1.026 | [0.691, 1.599] | 0.952 | [0.649, 1.461] | 1.053 | [0.670, 1.705] | 0.904 |
| two vs off | 21 | 11 | 0.828 | [0.512, 1.314] | 0.812 | [0.519, 1.258] | 0.930 | [0.607, 1.419] | 0.873 |
| new vs off | 21 | 14 | 0.911 | [0.753, 1.071] | 0.903 | [0.769, 1.035] | 0.910 | [0.790, 1.020] | 0.992 |
| two vs off-b | 21 | 11 | 0.821 | [0.514, 1.292] | 0.812 | [0.519, 1.258] | 0.930 | [0.607, 1.419] | 0.873 |
| new vs off-b | 21 | 14 | 0.904 | [0.750, 1.056] | 0.903 | [0.769, 1.035] | 0.910 | [0.790, 1.020] | 0.992 |
| two vs classes | 20 | 1 | 0.784 | [0.532, 1.153] | 0.829 | [0.559, 1.218] | 0.823 | [0.527, 1.299] | 1.008 |

Neither arm complete:

| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |
|---|---|---|---|---|---|
| off-b vs off (NOISE) | 48 | 1.004 | [0.995, 1.013] | 0.985 | 2/0/31 |
| classes vs off | 46 | 0.928 | [0.828, 1.062] | 1.072 | 12/6/12 |
| two vs off | 43 | 0.911 | [0.853, 0.969] | 1.087 | 10/2/17 |
| new vs off | 49 | 1.076 | [1.004, 1.151] | 0.914 | 8/3/22 |
| two vs off-b | 42 | 0.908 | [0.848, 0.965] | 1.108 | 10/4/15 |
| new vs off-b | 48 | 1.073 | [1.002, 1.149] | 0.925 | 8/5/20 |
| two vs classes | 44 | 1.007 | [0.881, 1.141] | 0.982 | 8/9/12 |

Propagator runs per node by cost class (diag: classes), ratio gm against off:

| arm | n | cheap | row | learned_row | global | instr per node, global >= 1 run/node | instr per node, no global |
|---|---|---|---|---|---|---|---|
| offb | 68 | 0.995 | 0.999 | 1.004 | 0.996 | 0.996 (21) | 1.010 (24) |
| cls | 68 | 1.489 | 0.768 | 0.275 | 0.404 | 0.799 (24) | 0.982 (26) |
| two | 68 | 1.156 | 1.154 | 0.320 | 0.410 | 0.833 (22) | 0.949 (25) |
| new | 68 | 0.925 | 0.998 | 0.331 | 0.992 | 0.992 (22) | 1.143 (25) |

## The rule (coordinator, 2026-11-30)

| arm | lost beyond the floor? (N, P) | wall gm [95 %] N | instr gm [95 %] N | wall gm [95 %] P | instr gm [95 %] P | candidate |
|---|---|---|---|---|---|---|
| cls | FAILS -8 (floor 0); FAILS -5 (floor 0) | 1.240 [0.765, 2.081] | 1.174 [0.771, 1.882] | 1.026 [0.674, 1.567] | 0.952 [0.633, 1.439] | no |
| two | FAILS -5 (floor 0); FAILS -2 (floor 0) | 0.802 [0.539, 1.169] | 0.809 [0.566, 1.124] | 0.828 [0.490, 1.322] | 0.812 [0.497, 1.273] | no |
| new | FAILS -3 (floor 0); FAILS -2 (floor 0) | 0.935 [0.797, 1.060] | 0.953 [0.838, 1.063] | 0.911 [0.749, 1.069] | 0.903 [0.761, 1.035] | no |
