# D-0283 step 1: the held-out campaigns, beyond the count of complete answers

Ratios are ARM / BASE (below 1: the switch is faster). Columns: median | [q1, q3] | geometric mean | count > 1.2 | count < 0.8 | n. Wall: pairs whose slower run took >= 1 s. Instructions: perf instructions:u of the solver process (load does not move them). 'same tree': both arms visited the same number of nodes.

## D-0267 (free default)

### --no-proof, instances both arms complete

| pair | both complete | same tree | wall: med | [q1, q3] | gm | >1.2 | <0.8 | n | nodes: med | [q1, q3] | gm | >1.2 | <0.8 | n | instr: med | [q1, q3] | gm | >1.2 | <0.8 | n |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 107 | 107 | 1.00 | [0.97, 1.05] | 1.018 | 8 | 2 | 93 | 1.00 | [1.00, 1.00] | 1.000 | 0 | 0 | 107 | 1.00 | [1.00, 1.00] | 1.000 | 0 | 0 | 107 |
| rec vs off | 103 | 5 | 0.98 | [0.70, 1.34] | 0.944 | 24 | 33 | 88 | 1.00 | [0.71, 1.18] | 0.999 | 24 | 28 | 103 | 0.98 | [0.69, 1.16] | 0.954 | 24 | 32 | 103 |
| rec vs off-b | 103 | 5 | 0.94 | [0.63, 1.31] | 0.937 | 23 | 35 | 89 | 1.00 | [0.74, 1.18] | 1.004 | 24 | 27 | 103 | 0.98 | [0.71, 1.16] | 0.959 | 24 | 31 | 103 |
| classes vs off | 100 | 4 | 1.13 | [0.75, 1.55] | 1.109 | 39 | 25 | 86 | 1.01 | [0.75, 1.39] | 1.095 | 33 | 26 | 100 | 1.03 | [0.75, 1.48] | 1.065 | 36 | 30 | 100 |
| classes vs off-b | 100 | 4 | 1.13 | [0.67, 1.56] | 1.083 | 39 | 28 | 87 | 1.01 | [0.75, 1.39] | 1.098 | 34 | 26 | 100 | 1.03 | [0.75, 1.48] | 1.058 | 36 | 30 | 100 |
| probe vs off | 104 | 37 | 1.07 | [0.87, 1.64] | 1.112 | 38 | 23 | 96 | 1.00 | [0.70, 1.00] | 0.675 | 13 | 30 | 104 | 1.07 | [0.96, 1.69] | 1.173 | 41 | 20 | 104 |
| probe vs off-b | 103 | 37 | 1.06 | [0.84, 1.64] | 1.100 | 37 | 23 | 95 | 1.00 | [0.70, 1.00] | 0.675 | 13 | 29 | 103 | 1.08 | [0.96, 1.69] | 1.182 | 41 | 19 | 103 |

95 % bootstrap interval of the geometric mean, both complete (--no-proof):

| pair | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm | same tree: n, instr gm | tree changed: n, instr gm, nodes gm |
|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 1.018 | [0.993, 1.047] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 | 107, 1.000 | 0, nan, nan |
| rec vs off | 0.944 | [0.771, 1.170] | 0.954 | [0.809, 1.130] | 0.999 | [0.858, 1.179] | 0.955 | 5, 1.006 | 98, 0.952, 0.999 |
| rec vs off-b | 0.937 | [0.773, 1.162] | 0.959 | [0.813, 1.137] | 1.004 | [0.860, 1.183] | 0.956 | 5, 1.006 | 98, 0.957, 1.004 |
| classes vs off | 1.109 | [0.931, 1.342] | 1.065 | [0.915, 1.262] | 1.095 | [0.933, 1.309] | 0.973 | 4, 1.008 | 96, 1.068, 1.099 |
| classes vs off-b | 1.083 | [0.912, 1.308] | 1.058 | [0.905, 1.254] | 1.098 | [0.936, 1.311] | 0.963 | 4, 1.008 | 96, 1.060, 1.102 |
| probe vs off | 1.112 | [0.907, 1.338] | 1.173 | [0.982, 1.392] | 0.675 | [0.467, 0.893] | 1.738 | 37, 1.391 | 67, 1.068, 0.544 |
| probe vs off-b | 1.100 | [0.912, 1.318] | 1.182 | [0.983, 1.403] | 0.675 | [0.471, 0.903] | 1.749 | 37, 1.390 | 66, 1.079, 0.542 |

### --no-proof, instances NEITHER arm completes (both ran to the limit)

| pair | n | nodes reached: med | [q1, q3] | gm | >1.2 | <0.8 | n | instr/node: med | [q1, q3] | gm | >1.2 | <0.8 | n | objective better/worse/same |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 291 | 1.00 | [0.96, 1.04] | 1.001 | 12 | 3 | 284 | 1.00 | [0.99, 1.01] | 0.998 | 0 | 0 | 284 | 11/7/219 |
| rec vs off | 281 | 1.00 | [0.90, 1.12] | 1.002 | 43 | 28 | 272 | 1.00 | [0.92, 1.08] | 0.986 | 27 | 29 | 272 | 83/81/68 |
| rec vs off-b | 281 | 1.00 | [0.90, 1.11] | 1.002 | 43 | 29 | 272 | 1.00 | [0.92, 1.07] | 0.987 | 26 | 31 | 272 | 84/80/68 |
| classes vs off | 285 | 1.01 | [0.86, 1.21] | 1.008 | 71 | 45 | 277 | 0.98 | [0.82, 1.10] | 0.943 | 42 | 64 | 277 | 79/88/67 |
| classes vs off-b | 285 | 1.01 | [0.86, 1.21] | 1.008 | 75 | 49 | 277 | 0.98 | [0.84, 1.11] | 0.944 | 45 | 63 | 277 | 77/89/68 |
| probe vs off | 287 | 0.99 | [0.92, 1.06] | 0.987 | 17 | 22 | 280 | 1.01 | [0.99, 1.04] | 1.020 | 17 | 9 | 280 | 50/51/136 |
| probe vs off-b | 286 | 0.99 | [0.94, 1.06] | 0.986 | 18 | 24 | 279 | 1.01 | [0.99, 1.05] | 1.022 | 17 | 8 | 279 | 47/52/137 |

### --no-proof, families (both complete, wall ratio, slower run >= 1 s)

- off-b vs off (NOISE): 64 families; gm < 0.8 in 1, > 1.2 in 5, between in 58. By kind gm: MAX 1.06 (n=9), MIN 1.02 (n=56), SAT 1.00 (n=28). Faster: nonogram 0.78 (2). Slower: smelt 1.35 (1), ship-schedule 1.31 (2), rubik 1.28 (1), filters 1.24 (2), road-cons 1.21 (1)
- rec vs off: 62 families; gm < 0.8 in 23, > 1.2 in 17, between in 22. By kind gm: MAX 0.65 (n=8), MIN 1.01 (n=55), SAT 0.92 (n=25). Faster: solbat 0.15 (2), maximum-dag 0.22 (2), rcpsp-wet 0.25 (1), soccer-computational 0.29 (2), zephyrus 0.30 (1), nonogram 0.33 (2), league 0.37 (2), community-detection-2021 0.39 (1). Slower: rotating-workforce 40.03 (1), l2p 5.26 (1), ATSP 4.55 (1), sdn-chain 3.74 (3), oocsp_racks 2.79 (3), mrcpsp 2.45 (1), mario 2.13 (1), speck-optimisation 1.94 (1)
- rec vs off-b: 63 families; gm < 0.8 in 23, > 1.2 in 15, between in 25. By kind gm: MAX 0.64 (n=9), MIN 0.99 (n=56), SAT 0.96 (n=24). Faster: solbat 0.16 (2), maximum-dag 0.23 (2), rcpsp-wet 0.23 (1), zephyrus 0.31 (1), soccer-computational 0.34 (2), java-auto-gen 0.37 (1), community-detection-2021 0.38 (1), league 0.38 (2). Slower: rotating-workforce 40.62 (1), l2p 5.63 (1), ATSP 4.66 (1), sdn-chain 3.77 (3), oocsp_racks 2.76 (3), mrcpsp 2.33 (1), mario 2.03 (1), speck-optimisation 1.94 (1)
- classes vs off: 62 families; gm < 0.8 in 14, > 1.2 in 28, between in 20. By kind gm: MAX 1.33 (n=7), MIN 1.11 (n=53), SAT 1.05 (n=26). Faster: rubik 0.19 (1), soccer-computational 0.25 (2), mondoku 0.38 (1), rcpsp-wet 0.38 (1), community-detection-2021 0.40 (1), cargo 0.43 (1), league 0.45 (2), stripboard 0.59 (2). Slower: rotating-workforce 47.08 (1), l2p 4.42 (1), sdn-chain 3.97 (3), mario 2.88 (1), opt-cryptoanalysis 2.76 (1), mspsp 2.42 (1), ship-schedule 2.30 (1), smelt 2.30 (1)
- classes vs off-b: 63 families; gm < 0.8 in 17, > 1.2 in 29, between in 17. By kind gm: MAX 1.20 (n=8), MIN 1.08 (n=54), SAT 1.05 (n=25). Faster: rubik 0.15 (1), soccer-computational 0.30 (2), rcpsp-wet 0.36 (1), mondoku 0.37 (1), community-detection-2021 0.39 (1), cargo 0.44 (1), league 0.46 (2), ghoulomb 0.50 (1). Slower: rotating-workforce 47.78 (1), l2p 4.74 (1), sdn-chain 3.99 (3), mario 2.75 (1), opt-cryptoanalysis 2.68 (1), mspsp 2.15 (1), fillomino 1.96 (1), test-scheduling 1.91 (1)
- probe vs off: 64 families; gm < 0.8 in 17, > 1.2 in 24, between in 23. By kind gm: MAX 1.52 (n=10), MIN 1.15 (n=57), SAT 0.93 (n=29). Faster: wwtpp-real 0.02 (1), nonogram 0.07 (2), league 0.47 (2), zephyrus 0.50 (1), rubik 0.50 (2), hrc 0.53 (1), stable-goods 0.62 (1), p1f-pjs 0.63 (1). Slower: costas-array 6.38 (2), stripboard 6.08 (2), ship-schedule 3.33 (3), rotating-workforce 3.06 (1), word-equations 2.80 (1), steiner-systems 2.21 (1), rectangle-packing 2.01 (3), cargo 1.96 (2)
- probe vs off-b: 64 families; gm < 0.8 in 16, > 1.2 in 23, between in 25. By kind gm: MAX 1.46 (n=10), MIN 1.13 (n=57), SAT 0.95 (n=28). Faster: wwtpp-real 0.02 (1), nonogram 0.09 (2), rubik 0.44 (2), league 0.48 (2), zephyrus 0.50 (1), hrc 0.51 (1), skill-allocation 0.56 (1), rcpsp-wet 0.66 (1). Slower: stripboard 5.89 (2), costas-array 5.42 (2), rotating-workforce 3.10 (1), ship-schedule 2.87 (3), word-equations 2.66 (1), steiner-systems 2.08 (1), monitor-placement-1id 2.03 (2), compression 2.00 (1)

### with proof, instances both arms complete

| pair | both complete | same tree | wall: med | [q1, q3] | gm | >1.2 | <0.8 | n | nodes: med | [q1, q3] | gm | >1.2 | <0.8 | n | instr: med | [q1, q3] | gm | >1.2 | <0.8 | n |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 90 | 90 | 1.01 | [0.94, 1.05] | 1.015 | 8 | 1 | 83 | 1.00 | [1.00, 1.00] | 1.000 | 0 | 0 | 90 | 1.00 | [1.00, 1.00] | 1.000 | 0 | 0 | 90 |
| rec vs off | 82 | 5 | 0.98 | [0.72, 1.18] | 0.930 | 17 | 22 | 75 | 1.00 | [0.79, 1.14] | 0.961 | 18 | 21 | 82 | 0.99 | [0.73, 1.09] | 0.926 | 16 | 25 | 82 |
| rec vs off-b | 84 | 5 | 0.97 | [0.68, 1.10] | 0.909 | 16 | 27 | 77 | 1.00 | [0.79, 1.14] | 0.952 | 18 | 22 | 84 | 0.99 | [0.73, 1.09] | 0.917 | 16 | 26 | 84 |
| classes vs off | 82 | 4 | 0.94 | [0.64, 1.29] | 0.945 | 23 | 31 | 78 | 1.00 | [0.72, 1.38] | 0.998 | 24 | 24 | 82 | 0.95 | [0.63, 1.34] | 0.931 | 26 | 29 | 82 |
| classes vs off-b | 84 | 4 | 0.90 | [0.66, 1.33] | 0.924 | 22 | 28 | 80 | 1.00 | [0.72, 1.38] | 0.991 | 24 | 25 | 84 | 0.95 | [0.63, 1.34] | 0.921 | 26 | 30 | 84 |
| probe vs off | 87 | 32 | 1.07 | [0.79, 1.32] | 0.976 | 28 | 21 | 82 | 1.00 | [0.67, 1.00] | 0.620 | 10 | 25 | 87 | 1.04 | [0.93, 1.45] | 1.025 | 33 | 20 | 87 |
| probe vs off-b | 90 | 32 | 1.04 | [0.80, 1.39] | 0.953 | 27 | 21 | 85 | 1.00 | [0.67, 1.00] | 0.625 | 10 | 26 | 90 | 1.03 | [0.93, 1.41] | 1.011 | 33 | 21 | 90 |

95 % bootstrap interval of the geometric mean, both complete (with proof):

| pair | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm | same tree: n, instr gm | tree changed: n, instr gm, nodes gm |
|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 1.015 | [0.990, 1.040] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 | 90, 1.000 | 0, nan, nan |
| rec vs off | 0.930 | [0.805, 1.069] | 0.926 | [0.817, 1.055] | 0.961 | [0.846, 1.107] | 0.964 | 5, 1.005 | 77, 0.921, 0.958 |
| rec vs off-b | 0.909 | [0.791, 1.051] | 0.917 | [0.813, 1.046] | 0.952 | [0.839, 1.090] | 0.963 | 5, 1.005 | 79, 0.912, 0.949 |
| classes vs off | 0.945 | [0.813, 1.104] | 0.931 | [0.805, 1.078] | 0.998 | [0.843, 1.180] | 0.933 | 4, 0.975 | 78, 0.929, 0.997 |
| classes vs off-b | 0.924 | [0.798, 1.074] | 0.921 | [0.795, 1.064] | 0.991 | [0.840, 1.169] | 0.929 | 4, 0.975 | 80, 0.918, 0.991 |
| probe vs off | 0.976 | [0.799, 1.162] | 1.025 | [0.851, 1.213] | 0.620 | [0.415, 0.851] | 1.652 | 32, 1.254 | 55, 0.911, 0.470 |
| probe vs off-b | 0.953 | [0.789, 1.128] | 1.011 | [0.839, 1.191] | 0.625 | [0.426, 0.850] | 1.619 | 32, 1.254 | 58, 0.898, 0.482 |

### with proof, instances NEITHER arm completes (both ran to the limit)

| pair | n | nodes reached: med | [q1, q3] | gm | >1.2 | <0.8 | n | instr/node: med | [q1, q3] | gm | >1.2 | <0.8 | n | objective better/worse/same |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 307 | 1.00 | [0.97, 1.04] | 0.998 | 12 | 9 | 281 | 1.00 | [0.99, 1.01] | 1.002 | 2 | 2 | 281 | 18/13/211 |
| rec vs off | 299 | 1.01 | [0.89, 1.11] | 0.990 | 42 | 37 | 271 | 0.99 | [0.90, 1.08] | 0.998 | 36 | 37 | 271 | 83/94/61 |
| rec vs off-b | 298 | 1.00 | [0.90, 1.12] | 0.992 | 37 | 30 | 270 | 1.00 | [0.90, 1.08] | 0.996 | 34 | 35 | 270 | 81/95/61 |
| classes vs off | 306 | 1.03 | [0.89, 1.31] | 1.075 | 91 | 33 | 278 | 0.94 | [0.76, 1.05] | 0.897 | 31 | 82 | 278 | 90/89/65 |
| classes vs off-b | 305 | 1.04 | [0.91, 1.30] | 1.083 | 90 | 32 | 276 | 0.94 | [0.75, 1.07] | 0.892 | 28 | 81 | 276 | 88/91/65 |
| probe vs off | 304 | 1.00 | [0.93, 1.06] | 0.988 | 23 | 24 | 275 | 1.01 | [0.98, 1.04] | 1.021 | 17 | 8 | 275 | 51/52/140 |
| probe vs off-b | 304 | 0.99 | [0.93, 1.06] | 0.990 | 22 | 18 | 275 | 1.01 | [0.98, 1.04] | 1.019 | 18 | 7 | 275 | 52/52/138 |

### with proof, families (both complete, wall ratio, slower run >= 1 s)

- off-b vs off (NOISE): 59 families; gm < 0.8 in 1, > 1.2 in 6, between in 52. By kind gm: MAX 1.00 (n=8), MIN 1.00 (n=54), SAT 1.05 (n=21). Faster: compression 0.79 (1). Slower: fillomino 1.34 (1), steiner-systems 1.34 (1), l2p 1.30 (1), test-scheduling 1.29 (1), project-planning 1.24 (1), ATSP 1.22 (1)
- rec vs off: 55 families; gm < 0.8 in 16, > 1.2 in 12, between in 27. By kind gm: MAX 0.88 (n=8), MIN 0.91 (n=49), SAT 1.02 (n=18). Faster: zephyrus 0.29 (1), maximum-dag 0.30 (1), rcpsp-wet 0.32 (1), soccer-computational 0.34 (2), league 0.38 (2), nonogram 0.40 (1), stable-goods 0.52 (1), compression 0.53 (1). Slower: oocsp_racks 2.50 (3), mrcpsp 2.37 (1), mario 1.94 (1), pentominoes 1.91 (1), speck-optimisation 1.80 (1), network_50_cstr 1.70 (1), gfd-schedule 1.66 (1), p1f-pjs 1.63 (1)
- rec vs off-b: 56 families; gm < 0.8 in 20, > 1.2 in 11, between in 25. By kind gm: MAX 0.88 (n=8), MIN 0.90 (n=51), SAT 0.96 (n=18). Faster: zephyrus 0.28 (1), maximum-dag 0.30 (1), soccer-computational 0.33 (2), rcpsp-wet 0.34 (1), league 0.39 (2), java-auto-gen 0.42 (1), nonogram 0.47 (1), stable-goods 0.58 (1). Slower: oocsp_racks 2.44 (3), mrcpsp 2.26 (1), mario 2.05 (1), pentominoes 1.95 (1), speck-optimisation 1.78 (1), gfd-schedule 1.78 (1), p1f-pjs 1.77 (1), network_50_cstr 1.68 (1)
- classes vs off: 56 families; gm < 0.8 in 20, > 1.2 in 18, between in 18. By kind gm: MAX 1.34 (n=8), MIN 0.94 (n=52), SAT 0.83 (n=18). Faster: soccer-computational 0.29 (2), rubik 0.31 (1), costas-array 0.37 (1), pentominoes 0.37 (2), mondoku 0.39 (1), rcpsp-wet 0.45 (1), zephyrus-2016 0.46 (2), league 0.49 (2). Slower: bacp 2.80 (1), mario 2.56 (1), solbat 2.31 (1), sdn-chain 2.17 (2), test-scheduling 2.02 (1), mrcpsp 1.81 (1), smelt 1.80 (1), project-planning 1.80 (1)
- classes vs off-b: 56 families; gm < 0.8 in 17, > 1.2 in 15, between in 24. By kind gm: MAX 1.34 (n=8), MIN 0.94 (n=53), SAT 0.75 (n=19). Faster: costas-array 0.28 (1), soccer-computational 0.29 (2), rubik 0.30 (1), pentominoes 0.39 (2), mondoku 0.40 (1), zephyrus-2016 0.46 (2), rcpsp-wet 0.48 (1), league 0.49 (2). Slower: bacp 2.85 (1), mario 2.70 (1), sdn-chain 2.19 (2), solbat 2.07 (1), mspsp 1.93 (1), mrcpsp 1.72 (1), smelt 1.67 (1), pattern-set-mining-k2 1.58 (1)
- probe vs off: 59 families; gm < 0.8 in 17, > 1.2 in 17, between in 25. By kind gm: MAX 1.22 (n=8), MIN 1.01 (n=53), SAT 0.82 (n=21). Faster: wwtpp-real 0.01 (1), nonogram 0.05 (1), zephyrus 0.30 (1), league 0.43 (2), network_50_cstr 0.44 (1), skill-allocation 0.49 (1), stable-goods 0.50 (1), zephyrus-2016 0.52 (2). Slower: cargo 4.11 (2), steiner-systems 2.09 (1), monitor-placement-1id 2.01 (2), word-equations 1.97 (1), rotating-workforce 1.94 (1), sdn-chain 1.91 (3), ship-schedule 1.73 (3), rectangle-packing 1.72 (3)
- probe vs off-b: 60 families; gm < 0.8 in 17, > 1.2 in 17, between in 26. By kind gm: MAX 1.22 (n=8), MIN 1.01 (n=55), SAT 0.76 (n=22). Faster: wwtpp-real 0.01 (1), nonogram 0.06 (1), zephyrus 0.29 (1), network_50_cstr 0.43 (1), league 0.44 (2), skill-allocation 0.52 (1), zephyrus-2016 0.52 (2), rubik 0.54 (2). Slower: cargo 4.19 (2), rotating-workforce 2.14 (1), word-equations 1.95 (1), sdn-chain 1.93 (3), monitor-placement-1id 1.89 (2), monomatch 1.68 (1), mario 1.67 (1), ship-schedule 1.64 (3)

### Learned clauses (all runs that learned, --no-proof): share of clauses the tiered policy keeps (LBD <= 6) and share of width >= 16

| arm | runs | learned (median) | LBD<=6 share: median | mean | width>=16 share: median | evicted/added (median) |
|---|---|---|---|---|---|---|
| cls | 383 | 28950 | 0.112 | 0.194 | 0.860 | 0.697 |
| off | 385 | 27496 | 0.118 | 0.203 | 0.853 | 0.679 |
| offb | 385 | 27172 | 0.118 | 0.204 | 0.849 | 0.670 |
| prb | 378 | 26233 | 0.112 | 0.193 | 0.856 | 0.678 |
| rec | 383 | 25272 | 0.131 | 0.216 | 0.750 | 0.656 |

### Propagator runs per node by cost class (--no-proof, instances where both arms ran, class by family name; arity <= 2 instances are Cheap in the engine but are counted under their family here)

| arm vs base | n | Cheap runs/node ratio gm | Row | Learned_row | Global | all runs/node ratio gm | Global share of runs base -> arm (median) |
|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 393 | 1.001 (391) | 1.000 (380) | 0.993 (232) | 0.999 (168) | 1.001 | 0.004 -> 0.004 (174) |
| rec vs off | 391 | 0.974 (389) | 0.999 (378) | 0.908 (219) | 0.998 (168) | 0.976 | 0.004 -> 0.004 (174) |
| rec vs off-b | 391 | 0.974 (389) | 0.999 (378) | 0.914 (219) | 1.000 (168) | 0.975 | 0.004 -> 0.004 (174) |
| classes vs off | 392 | 1.454 (390) | 0.924 (379) | 0.299 (207) | 0.418 (141) | 1.109 | 0.004 -> 0.001 (173) |
| classes vs off-b | 392 | 1.453 (390) | 0.925 (379) | 0.301 (207) | 0.418 (141) | 1.108 | 0.004 -> 0.001 (173) |
| probe vs off | 393 | 1.238 (390) | 1.288 (380) | 1.014 (220) | 1.187 (168) | 1.264 | 0.004 -> 0.005 (174) |
| probe vs off-b | 393 | 1.237 (390) | 1.288 (380) | 1.022 (220) | 1.189 (168) | 1.263 | 0.004 -> 0.005 (174) |

## D-0252 (fixed default)

### --no-proof, instances both arms complete

| pair | both complete | same tree | wall: med | [q1, q3] | gm | >1.2 | <0.8 | n | nodes: med | [q1, q3] | gm | >1.2 | <0.8 | n | instr: med | [q1, q3] | gm | >1.2 | <0.8 | n |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| off2 vs off (noise, other binary, hours later) | 79 | 79 | 0.95 | [0.89, 1.00] | 0.935 | 1 | 6 | 71 | 1.00 | [1.00, 1.00] | 1.000 | 0 | 0 | 79 | 1.00 | [1.00, 1.00] | 1.000 | 0 | 0 | 79 |
| rec vs off | 78 | 21 | 1.02 | [0.93, 1.09] | 1.001 | 5 | 6 | 71 | 1.00 | [0.96, 1.00] | 0.968 | 0 | 3 | 78 | 1.00 | [0.95, 1.02] | 0.978 | 2 | 4 | 78 |
| classes vs off | 75 | 11 | 1.04 | [0.95, 1.24] | 1.038 | 18 | 8 | 68 | 1.00 | [0.98, 1.07] | 0.997 | 10 | 9 | 75 | 1.01 | [0.92, 1.12] | 0.998 | 14 | 13 | 75 |
| rec+classes vs off | 74 | 6 | 1.04 | [0.84, 1.21] | 1.013 | 17 | 12 | 67 | 1.00 | [0.93, 1.07] | 0.987 | 8 | 8 | 74 | 1.00 | [0.85, 1.13] | 0.983 | 12 | 12 | 74 |
| probe vs off2 | 82 | 38 | 1.04 | [0.96, 1.19] | 1.006 | 19 | 9 | 80 | 1.00 | [0.88, 1.00] | 0.610 | 1 | 17 | 82 | 1.05 | [1.01, 1.27] | 1.085 | 25 | 7 | 82 |

95 % bootstrap interval of the geometric mean, both complete (--no-proof):

| pair | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm | same tree: n, instr gm | tree changed: n, instr gm, nodes gm |
|---|---|---|---|---|---|---|---|---|---|
| off2 vs off (noise, other binary, hours later) | 0.935 | [0.911, 0.958] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 | 79, 1.000 | 0, nan, nan |
| rec vs off | 1.001 | [0.960, 1.039] | 0.978 | [0.951, 1.005] | 0.968 | [0.950, 0.985] | 1.010 | 21, 1.005 | 57, 0.968, 0.957 |
| classes vs off | 1.038 | [0.969, 1.107] | 0.998 | [0.937, 1.060] | 0.997 | [0.954, 1.042] | 1.001 | 11, 1.023 | 64, 0.994, 0.997 |
| rec+classes vs off | 1.013 | [0.940, 1.087] | 0.983 | [0.920, 1.047] | 0.987 | [0.943, 1.029] | 0.996 | 6, 1.001 | 68, 0.981, 0.985 |
| probe vs off2 | 1.006 | [0.808, 1.197] | 1.085 | [0.863, 1.303] | 0.610 | [0.382, 0.853] | 1.779 | 38, 1.245 | 44, 0.964, 0.398 |

### --no-proof, instances NEITHER arm completes (both ran to the limit)

| pair | n | nodes reached: med | [q1, q3] | gm | >1.2 | <0.8 | n | instr/node: med | [q1, q3] | gm | >1.2 | <0.8 | n | objective better/worse/same |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| off2 vs off (noise, other binary, hours later) | 316 | 1.07 | [1.01, 1.14] | 1.080 | 42 | 1 | 307 | 1.01 | [1.00, 1.02] | 1.013 | 0 | 0 | 307 | 34/3/184 |
| rec vs off | 315 | 0.97 | [0.91, 1.02] | 0.943 | 8 | 23 | 306 | 1.02 | [0.98, 1.06] | 1.035 | 20 | 8 | 306 | 14/25/180 |
| classes vs off | 317 | 0.99 | [0.87, 1.13] | 0.984 | 57 | 50 | 308 | 0.99 | [0.87, 1.12] | 0.986 | 48 | 57 | 308 | 36/40/148 |
| rec+classes vs off | 314 | 0.96 | [0.83, 1.08] | 0.941 | 56 | 67 | 305 | 1.00 | [0.88, 1.15] | 1.001 | 67 | 57 | 305 | 33/45/144 |
| probe vs off2 | 314 | 0.99 | [0.96, 1.03] | 0.996 | 12 | 9 | 306 | 1.01 | [0.99, 1.02] | 1.004 | 9 | 10 | 306 | 28/18/176 |

### --no-proof, families (both complete, wall ratio, slower run >= 1 s)

- off2 vs off (noise, other binary, hours later): 52 families; gm < 0.8 in 4, > 1.2 in 0, between in 48. By kind gm: MAX 0.90 (n=10), MIN 0.94 (n=47), SAT 0.96 (n=14). Faster: mrcpsp 0.73 (1), mspsp 0.75 (1), on-call-rostering 0.76 (1), wwtpp-real 0.76 (1). Slower: none
- rec vs off: 53 families; gm < 0.8 in 3, > 1.2 in 5, between in 45. By kind gm: MAX 1.08 (n=10), MIN 0.98 (n=47), SAT 1.03 (n=14). Faster: league 0.57 (2), sdn-chain 0.76 (1), cyclic-rcpsp 0.78 (1). Slower: word-equations 1.56 (1), steelmillslab 1.51 (1), smelt 1.38 (1), hrc 1.21 (1), evm-super-compilation 1.20 (1)
- classes vs off: 49 families; gm < 0.8 in 5, > 1.2 in 14, between in 30. By kind gm: MAX 1.01 (n=9), MIN 1.04 (n=45), SAT 1.04 (n=14). Faster: stripboard 0.37 (1), pattern-set-mining-k2 0.45 (1), league 0.63 (2), fast-food 0.75 (1), perfect_square 0.79 (1). Slower: carpet-cutting 1.65 (1), mspsp 1.55 (1), steelmillslab 1.45 (1), java-auto-gen 1.45 (1), monitor-placement-1id 1.44 (1), maximum-dag 1.41 (1), monomatch 1.39 (1), is 1.37 (2)
- rec+classes vs off: 49 families; gm < 0.8 in 7, > 1.2 in 15, between in 27. By kind gm: MAX 0.97 (n=9), MIN 1.00 (n=45), SAT 1.10 (n=13). Faster: stripboard 0.38 (1), league 0.50 (2), pattern-set-mining-k2 0.53 (1), filters 0.65 (2), nonogram 0.74 (1), fast-food 0.77 (1), cyclic-rcpsp 0.79 (1). Slower: monomatch 1.92 (1), monitor-placement-1id 1.87 (1), hrc 1.69 (1), carpet-cutting 1.65 (1), nmseq 1.51 (1), java-auto-gen 1.51 (1), is 1.36 (2), mspsp 1.34 (1)
- probe vs off2: 58 families; gm < 0.8 in 6, > 1.2 in 12, between in 40. By kind gm: MAX 1.18 (n=10), MIN 1.14 (n=55), SAT 0.58 (n=15). Faster: wwtpp-real 0.00 (1), nonogram 0.03 (1), monitor-placement-1id 0.09 (1), league 0.47 (2), pattern-set-mining-k2 0.54 (1), hrc 0.54 (1). Slower: zephyrus 4.17 (3), zephyrus-2016 3.70 (2), train 2.07 (1), diameterc-mst 1.82 (1), ship-schedule 1.79 (3), l2p 1.52 (2), network_50_cstr 1.49 (2), pentominoes 1.43 (3)

### with proof, instances both arms complete

| pair | both complete | same tree | wall: med | [q1, q3] | gm | >1.2 | <0.8 | n | nodes: med | [q1, q3] | gm | >1.2 | <0.8 | n | instr: med | [q1, q3] | gm | >1.2 | <0.8 | n |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| off2 vs off (noise, other binary, hours later) | 69 | 69 | 0.94 | [0.87, 0.98] | 0.919 | 0 | 6 | 66 | 1.00 | [1.00, 1.00] | 1.000 | 0 | 0 | 69 | 1.00 | [1.00, 1.00] | 1.000 | 0 | 0 | 69 |
| rec vs off | 68 | 18 | 0.98 | [0.93, 1.03] | 0.960 | 3 | 8 | 64 | 1.00 | [0.96, 1.00] | 0.964 | 0 | 3 | 68 | 1.00 | [0.95, 1.00] | 0.960 | 0 | 5 | 68 |
| classes vs off | 66 | 9 | 0.95 | [0.79, 1.11] | 0.931 | 12 | 16 | 62 | 1.00 | [0.98, 1.06] | 0.987 | 8 | 9 | 66 | 0.97 | [0.80, 1.09] | 0.923 | 9 | 16 | 66 |
| rec+classes vs off | 66 | 5 | 0.92 | [0.77, 1.10] | 0.914 | 8 | 19 | 62 | 1.00 | [0.93, 1.07] | 0.971 | 5 | 8 | 66 | 0.94 | [0.78, 1.10] | 0.895 | 8 | 19 | 66 |
| probe vs off2 | 71 | 34 | 1.03 | [0.96, 1.18] | 0.936 | 17 | 8 | 69 | 1.00 | [0.88, 1.00] | 0.671 | 1 | 14 | 71 | 1.02 | [1.00, 1.19] | 0.992 | 16 | 7 | 71 |

95 % bootstrap interval of the geometric mean, both complete (with proof):

| pair | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm | same tree: n, instr gm | tree changed: n, instr gm, nodes gm |
|---|---|---|---|---|---|---|---|---|---|
| off2 vs off (noise, other binary, hours later) | 0.919 | [0.897, 0.939] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 | 69, 1.000 | 0, nan, nan |
| rec vs off | 0.960 | [0.928, 0.991] | 0.960 | [0.933, 0.984] | 0.964 | [0.944, 0.981] | 0.996 | 18, 0.996 | 50, 0.947, 0.951 |
| classes vs off | 0.931 | [0.861, 1.005] | 0.923 | [0.858, 0.990] | 0.987 | [0.939, 1.034] | 0.935 | 9, 0.989 | 57, 0.913, 0.985 |
| rec+classes vs off | 0.914 | [0.846, 0.985] | 0.895 | [0.832, 0.961] | 0.971 | [0.930, 1.012] | 0.922 | 5, 0.969 | 61, 0.889, 0.969 |
| probe vs off2 | 0.936 | [0.760, 1.090] | 0.992 | [0.798, 1.168] | 0.671 | [0.449, 0.888] | 1.479 | 34, 1.177 | 37, 0.849, 0.465 |

### with proof, instances NEITHER arm completes (both ran to the limit)

| pair | n | nodes reached: med | [q1, q3] | gm | >1.2 | <0.8 | n | instr/node: med | [q1, q3] | gm | >1.2 | <0.8 | n | objective better/worse/same |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| off2 vs off (noise, other binary, hours later) | 328 | 1.06 | [1.01, 1.14] | 1.074 | 41 | 0 | 316 | 1.00 | [1.00, 1.02] | 1.011 | 3 | 0 | 316 | 43/4/178 |
| rec vs off | 331 | 0.99 | [0.94, 1.03] | 0.975 | 10 | 10 | 320 | 1.01 | [0.98, 1.03] | 1.020 | 8 | 5 | 320 | 20/22/185 |
| classes vs off | 331 | 1.04 | [0.92, 1.19] | 1.043 | 72 | 35 | 320 | 0.97 | [0.81, 1.06] | 0.941 | 38 | 74 | 320 | 48/33/144 |
| rec+classes vs off | 330 | 1.01 | [0.91, 1.16] | 1.010 | 73 | 43 | 319 | 0.97 | [0.81, 1.08] | 0.957 | 44 | 73 | 319 | 50/34/141 |
| probe vs off2 | 327 | 1.00 | [0.96, 1.04] | 1.010 | 17 | 7 | 314 | 1.01 | [0.99, 1.03] | 1.002 | 6 | 8 | 314 | 32/21/176 |

### with proof, families (both complete, wall ratio, slower run >= 1 s)

- off2 vs off (noise, other binary, hours later): 49 families; gm < 0.8 in 3, > 1.2 in 0, between in 46. By kind gm: MAX 0.94 (n=9), MIN 0.92 (n=45), SAT 0.89 (n=12). Faster: tc-graph-color 0.67 (1), wwtpp-real 0.73 (1), opt-cryptoanalysis 0.80 (1). Slower: none
- rec vs off: 48 families; gm < 0.8 in 4, > 1.2 in 2, between in 42. By kind gm: MAX 1.00 (n=9), MIN 0.94 (n=43), SAT 1.00 (n=12). Faster: league 0.65 (2), sdn-chain 0.65 (1), opt-cryptoanalysis 0.75 (1), tc-graph-color 0.76 (1). Slower: carpet-cutting 1.27 (1), monomatch 1.22 (1)
- classes vs off: 46 families; gm < 0.8 in 9, > 1.2 in 8, between in 29. By kind gm: MAX 0.85 (n=7), MIN 0.92 (n=43), SAT 1.03 (n=12). Faster: network_50_cstr 0.36 (1), stripboard 0.37 (1), pattern-set-mining-k2 0.48 (1), tpp 0.67 (2), league 0.70 (2), depot-placement 0.72 (1), stochastic-vrp 0.73 (2), filters 0.76 (2). Slower: java-auto-gen 1.64 (1), monomatch 1.51 (1), carpet-cutting 1.50 (1), monitor-placement-1id 1.46 (1), mspsp 1.37 (1), train 1.25 (1), smelt 1.25 (1), minimal-decision-sets 1.24 (1)
- rec+classes vs off: 46 families; gm < 0.8 in 10, > 1.2 in 6, between in 30. By kind gm: MAX 0.85 (n=7), MIN 0.89 (n=43), SAT 1.03 (n=12). Faster: network_50_cstr 0.36 (1), stripboard 0.37 (1), pattern-set-mining-k2 0.53 (1), filters 0.57 (2), league 0.62 (2), depot-placement 0.68 (1), maximum-dag 0.73 (1), tpp 0.74 (2). Slower: java-auto-gen 1.83 (1), monomatch 1.74 (1), smelt 1.66 (1), monitor-placement-1id 1.66 (1), carpet-cutting 1.50 (1), minimal-decision-sets 1.23 (1)
- probe vs off2: 50 families; gm < 0.8 in 7, > 1.2 in 10, between in 33. By kind gm: MAX 0.97 (n=9), MIN 1.02 (n=48), SAT 0.65 (n=12). Faster: wwtpp-real 0.00 (1), monitor-placement-1id 0.09 (1), network_50_cstr 0.45 (1), league 0.47 (2), pattern-set-mining-k2 0.53 (1), stable-goods 0.74 (1), p1f-pjs 0.79 (1). Slower: zephyrus 1.91 (3), train 1.54 (1), zephyrus-2016 1.50 (2), filters 1.42 (2), java-auto-gen 1.37 (1), carpet-cutting 1.34 (1), minimal-decision-sets 1.28 (1), l2p 1.26 (2)

### Learned clauses (all runs that learned, --no-proof): share of clauses the tiered policy keeps (LBD <= 6) and share of width >= 16

| arm | runs | learned (median) | LBD<=6 share: median | mean | width>=16 share: median | evicted/added (median) |
|---|---|---|---|---|---|---|
| bth | 385 | 35124 | 0.025 | 0.152 | 0.944 | 0.772 |
| cls | 385 | 35392 | 0.021 | 0.143 | 0.964 | 0.780 |
| off | 385 | 34834 | 0.025 | 0.139 | 0.963 | 0.777 |
| off2 | 385 | 36980 | 0.023 | 0.139 | 0.963 | 0.788 |
| prb | 379 | 36828 | 0.020 | 0.131 | 0.969 | 0.787 |
| rec | 385 | 32959 | 0.028 | 0.149 | 0.936 | 0.773 |

### Propagator runs per node by cost class (--no-proof, instances where both arms ran, class by family name; arity <= 2 instances are Cheap in the engine but are counted under their family here)

| arm vs base | n | Cheap runs/node ratio gm | Row | Learned_row | Global | all runs/node ratio gm | Global share of runs base -> arm (median) |
|---|---|---|---|---|---|---|---|
| off2 vs off (noise, other binary, hours later) | 391 | 1.014 (390) | 1.004 (378) | 1.038 (173) | 1.006 (179) | 1.011 | 0.004 -> 0.004 (188) |
| rec vs off | 391 | 0.975 (390) | 0.990 (378) | 0.962 (170) | 0.989 (179) | 0.983 | 0.004 -> 0.004 (188) |
| classes vs off | 391 | 1.328 (390) | 0.881 (378) | 0.346 (149) | 0.404 (153) | 1.080 | 0.004 -> 0.001 (188) |
| rec+classes vs off | 391 | 1.307 (390) | 0.871 (378) | 0.361 (150) | 0.395 (155) | 1.067 | 0.004 -> 0.001 (188) |
| probe vs off2 | 392 | 1.178 (390) | 1.236 (379) | 0.949 (164) | 1.148 (179) | 1.199 | 0.004 -> 0.005 (188) |

