# D-0292 rec campaign

960 runs read of 960; proofs written 1264.72 GB (deleted after their check)

veripb: 186 VERIFIED, 0 REJECTED, 9 unchecked (timeout or error): 2021_pentominoes-zayenz_size_10_tiles_10_seed_17_strategy_target.drecP 2013_pentominoes-int_04.drecP 2013_pentominoes-int_04.coffP 2013_pentominoes-int_04.coffbP 2011_pentominoes_07.doffbP 2011_pentominoes_07.coffP 2011_pentominoes_07.coffbP 2011_pentominoes_07.crecP 2019_rotating-workforce_Example1242.coffbP

answers disagreeing across arms: none

## default search

| mode | arm | complete (verified) | both / only off / only arm | time ratio gm [95 %] (n) | instr ratio gm [95 %] | unfinished opt: arm better / off better / equal |
|---|---|---|---|---|---|---|
| N | offb | 40 (off 39) | 39 / 0 / 1 | 1.029 [1.006, 1.056] (39) | 1.000 [1.000, 1.000] | 1 / 2 / 33 |
| N | rec | 44 (off 39) | 35 / 4 / 9 | 0.939 [0.603, 1.498] (35) | 0.912 [0.596, 1.442] | 8 / 15 / 7 |
| P | offb | 28 (off 30) | 28 / 2 / 0 | 0.964 [0.929, 1.000] (28) | 1.000 [1.000, 1.000] | 3 / 1 / 38 |
| P | rec | 31 (off 30) | 26 / 4 / 5 | 0.883 [0.619, 1.272] (26) | 0.879 [0.623, 1.258] | 13 / 13 / 12 |

Rule: N answers ok, time no; P answers ok, time no -> does not pass

## --cdcl

| mode | arm | complete (verified) | both / only off / only arm | time ratio gm [95 %] (n) | instr ratio gm [95 %] | unfinished opt: arm better / off better / equal |
|---|---|---|---|---|---|---|
| N | offb | 44 (off 44) | 44 / 0 / 0 | 1.015 [0.976, 1.058] (44) | 1.000 [1.000, 1.000] | 1 / 1 / 32 |
| N | rec | 45 (off 44) | 39 / 5 / 6 | 0.950 [0.746, 1.227] (39) | 0.948 [0.748, 1.227] | 8 / 11 / 9 |
| P | offb | 32 (off 32) | 32 / 0 / 0 | 1.011 [0.969, 1.057] (32) | 1.000 [1.000, 1.000] | 1 / 2 / 37 |
| P | rec | 33 (off 32) | 28 / 4 / 5 | 0.892 [0.716, 1.130] (28) | 0.879 [0.721, 1.091] | 14 / 11 / 11 |

Rule: N answers ok, time no; P answers ok, time no -> does not pass

## LBD and asserting level, the same conflicts with and without `rec` (rec arms, no proof)

| search | instances | LBD <= 2 raw / rec | LBD <= 6 raw / rec | mean LBD raw / rec | clauses whose asserting level moved | levels dropped per moved clause |
|---|---|---|---|---|---|---|
| d | 78 | 1.1 % / 1.4 % | 13.2 % / 15.0 % | 12.14 / 11.90 (16 = 16+) | 1.44 % | 4.29 |
| c | 78 | 1.6 % / 2.0 % | 18.5 % / 21.0 % | 11.57 / 11.30 (16 = 16+) | 0.65 % | 1.35 |

Pooled histograms (LBD 0..16+), rec arms, no proof:

- d raw: 0,4244,22487,43489,63448,87222,112180,128418,145663,159357,144208,131152,104937,108633,89168,82563,1099421
- d rec: 0,12524,22004,50659,71688,100234,122890,140477,150902,161495,143260,120047,98150,103857,84937,81818,1061648
- c raw: 0,2621,33681,53936,85949,114960,135286,146256,137327,126424,111023,104156,94807,85624,80939,76629,915218
- c rec: 0,13355,33391,70171,103398,124283,138861,142152,136874,124497,110260,101099,89909,83601,76127,73592,883266

## Backjump (cdcl-stats, no proof; per run: levels skipped below d-1 / resumes; under d the skip is the decision closure's)

| arm | runs | mean jump (pooled) | mean jump, median per instance | share of resumes that skip a level | paired instances: rec jumps further / shorter / same (mean per instance) |
|---|---|---|---|---|---|
| coff | 78 | 1.263 | 0.988 | 20.3 % | - |
| coffb | 78 | 1.253 | 0.976 | 20.3 % | 13 / 7 / 58 |
| crec | 78 | 1.431 | 1.064 | 19.5 % | 47 / 27 / 4 |
| doff | 78 | 0.259 | 0.117 | 5.8 % | - |
| doffb | 78 | 0.252 | 0.117 | 5.6 % | 13 / 12 / 53 |
| drec | 78 | 0.254 | 0.110 | 4.8 % | 35 / 40 / 3 |

