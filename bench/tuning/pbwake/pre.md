# D-0300: learned PB row wakes, 3 000 nodes (instructions per node: --no-proof, release binaries)

| instance | arm | nodes | instr/node (M) | vs ball | learned_pb runs/node | .pbp md5 | same .pbp as | stdout same as ball |
|---|---|---|---|---|---|---|---|---|
| 2013_ghoulomb_4-9-10 | ball | 3001 | 10.830 | 1.000 | 257.1 | 2ef2cb31 | - | - |
| 2013_ghoulomb_4-9-10 | bnew | 3001 | 22.208 | 2.051 | 218.5 | 8012ad5e | - | no |
| 2013_ghoulomb_4-9-10 | all | 3001 | 10.830 | 1.000 | 257.1 | 2ef2cb31 | yes | yes |
| 2013_ghoulomb_4-9-10 | new | 3001 | 10.791 | 0.996 | 218.5 | 8012ad5e | yes | no |
| 2013_ghoulomb_4-9-10 | slack | 3001 | 7.448 | 0.688 | 100.9 | b2ca848f | - | no |
| 2016_nfc_18_3_5 | ball | 3001 | 2.956 | 1.000 | 890.5 | 6cc5aec7 | - | - |
| 2016_nfc_18_3_5 | bnew | 3001 | 6.978 | 2.361 | 221.7 | 46fdc98d | - | no |
| 2016_nfc_18_3_5 | all | 3001 | 2.956 | 1.000 | 890.5 | 6cc5aec7 | yes | yes |
| 2016_nfc_18_3_5 | new | 3001 | 5.513 | 1.865 | 221.7 | 46fdc98d | yes | no |
| 2016_nfc_18_3_5 | slack | 3001 | 5.046 | 1.707 | 28.7 | 3cdc0c4b | - | no |
| 2017_city-position_city-7-04 | ball | 3001 | 2.458 | 1.000 | 388.9 | abe92f13 | - | - |
| 2017_city-position_city-7-04 | bnew | 3001 | 2.341 | 0.953 | 14.0 | a9e71079 | - | yes |
| 2017_city-position_city-7-04 | all | 3001 | 2.459 | 1.000 | 388.9 | abe92f13 | yes | yes |
| 2017_city-position_city-7-04 | new | 3001 | 2.366 | 0.963 | 14.0 | a9e71079 | yes | yes |
| 2017_city-position_city-7-04 | slack | 3001 | 2.358 | 0.959 | 6.3 | a9e71079 | - | yes |
| 2017_rcpsp-wet_j60_28_3-wet | ball | 3001 | 38.677 | 1.000 | 331.5 | 1765df49 | - | - |
| 2017_rcpsp-wet_j60_28_3-wet | bnew | 3001 | 51.030 | 1.319 | 87.9 | 4d0d52b3 | - | no |
| 2017_rcpsp-wet_j60_28_3-wet | all | 3001 | 38.678 | 1.000 | 331.5 | 1765df49 | yes | yes |
| 2017_rcpsp-wet_j60_28_3-wet | new | 3001 | 38.584 | 0.998 | 87.9 | 4d0d52b3 | yes | no |
| 2017_rcpsp-wet_j60_28_3-wet | slack | 3001 | 25.386 | 0.656 | 17.5 | 18d5b32b | - | no |
| 2019_multi-knapsack_mknap2-1 | ball | 3001 | 4.513 | 1.000 | 352.5 | 944b7a06 | - | - |
| 2019_multi-knapsack_mknap2-1 | bnew | 3001 | 8.358 | 1.852 | 200.4 | de82f97f | - | yes |
| 2019_multi-knapsack_mknap2-1 | all | 3001 | 4.514 | 1.000 | 352.5 | 944b7a06 | yes | yes |
| 2019_multi-knapsack_mknap2-1 | new | 3001 | 4.925 | 1.091 | 200.4 | de82f97f | yes | yes |
| 2019_multi-knapsack_mknap2-1 | slack | 3001 | 4.463 | 0.989 | 80.2 | 3910f90a | - | yes |
| 2019_triangular_n17 | ball | 3001 | 7.531 | 1.000 | 558.5 | 8908f091 | - | - |
| 2019_triangular_n17 | bnew | 3001 | 12.581 | 1.671 | 329.6 | 69135029 | - | yes |
| 2019_triangular_n17 | all | 3001 | 7.532 | 1.000 | 558.5 | 8908f091 | yes | yes |
| 2019_triangular_n17 | new | 3001 | 6.335 | 0.841 | 329.6 | 69135029 | yes | yes |
| 2019_triangular_n17 | slack | 3001 | 4.310 | 0.572 | 76.0 | 0e52d754 | - | yes |
| 2022_diameterc-mst_c_v15_a105_d6 | ball | 3001 | 8.115 | 1.000 | 611.1 | 194f4b76 | - | - |
| 2022_diameterc-mst_c_v15_a105_d6 | bnew | 3001 | 15.480 | 1.908 | 458.5 | 0035d551 | - | no |
| 2022_diameterc-mst_c_v15_a105_d6 | all | 3001 | 8.116 | 1.000 | 611.1 | 194f4b76 | yes | yes |
| 2022_diameterc-mst_c_v15_a105_d6 | new | 3001 | 8.733 | 1.076 | 458.5 | 0035d551 | yes | no |
| 2022_diameterc-mst_c_v15_a105_d6 | slack | 3001 | 5.336 | 0.658 | 13.8 | b7a557eb | - | no |
| 2022_nfc_30_5_12 | ball | 3001 | 6.592 | 1.000 | 1589.1 | 14492dd2 | - | - |
| 2022_nfc_30_5_12 | bnew | 3001 | 6.558 | 0.995 | 135.5 | 00c2c356 | - | yes |
| 2022_nfc_30_5_12 | all | 3001 | 6.593 | 1.000 | 1589.1 | 14492dd2 | yes | yes |
| 2022_nfc_30_5_12 | new | 3001 | 5.225 | 0.793 | 135.5 | 00c2c356 | yes | yes |
| 2022_nfc_30_5_12 | slack | 3001 | 5.195 | 0.788 | 31.4 | 3343fb4e | - | yes |
| 2024_hoist-benchmark_PU_2_8_4 | ball | 3001 | 2.549 | 1.000 | 41.5 | 7e46b860 | - | - |
| 2024_hoist-benchmark_PU_2_8_4 | bnew | 3001 | 2.548 | 0.999 | 12.7 | 60ae71d0 | - | yes |
| 2024_hoist-benchmark_PU_2_8_4 | all | 3001 | 2.550 | 1.000 | 41.5 | 7e46b860 | yes | yes |
| 2024_hoist-benchmark_PU_2_8_4 | new | 3001 | 2.548 | 1.000 | 12.7 | 60ae71d0 | yes | yes |
| 2024_hoist-benchmark_PU_2_8_4 | slack | 3001 | 2.542 | 0.997 | 8.9 | 3af8b543 | - | yes |
| 2024_triangular_n14 | ball | 3001 | 5.428 | 1.000 | 565.7 | 8d99f8c5 | - | - |
| 2024_triangular_n14 | bnew | 3001 | 9.159 | 1.687 | 346.2 | c782e62c | - | yes |
| 2024_triangular_n14 | all | 3001 | 5.429 | 1.000 | 565.7 | 8d99f8c5 | yes | yes |
| 2024_triangular_n14 | new | 3001 | 4.905 | 0.904 | 346.2 | c782e62c | yes | yes |
| 2024_triangular_n14 | slack | 3001 | 3.557 | 0.655 | 91.3 | ae932fa7 | - | yes |

Geometric mean of instructions per node against ball:

- bnew: 1.507 (n=10, min 0.953, max 2.361)
- all: 1.000 (n=10, min 1.000, max 1.000)
- new: 1.024 (n=10, min 0.793, max 1.865)
- slack: 0.822 (n=10, min 0.572, max 1.707)
