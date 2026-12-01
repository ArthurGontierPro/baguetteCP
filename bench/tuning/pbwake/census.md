# D-0300: where the failed literals of `root` fall in its pass (81 instances, 17 of them solved by off in under 20 s)

Per instance: probes, failures, the probe index of the median and of the last failure, the longest run of probes without a failure before the last failure, the pass CPU, whether the budget ended it.

| instance | easy | probed | failed | median failure at | last failure at | longest dry run before it | cpu s | budget hit |
|---|---|---|---|---|---|---|---|---|
| 2011_costas-array_16 |  | 3808 | 13 | 1903 | 3535 | 271 | 1.48 |  |
| 2011_depot-placement_ts225_6 |  | 428 | 0 | - | - | - | 0.16 |  |
| 2011_pentominoes_07 |  | 800 | 0 | - | - | - | 10.27 | yes |
| 2011_prize-collecting_30-5-6-7 |  | 17289 | 1432 | 2419 | 14111 | 2895 | 1.24 |  |
| 2011_ship-schedule_4Ships | yes | 4397 | 725 | 1122 | 3908 | 491 | 1.59 | yes |
| 2011_ship-schedule_5ShipsMixed | yes | 4917 | 855 | 1232 | 4828 | 1572 | 1.57 | yes |
| 2011_solbat_sb_13_13_5_3 |  | 4598 | 66 | 3040 | 4532 | 2499 | 2.10 | yes |
| 2011_wwtpp-real_ex02840_2400_100 | yes | 854 | 20 | 844 | 854 | 561 | 0.03 |  |
| 2012_amaze2_2012-03-15 |  | 4723 | 6 | 3230 | 4012 | 1396 | 1.87 | yes |
| 2012_filters_ewf_1_1 |  | 1799 | 314 | 249 | 1111 | 80 | 0.82 |  |
| 2012_mspsp_hard_03 | yes | 1274 | 7 | 33 | 243 | 189 | 1.88 | yes |
| 2012_parity-learning_48_24_6.1 |  | 628 | 0 | - | - | - | 0.01 |  |
| 2012_ship-schedule_8ShipsUnconst | yes | 4703 | 935 | 1528 | 4451 | 491 | 1.73 | yes |
| 2013_cargo_challenge07_1s_133 | yes | 9007 | 644 | 4552 | 9005 | 437 | 1.81 | yes |
| 2013_cargo_challenge10_15966f_2060 |  | 11706 | 856 | 6476 | 11704 | 1027 | 2.05 | yes |
| 2013_ghoulomb_4-9-10 |  | 96 | 16 | 23 | 74 | 11 | 0.00 |  |
| 2013_l2p_l2p2 |  | 16378 | 190 | 6833 | 8312 | 4491 | 1.22 |  |
| 2013_league_model15-4-3 | yes | 2306 | 15 | 433 | 1338 | 452 | 0.08 |  |
| 2013_nonogram_dom_10 |  | 13048 | 4 | 6290 | 6516 | 5173 | 1.16 |  |
| 2013_pentominoes-int_04 |  | 51 | 1 | 44 | 44 | 43 | 10.88 | yes |
| 2013_rubik_6-cube |  | 6126 | 160 | 1407 | 3000 | 161 | 1.42 | yes |
| 2014_jp-encoding_data1000 |  | 32528 | 3595 | 26887 | 31449 | 2685 | 7.83 | yes |
| 2014_jp-encoding_data400 |  | 34715 | 3833 | 19203 | 29312 | 2217 | 6.53 | yes |
| 2014_rectangle-packing_rpp22_false | yes | 1618 | 14 | 58 | 165 | 96 | 3.02 | yes |
| 2015_p1f_12 |  | 15008 | 569 | 3377 | 7277 | 111 | 0.73 |  |
| 2015_p1f_15 |  | 32498 | 1208 | 7473 | 15893 | 147 | 1.97 |  |
| 2016_elitserien_handball20 |  | 4844 | 36 | 1050 | 4634 | 1902 | 6.46 | yes |
| 2016_filters_ewf_1_2 |  | 2055 | 314 | 265 | 1213 | 84 | 0.83 |  |
| 2016_java-auto-gen_binpack_11 |  | 12129 | 11 | 1093 | 11331 | 5543 | 1.72 | yes |
| 2016_maximum-dag_25_06 |  | 480 | 0 | - | - | - | 0.01 |  |
| 2016_oocsp_racks_oocsp_racks_030_e6_cc | yes | 512 | 126 | 182 | 504 | 36 | 3.13 | yes |
| 2016_prize-collecting_32-4-8-2 |  | 22709 | 1682 | 2774 | 15915 | 2473 | 1.69 |  |
| 2016_prize-collecting_32-4-8-5 |  | 22709 | 1682 | 2774 | 15915 | 2473 | 1.71 |  |
| 2016_zephyrus_12__8__6__3 | yes | 5224 | 20 | 488 | 670 | 386 | 0.41 |  |
| 2017_jp-encoding_data1400 |  | 24775 | 545 | 18717 | 24717 | 3491 | 10.13 | yes |
| 2017_ma-path-finding_ins_g16_p10_a20 |  | 8910 | 4374 | 4464 | 8908 | 7 | 3.26 | yes |
| 2017_ma-path-finding_ins_g24_p10_a05 |  | 5274 | 2612 | 2638 | 5274 | 7 | 2.69 | yes |
| 2017_mario_mario_medium_1 |  | 11265 | 84 | 4029 | 7825 | 570 | 6.08 | yes |
| 2017_rcpsp-wet_j30_1_3-wet |  | 1059 | 41 | 149 | 373 | 62 | 0.13 |  |
| 2017_routing-flexible_routing_GCM_0006 |  | 1252 | 45 | 317 | 1238 | 252 | 1.84 | yes |
| 2017_steelmillslab_bench_13_0 |  | 11 | 5 | 5 | 9 | 1 | 3.36 | yes |
| 2018_cargo_challenge25 | yes | 6597 | 571 | 2583 | 6595 | 365 | 1.57 | yes |
| 2018_seat-moving_sm-20-20-00 |  | 2362 | 240 | 958 | 2351 | 54 | 1.77 | yes |
| 2018_train_instance.16 |  | 1695 | 7 | 190 | 211 | 145 | 3.23 | yes |
| 2019_fox-geese-corn_foxgeesecorn_54 |  | 827 | 17 | 181 | 397 | 156 | 0.03 |  |
| 2019_rotating-workforce_Example1242 | yes | 9362 | 0 | - | - | - | 10.02 | yes |
| 2019_stack-cuttingstock_d14 |  | 7608 | 63 | 1452 | 3407 | 1894 | 0.79 |  |
| 2020_cable_tree_wiring_A073 |  | 54 | 1 | 53 | 53 | 52 | 4.89 | yes |
| 2020_gbac_UD9-gbac |  | 141 | 2 | 114 | 114 | 79 | 1.54 | yes |
| 2020_p1f-pjs_10 |  | 7798 | 303 | 1701 | 3743 | 87 | 0.30 |  |
| 2020_pillars-and-planks_p-d2 |  | 7886 | 31 | 3245 | 3960 | 1449 | 0.39 |  |
| 2020_soccer-computational_xIGData_24_24_16_1 |  | 11601 | 92 | 6195 | 10743 | 1281 | 1.59 | yes |
| 2020_stable-goods_s-d19 |  | 7200 | 2044 | 3978 | 7198 | 105 | 5.68 | yes |
| 2020_stable-goods_s-d6 |  | 18732 | 428 | 2509 | 16913 | 2611 | 2.91 | yes |
| 2020_stable-goods_s-d8 |  | 11615 | 944 | 2288 | 11591 | 287 | 4.03 | yes |
| 2021_ATSP_instance10_0p25 |  | 1721 | 1 | 1 | 1 | 0 | 2.18 | yes |
| 2021_MZNC_connect_connect__0018 |  | 339 | 26 | 110 | 320 | 79 | 4.03 | yes |
| 2021_opt-cryptoanalysis_r4 |  | 17156 | 1 | 769 | 769 | 768 | 1.46 |  |
| 2021_p1f-pjs_22 |  | 58745 | 4239 | 27645 | 57347 | 231 | 7.36 | yes |
| 2021_pentominoes-zayenz_size_10_tiles_10_seed_17_strategy_target |  | 672 | 0 | - | - | - | 10.23 | yes |
| 2021_perfect_square_195 |  | 2400 | 0 | - | - | - | 0.11 |  |
| 2021_vrp-submission_toy_D_2v_4l_w_reload |  | 2878 | 20 | 769 | 1130 | 310 | 0.30 |  |
| 2022_ma-path-finding_ins_g16_p10_a30 |  | 8961 | 4394 | 4484 | 8960 | 7 | 3.87 | yes |
| 2022_rotating-workforce-scheduling_rws-instance-e-100-s-2 |  | 4258 | 0 | - | - | - | 3.17 | yes |
| 2023_evm-super-compilation_isolated_block_6_0_input |  | 10762 | 236 | 3709 | 7266 | 355 | 2.99 | yes |
| 2023_kidney-exchange_3_20_0.30_4 |  | 2108 | 1 | 1021 | 1021 | 1020 | 0.34 |  |
| 2023_mrcpsp_j30_41_8 |  | 840 | 0 | - | - | - | 3.52 | yes |
| 2023_sudoku_fixed_sudoku_p20 |  | 3307 | 69 | 499 | 2262 | 471 | 4.96 |  |
| 2024_monitor-placement-1id_igp_weight_based_rocketfuel_rf1755_real_hard | yes | 7047 | 4 | 113 | 3414 | 3300 | 0.21 |  |
| 2024_network_50_cstr_MODEL2204190004 | yes | 25304 | 1920 | 4150 | 23048 | 4361 | 10.00 | yes |
| 2024_network_50_cstr_toy_network_1000_m |  | 23988 | 0 | - | - | - | 4.22 |  |
| 2024_portal_small_3 |  | 28546 | 246 | 6426 | 25325 | 4371 | 3.82 | yes |
| 2024_word-equations_word_equations_02_track_8-int | yes | 732 | 221 | 352 | 724 | 105 | 3.68 | yes |
| 2025_atsp_instance11_0p25 |  | 3852 | 2 | 3 | 3 | 1 | 2.08 | yes |
| 2025_mondoku_12-12-8 |  | 16935 | 327 | 7208 | 16703 | 2121 | 1.68 | yes |
| 2025_mondoku_14-14-8 |  | 10451 | 315 | 9763 | 10089 | 1849 | 1.93 | yes |
| 2025_products-and-shelves_ps-25-01 |  | 3723 | 442 | 502 | 1164 | 5 | 1.85 | yes |
| 2025_products-and-shelves_ps-50-09 |  | 1572 | 647 | 648 | 1570 | 3 | 3.18 | yes |
| 2025_stripboard_stripboard_w20_h15_l7_c6_n24 | yes | 5717 | 113 | 4593 | 5641 | 3339 | 2.77 | yes |
| 2026_community-detection-2021_rnd_n100_e5000_s100_d70_c4_p90 |  | 4458 | 73 | 494 | 4446 | 1057 | 4.70 | yes |
| 2026_sdn-chain_d26n600-5 | yes | 7144 | 0 | - | - | - | 2.71 | yes |

A yield stop of K: the share of the probes made and of the failures kept, median [q1, q3] over the instances with at least one failure (all / easy), and the instances that keep every failure.

| K | probes made, all | failures kept, all | keep all failures | probes made, easy | failures kept, easy | probes made, instances with no failure |
|---|---|---|---|---|---|---|
| 25 | 0.009 [0.003, 0.164] | 0.001 [0.000, 0.321] | 9 of 70 | 0.016 [0.004, 0.164] | 0.000 [0.000, 0.626] | 0.030 [0.003, 0.040] |
| 50 | 0.021 [0.006, 0.273] | 0.052 [0.000, 0.790] | 11 of 70 | 0.073 [0.011, 0.344] | 0.626 [0.000, 0.859] | 0.060 [0.007, 0.080] |
| 100 | 0.088 [0.018, 0.562] | 0.453 [0.006, 1.000] | 20 of 70 | 0.270 [0.034, 0.562] | 0.745 [0.267, 0.859] | 0.119 [0.014, 0.159] |
| 200 | 0.311 [0.041, 0.734] | 0.832 [0.030, 1.000] | 28 of 70 | 0.486 [0.226, 0.734] | 0.750 [0.621, 1.000] | 0.238 [0.028, 0.318] |
| 300 | 0.474 [0.069, 0.981] | 0.963 [0.150, 1.000] | 32 of 70 | 0.509 [0.287, 0.755] | 0.750 [0.621, 1.000] | 0.357 [0.042, 0.478] |
| 500 | 0.555 [0.140, 1.000] | 1.000 [0.400, 1.000] | 41 of 70 | 0.797 [0.330, 1.000] | 1.000 [0.750, 1.000] | 0.595 [0.070, 0.796] |
| 1000 | 0.754 [0.344, 1.000] | 1.000 [0.749, 1.000] | 44 of 70 | 1.000 [0.350, 1.000] | 1.000 [0.851, 1.000] | 1.000 [0.140, 1.000] |
| 2000 | 1.000 [0.620, 1.000] | 1.000 [1.000, 1.000] | 54 of 70 | 1.000 [0.519, 1.000] | 1.000 [1.000, 1.000] | 1.000 [0.280, 1.000] |
