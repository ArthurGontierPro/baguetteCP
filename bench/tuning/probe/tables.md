# D-0286: the probe campaign

runs done: 810 of 810.

REJECTED proofs: none. VERIFIED: 139, check timed out or failed: 5.

## --no-proof

| arm | complete | verified | probe CPU s | share of the run in the pass | failed literals | probed | budget hit | cap s | abandoned (where) | stopped in the pass |
|---|---|---|---|---|---|---|---|---|---|---|
| off | 41 | - | - | - | - | - | 0 | - | 0 (-) | 0 |
| offb | 43 | - | - | - | - | - | 0 | - | 0 (-) | 0 |
| rootm | 42 | - | 2.06 [1.16, 3.63] | 0.016 [0.006, 0.076] | 69 [6, 569] | 4844 [1618, 11601] | 52 | - | 0 (-) | 0 |
| root | 42 | - | 1.95 [1.12, 3.71] | 0.016 [0.006, 0.071] | 69 [5, 569] | 4844 [1618, 11601] | 52 | 10.0 [10.0, 10.0] | 40 (propagation 40) | 0 |
| deg | 42 | - | 2.05 [1.15, 3.01] | 0.011 [0.007, 0.052] | 46 [5, 266] | 2823 [864, 7788] | 56 | 3.0 [3.0, 3.0] | 49 (propagation 49) | 0 |

Both arms complete:

| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm | complete +/- |
|---|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 41 | 41 | 1.005 | [0.965, 1.052] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 | +2/-0 |
| root (main) vs off | 38 | 11 | 1.103 | [0.721, 1.638] | 1.093 | [0.726, 1.595] | 0.623 | [0.330, 1.035] | 1.756 | +4/-3 |
| root (fixed) vs off | 38 | 11 | 1.088 | [0.715, 1.603] | 1.086 | [0.719, 1.581] | 0.623 | [0.330, 1.035] | 1.744 | +4/-3 |
| degree vs off | 40 | 9 | 1.139 | [0.705, 1.793] | 1.132 | [0.712, 1.771] | 0.730 | [0.376, 1.265] | 1.550 | +2/-1 |
| degree vs off-b | 40 | 9 | 1.123 | [0.699, 1.776] | 1.132 | [0.712, 1.771] | 0.730 | [0.376, 1.265] | 1.550 | +2/-3 |
| root (fixed) vs root (main) | 42 | 42 | 0.979 | [0.947, 1.011] | 0.994 | [0.986, 1.000] | 1.000 | [1.000, 1.000] | 0.994 | +0/-0 |
| degree vs root (main) | 40 | 24 | 1.036 | [0.842, 1.332] | 1.031 | [0.851, 1.300] | 1.136 | [0.884, 1.596] | 0.908 | +2/-2 |

Neither arm complete:

| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |
|---|---|---|---|---|---|
| off-b vs off (NOISE) | 38 | 0.985 | [0.959, 1.003] | 1.005 | 0/1/28 |
| root (main) vs off | 36 | 1.071 | [1.020, 1.142] | 0.946 | 5/12/10 |
| root (fixed) vs off | 36 | 1.064 | [1.013, 1.132] | 0.945 | 5/11/11 |
| degree vs off | 38 | 1.014 | [0.981, 1.047] | 0.985 | 7/9/12 |
| degree vs off-b | 36 | 1.027 | [0.996, 1.060] | 0.987 | 6/9/12 |
| root (fixed) vs root (main) | 39 | 0.993 | [0.983, 1.002] | 0.997 | 2/0/24 |
| degree vs root (main) | 37 | 0.950 | [0.893, 0.995] | 1.037 | 7/4/15 |

Solved by off in under 20 s and by the arm (the easy instances, where D-0283 found the pass costing most of the run): instructions gm

- rootm: n=17, gm 1.685 [0.719, 3.194]
- root: n=17, gm 1.661 [0.704, 3.149]
- deg: n=17, gm 2.068 [0.811, 4.653]

Per instance (probe arms): failed literals and CPU of the pass, status and instructions against off

| instance | family | off status, wall | rootm failed, cpu, status, instr | root failed, cpu, status, instr | deg failed, cpu, status, instr |
|---|---|---|---|---|---|
| 2025_products-and-shelves_ps-25-01 | products-and-shelves | SAT, 300.2 | 442, 2.4 s, SAT, 0.94 | 442, 1.9 s, SAT, 0.98 | 442, 2.1 s, SAT, 0.99 |
| 2025_atsp_instance11_0p25 | atsp | SAT, 300.2 | 2, 1.8 s, OPT, 0.69 | 2, 2.0 s, OPT, 0.69 | 52, 2.0 s, SAT, 1.01 |
| 2023_sudoku_fixed_sudoku_p20 | sudoku_fixed | SAT, 251.1 | 69, 5.0 s, UNKNOWN, 1.13 | 69, 5.5 s, UNKNOWN, 1.09 | 72, 3.0 s, SAT, 0.70 |
| 2023_kidney-exchange_3_20_0.30_4 | kidney-exchange | SAT, 300.1 | 1, 0.3 s, SAT, 1.05 | 1, 0.3 s, SAT, 1.08 | 1, 0.4 s, SAT, 1.04 |
| 2023_evm-super-compilation_isolated_block_6_0_input | evm-super-compilation | SAT, 300.1 | 236, 2.9 s, UNKNOWN, 1.04 | 236, 3.0 s, UNKNOWN, 1.04 | 251, 3.0 s, UNKNOWN, 1.16 |
| 2021_perfect_square_195 | perfect_square | UNKNOWN, 300.1 | 0, 0.1 s, UNKNOWN, 1.00 | 0, 0.1 s, UNKNOWN, 1.05 | 0, 0.1 s, UNKNOWN, 1.02 |
| 2021_pentominoes-zayenz_size_10_tiles_10_seed_17_strategy_target | pentominoes-zayenz | UNKNOWN, 300.2 | 0, 10.2 s, UNKNOWN, 0.93 | 0, 10.2 s, UNKNOWN, 0.92 | 0, 3.2 s, UNKNOWN, 0.95 |
| 2019_fox-geese-corn_foxgeesecorn_54 | fox-geese-corn | SAT, 300.1 | 17, 0.0 s, SAT, 1.19 | 17, 0.0 s, SAT, 0.99 | 17, 0.0 s, SAT, 1.05 |
| 2018_seat-moving_sm-20-20-00 | seat-moving | SAT, 300.2 | 240, 1.7 s, OPT, 0.37 | 240, 1.8 s, OPT, 0.37 | 454, 1.8 s, OPT, 0.19 |
| 2017_steelmillslab_bench_13_0 | steelmillslab | OPT, 79.9 | 6, 3.6 s, OPT, 1.03 | 5, 3.5 s, OPT, 1.02 | 5, 2.5 s, OPT, 1.02 |
| 2017_mario_mario_medium_1 | mario | SAT, 300.1 | 84, 8.0 s, OPT, 0.49 | 84, 6.4 s, OPT, 0.49 | 84, 3.0 s, OPT, 0.47 |
| 2017_ma-path-finding_ins_g16_p10_a20 | ma-path-finding | SAT, 300.8 | 4375, 3.5 s, SAT, 1.01 | 4374, 3.2 s, SAT, 1.08 | 27, 4.5 s, SAT, 0.96 |
| 2016_maximum-dag_25_06 | maximum-dag | OPT, 121.2 | 0, 0.0 s, OPT, 1.00 | 0, 0.0 s, OPT, 1.00 | 0, 0.0 s, OPT, 1.00 |
| 2016_elitserien_handball20 | elitserien | OPT, 238.7 | 36, 6.6 s, SAT, 1.73 | 36, 7.3 s, SAT, 1.68 | 29, 3.0 s, SAT, 1.61 |
| 2015_p1f_15 | p1f | UNKNOWN, 300.1 | 1208, 2.0 s, UNSAT, 1.00 | 1208, 2.0 s, UNSAT, 1.00 | 1133, 3.0 s, UNKNOWN, 0.96 |
| 2013_pentominoes-int_04 | pentominoes-int | SAT, 193.8 | 1, 10.9 s, UNKNOWN, 1.51 | 1, 11.0 s, UNKNOWN, 1.52 | 0, 3.8 s, SAT, 1.02 |
| 2013_l2p_l2p2 | l2p | SAT, 300.2 | 190, 1.2 s, SAT, 0.95 | 190, 1.1 s, SAT, 1.06 | 190, 1.2 s, SAT, 1.06 |
| 2013_ghoulomb_4-9-10 | ghoulomb | SAT, 300.1 | 16, 0.0 s, SAT, 1.02 | 16, 0.0 s, SAT, 0.99 | 15, 0.0 s, SAT, 1.01 |
| 2012_filters_ewf_1_1 | filters | OPT, 191.1 | 314, 0.8 s, OPT, 0.96 | 314, 0.8 s, OPT, 0.96 | 314, 0.8 s, OPT, 0.96 |
| 2011_pentominoes_07 | pentominoes | SAT, 188.4 | 0, 10.3 s, SAT, 1.06 | 0, 10.3 s, SAT, 1.06 | 0, 3.3 s, SAT, 1.02 |
| 2011_depot-placement_ts225_6 | depot-placement | SAT, 300.7 | 0, 0.2 s, SAT, 1.01 | 0, 0.2 s, SAT, 1.02 | 0, 0.2 s, SAT, 1.00 |
| 2011_costas-array_16 | costas-array | SAT, 85.9 | 13, 1.4 s, SAT, 2.26 | 13, 1.5 s, SAT, 2.26 | 13, 1.5 s, SAT, 2.26 |
| 2011_wwtpp-real_ex02840_2400_100 | wwtpp-real | UNSAT, 6.2 | 20, 0.0 s, UNSAT, 0.01 | 20, 0.0 s, UNSAT, 0.01 | 14, 0.0 s, UNSAT, 0.01 |
| 2019_rotating-workforce_Example1242 | rotating-workforce | SAT, 4.9 | 0, 10.0 s, SAT, 3.73 | 0, 10.0 s, SAT, 3.74 | 121, 3.0 s, SAT, 35.19 |
| 2011_solbat_sb_13_13_5_3 | solbat | SAT, 195.1 | 66, 2.1 s, SAT, 0.96 | 66, 2.2 s, SAT, 0.96 | 266, 2.4 s, SAT, 0.25 |
| 2026_sdn-chain_d26n600-5 | sdn-chain | OPT, 8.6 | 0, 2.3 s, OPT, 1.25 | 0, 2.6 s, OPT, 1.25 | 104, 2.3 s, OPT, 0.90 |
| 2025_stripboard_stripboard_w20_h15_l7_c6_n24 | stripboard | OPT, 8.2 | 113, 2.7 s, OPT, 15.39 | 113, 2.9 s, OPT, 15.40 | 111, 2.8 s, OPT, 11.30 |
| 2016_oocsp_racks_oocsp_racks_030_e6_cc | oocsp_racks | SAT, 2.7 | 126, 3.2 s, SAT, 1.26 | 126, 2.9 s, SAT, 1.26 | 35, 2.8 s, SAT, 25.91 |
| 2013_nonogram_dom_10 | nonogram | SAT, 201.6 | 4, 1.1 s, SAT, 0.10 | 4, 1.1 s, SAT, 0.10 | 4, 1.1 s, SAT, 0.10 |
| 2020_soccer-computational_xIGData_24_24_16_1 | soccer-computational | SAT, 57.1 | 92, 1.5 s, SAT, 0.25 | 92, 1.6 s, SAT, 0.25 | 92, 1.6 s, SAT, 0.25 |
| 2013_rubik_6-cube | rubik | SAT, 61.5 | 160, 1.0 s, SAT, 0.14 | 160, 1.1 s, SAT, 0.14 | 137, 1.0 s, SAT, 0.15 |
| 2018_cargo_challenge25 | cargo | OPT, 0.6 | 572, 1.7 s, OPT, 6.31 | 571, 1.5 s, OPT, 5.74 | 46, 1.6 s, OPT, 5.08 |
| 2021_ATSP_instance10_0p25 | ATSP | OPT, 30.5 | 1, 2.1 s, OPT, 1.50 | 1, 2.1 s, OPT, 1.50 | 72, 2.1 s, OPT, 0.57 |
| 2024_monitor-placement-1id_igp_weight_based_rocketfuel_rf1755_real_hard | monitor-placement-1id | OPT, 1.8 | 4, 0.2 s, OPT, 4.14 | 4, 0.2 s, OPT, 4.14 | 4, 0.2 s, OPT, 4.14 |
| 2017_rcpsp-wet_j30_1_3-wet | rcpsp-wet | OPT, 50.0 | 41, 0.1 s, OPT, 0.72 | 41, 0.1 s, OPT, 0.72 | 37, 0.1 s, OPT, 0.72 |
| 2011_ship-schedule_4Ships | ship-schedule | OPT, 0.5 | 725, 1.5 s, OPT, 4.86 | 725, 1.6 s, OPT, 4.86 | 499, 1.6 s, OPT, 4.83 |
| 2016_zephyrus_12__8__6__3 | zephyrus | OPT, 1.1 | 20, 0.4 s, OPT, 0.48 | 20, 0.4 s, OPT, 0.48 | 70, 0.4 s, OPT, 0.50 |
| 2013_league_model15-4-3 | league | OPT, 1.2 | 15, 0.1 s, OPT, 0.49 | 15, 0.1 s, OPT, 0.49 | 10, 0.1 s, OPT, 0.49 |
| 2024_word-equations_word_equations_02_track_8-int | word-equations | OPT, 1.6 | 221, 3.3 s, OPT, 2.48 | 221, 2.9 s, OPT, 2.48 | 60, 3.0 s, OPT, 2.33 |
| 2021_opt-cryptoanalysis_r4 | opt-cryptoanalysis | OPT, 114.3 | 1, 1.5 s, OPT, 1.02 | 1, 1.4 s, OPT, 1.02 | 1, 1.5 s, OPT, 1.02 |
| 2024_network_50_cstr_MODEL2204190004 | network_50_cstr | OPT, 4.3 | 1920, 10.0 s, OPT, 3.05 | 1920, 10.0 s, OPT, 2.94 | 1213, 3.0 s, OPT, 1.28 |
| 2014_rectangle-packing_rpp22_false | rectangle-packing | SAT, 1.9 | 14, 3.4 s, SAT, 2.40 | 14, 3.3 s, SAT, 2.39 | 3, 2.6 s, SAT, 2.41 |
| 2025_mondoku_12-12-8 | mondoku | OPT, 127.2 | 327, 2.1 s, OPT, 1.11 | 327, 1.7 s, OPT, 1.11 | 327, 2.1 s, OPT, 1.11 |
| 2026_community-detection-2021_rnd_n100_e5000_s100_d70_c4_p90 | community-detection-2021 | OPT, 238.0 | 73, 4.7 s, OPT, 0.89 | 73, 4.6 s, OPT, 0.89 | 72, 3.0 s, OPT, 0.88 |
| 2016_java-auto-gen_binpack_11 | java-auto-gen | OPT, 193.6 | 11, 1.6 s, OPT, 0.98 | 11, 1.7 s, OPT, 0.98 | 10, 1.7 s, OPT, 0.98 |
| 2020_stable-goods_s-d6 | stable-goods | OPT, 70.0 | 428, 2.9 s, OPT, 0.56 | 428, 3.0 s, OPT, 0.56 | 491, 2.9 s, OPT, 0.61 |
| 2023_mrcpsp_j30_41_8 | mrcpsp | OPT, 23.0 | 0, 4.2 s, OPT, 1.11 | 0, 3.7 s, OPT, 1.11 | 2, 3.1 s, OPT, 1.33 |
| 2012_mspsp_hard_03 | mspsp | OPT, 3.0 | 7, 2.6 s, OPT, 1.66 | 7, 2.5 s, OPT, 1.66 | 5, 2.2 s, OPT, 1.66 |
| 2020_pillars-and-planks_p-d2 | pillars-and-planks | UNKNOWN, 300.1 | 31, 0.4 s, UNKNOWN, 0.91 | 31, 0.4 s, UNKNOWN, 0.99 | 31, 0.6 s, UNKNOWN, 0.91 |
| 2022_rotating-workforce-scheduling_rws-instance-e-100-s-2 | rotating-workforce-scheduling | UNKNOWN, 300.2 | 0, 3.0 s, UNKNOWN, 1.05 | 0, 3.1 s, UNKNOWN, 1.02 | 16, 2.8 s, UNKNOWN, 1.01 |
| 2020_gbac_UD9-gbac | gbac | SAT, 300.3 | 2, 1.2 s, SAT, 1.16 | 2, 1.6 s, SAT, 0.97 | 83, 1.7 s, SAT, 0.96 |
| 2024_portal_small_3 | portal | SAT, 300.1 | 246, 3.6 s, SAT, 1.03 | 246, 3.6 s, SAT, 1.04 | 223, 3.0 s, SAT, 1.03 |
| 2012_parity-learning_48_24_6.1 | parity-learning | UNKNOWN, 300.1 | 0, 0.0 s, UNKNOWN, 0.88 | 0, 0.0 s, UNKNOWN, 0.85 | 0, 0.0 s, UNKNOWN, 0.97 |
| 2021_vrp-submission_toy_D_2v_4l_w_reload | vrp-submission | SAT, 300.2 | 20, 0.3 s, SAT, 1.05 | 20, 0.3 s, SAT, 0.93 | 26, 0.3 s, SAT, 1.02 |
| 2012_amaze2_2012-03-15 | amaze2 | UNKNOWN, 300.2 | 6, 1.8 s, UNKNOWN, 1.05 | 6, 1.7 s, UNKNOWN, 1.01 | 4, 1.6 s, UNKNOWN, 0.96 |
| 2020_cable_tree_wiring_A073 | cable_tree_wiring | SAT, 300.7 | 2, 4.7 s, SAT, 1.13 | 1, 4.8 s, SAT, 1.33 | 3, 3.6 s, SAT, 1.06 |
| 2019_stack-cuttingstock_d14 | stack-cuttingstock | SAT, 300.1 | 63, 0.7 s, SAT, 1.01 | 63, 0.8 s, SAT, 1.06 | 63, 0.8 s, SAT, 1.00 |
| 2018_train_instance.16 | train | SAT, 300.1 | 7, 3.1 s, SAT, 1.06 | 7, 3.0 s, SAT, 1.01 | 2, 2.9 s, SAT, 1.01 |
| 2017_routing-flexible_routing_GCM_0006 | routing-flexible | SAT, 300.1 | 45, 1.7 s, SAT, 1.05 | 45, 1.8 s, SAT, 0.97 | 53, 1.8 s, SAT, 1.14 |
| 2021_MZNC_connect_connect__0018 | MZNC_connect | UNKNOWN, 300.3 | 27, 4.6 s, UNKNOWN, 1.47 | 26, 3.8 s, UNKNOWN, 1.37 | 26, 3.2 s, UNKNOWN, 1.05 |
| 2011_prize-collecting_30-5-6-7 | prize-collecting | SAT, 300.1 | 1432, 1.1 s, SAT, 0.89 | 1432, 1.1 s, SAT, 0.86 | 1432, 1.3 s, SAT, 0.90 |
| 2011_ship-schedule_5ShipsMixed | ship-schedule | OPT, 0.6 | 855, 1.5 s, OPT, 3.80 | 855, 1.6 s, OPT, 3.81 | 567, 1.6 s, OPT, 3.75 |
| 2012_ship-schedule_8ShipsUnconst | ship-schedule | OPT, 1.0 | 935, 1.7 s, OPT, 2.86 | 935, 1.7 s, OPT, 2.86 | 0, 2.0 s, OPT, 2.84 |
| 2013_cargo_challenge07_1s_133 | cargo | OPT, 5.4 | 645, 2.1 s, OPT, 0.98 | 644, 1.7 s, OPT, 0.87 | 41, 1.6 s, OPT, 1.26 |
| 2013_cargo_challenge10_15966f_2060 | cargo | SAT, 300.1 | 857, 1.7 s, SAT, 1.23 | 856, 2.0 s, SAT, 1.18 | 34, 1.6 s, SAT, 1.13 |
| 2014_jp-encoding_data1000 | jp-encoding | SAT, 300.3 | 3595, 9.1 s, SAT, 0.97 | 3595, 9.6 s, SAT, 0.93 | 1998, 3.1 s, SAT, 0.99 |
| 2014_jp-encoding_data400 | jp-encoding | SAT, 300.3 | 3833, 10.1 s, SAT, 0.98 | 3833, 5.9 s, SAT, 1.02 | 3254, 3.1 s, SAT, 0.97 |
| 2015_p1f_12 | p1f | SAT, 300.1 | 569, 1.2 s, UNKNOWN, 0.93 | 569, 1.2 s, UNKNOWN, 1.05 | 527, 1.1 s, UNKNOWN, 1.04 |
| 2016_filters_ewf_1_2 | filters | OPT, 178.4 | 314, 1.3 s, OPT, 1.04 | 314, 0.8 s, OPT, 1.04 | 314, 1.4 s, OPT, 1.04 |
| 2016_prize-collecting_32-4-8-2 | prize-collecting | SAT, 300.1 | 1682, 2.6 s, SAT, 0.89 | 1682, 2.5 s, SAT, 0.88 | 1682, 3.0 s, SAT, 0.85 |
| 2016_prize-collecting_32-4-8-5 | prize-collecting | SAT, 300.1 | 1682, 2.5 s, SAT, 0.81 | 1682, 1.8 s, SAT, 0.80 | 1682, 1.8 s, SAT, 0.82 |
| 2017_jp-encoding_data1400 | jp-encoding | SAT, 300.4 | 546, 10.1 s, SAT, 1.08 | 545, 10.1 s, SAT, 1.06 | 43, 3.1 s, SAT, 1.03 |
| 2017_ma-path-finding_ins_g24_p10_a05 | ma-path-finding | OPT, 53.7 | 2612, 2.6 s, OPT, 1.07 | 2612, 2.6 s, OPT, 1.07 | 8, 4.4 s, OPT, 1.07 |
| 2020_p1f-pjs_10 | p1f-pjs | OPT, 20.2 | 303, 0.5 s, OPT, 0.60 | 303, 0.3 s, OPT, 0.60 | 278, 0.4 s, OPT, 1.02 |
| 2020_stable-goods_s-d19 | stable-goods | SAT, 300.2 | 2044, 5.8 s, SAT, 0.92 | 2044, 5.8 s, SAT, 0.89 | 947, 3.3 s, SAT, 0.95 |
| 2020_stable-goods_s-d8 | stable-goods | SAT, 300.1 | 944, 4.0 s, SAT, 1.06 | 944, 4.1 s, SAT, 1.06 | 829, 3.1 s, SAT, 1.03 |
| 2021_p1f-pjs_22 | p1f-pjs | UNKNOWN, 300.3 | 4239, 8.1 s, UNKNOWN, 0.88 | 4239, 9.0 s, UNKNOWN, 0.97 | 232, 3.0 s, UNKNOWN, 0.98 |
| 2022_ma-path-finding_ins_g16_p10_a30 | ma-path-finding | REFUSED, 120.5 | 4394, 3.9 s, REFUSED, 1.05 | 4394, 3.9 s, REFUSED, 1.05 | 27, 5.0 s, REFUSED, 1.02 |
| 2024_network_50_cstr_toy_network_1000_m | network_50_cstr | OPT, 54.7 | 0, 4.3 s, OPT, 1.15 | 0, 4.3 s, OPT, 1.15 | 0, 3.0 s, OPT, 1.10 |
| 2025_mondoku_14-14-8 | mondoku | SAT, 300.2 | 315, 1.7 s, SAT, 1.11 | 315, 1.7 s, SAT, 1.15 | 346, 2.0 s, SAT, 0.98 |
| 2025_products-and-shelves_ps-50-09 | products-and-shelves | SAT, 300.4 | 647, 3.6 s, SAT, 1.01 | 647, 3.7 s, SAT, 0.81 | 0, 3.1 s, SAT, 1.03 |

## with proof

| arm | complete | verified | probe CPU s | share of the run in the pass | failed literals | probed | budget hit | cap s | abandoned (where) | stopped in the pass |
|---|---|---|---|---|---|---|---|---|---|---|
| off | 29 | 28 | - | - | - | - | 0 | - | 0 (-) | 0 |
| offb | 30 | 29 | - | - | - | - | 0 | - | 0 (-) | 0 |
| rootm | 28 | 27 | 2.55 [1.52, 6.78] | 0.015 [0.007, 0.055] | 69 [6, 428] | 4598 [1274, 11265] | 51 | - | 0 (-) | 1 |
| root | 29 | 28 | 2.78 [1.50, 6.05] | 0.015 [0.008, 0.050] | 69 [5, 428] | 4458 [1274, 10762] | 52 | 10.0 [10.0, 10.0] | 44 (propagation 36, trace 8) | 0 |
| deg | 28 | 27 | 2.92 [1.49, 3.02] | 0.010 [0.007, 0.036] | 37 [4, 213] | 2760 [628, 7047] | 57 | 3.0 [3.0, 3.0] | 49 (propagation 39, trace 10) | 0 |

Both arms complete:

| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm | complete +/- |
|---|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 29 | 29 | 0.977 | [0.954, 1.000] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 | +1/-0 |
| root (main) vs off | 26 | 7 | 0.841 | [0.493, 1.329] | 0.881 | [0.519, 1.379] | 0.468 | [0.197, 0.844] | 1.881 | +2/-3 |
| root (fixed) vs off | 27 | 7 | 0.857 | [0.517, 1.313] | 0.875 | [0.523, 1.328] | 0.481 | [0.199, 0.850] | 1.822 | +2/-2 |
| degree vs off | 25 | 5 | 0.775 | [0.465, 1.187] | 0.793 | [0.475, 1.208] | 0.490 | [0.190, 0.897] | 1.619 | +3/-4 |
| degree vs off-b | 25 | 5 | 0.791 | [0.476, 1.208] | 0.793 | [0.475, 1.208] | 0.490 | [0.190, 0.897] | 1.619 | +3/-5 |
| root (fixed) vs root (main) | 28 | 27 | 1.016 | [0.983, 1.049] | 0.991 | [0.978, 1.000] | 1.000 | [1.000, 1.000] | 0.991 | +1/-0 |
| degree vs root (main) | 26 | 13 | 0.881 | [0.756, 1.010] | 0.892 | [0.774, 1.008] | 0.987 | [0.856, 1.140] | 0.903 | +2/-2 |

Neither arm complete:

| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |
|---|---|---|---|---|---|
| off-b vs off (NOISE) | 51 | 0.995 | [0.985, 1.003] | 0.994 | 0/3/31 |
| root (main) vs off | 50 | 1.023 | [0.983, 1.069] | 0.978 | 9/9/17 |
| root (fixed) vs off | 50 | 1.031 | [0.991, 1.077] | 0.978 | 9/9/17 |
| degree vs off | 49 | 1.011 | [0.974, 1.049] | 0.987 | 7/7/20 |
| degree vs off-b | 48 | 1.016 | [0.980, 1.057] | 0.991 | 9/7/17 |
| root (fixed) vs root (main) | 52 | 1.006 | [0.999, 1.013] | 1.002 | 1/0/32 |
| degree vs root (main) | 51 | 0.988 | [0.965, 1.009] | 1.010 | 7/5/22 |

Solved by off in under 20 s and by the arm (the easy instances, where D-0283 found the pass costing most of the run): instructions gm

- rootm: n=14, gm 1.134 [0.462, 2.304]
- root: n=14, gm 1.115 [0.456, 2.260]
- deg: n=13, gm 0.942 [0.384, 1.836]

Per instance (probe arms): failed literals and CPU of the pass, status and instructions against off

| instance | family | off status, wall | rootm failed, cpu, status, instr | root failed, cpu, status, instr | deg failed, cpu, status, instr |
|---|---|---|---|---|---|
| 2025_products-and-shelves_ps-25-01 | products-and-shelves | SAT, 300.2 | 442, 2.2 s, SAT, 0.85 | 442, 2.2 s, SAT, 0.96 | 442, 2.2 s, SAT, 0.98 |
| 2025_atsp_instance11_0p25 | atsp | SAT, 300.8 | 2, 2.1 s, SAT, 1.02 | 2, 2.4 s, SAT, 1.03 | 52, 2.2 s, SAT, 1.04 |
| 2023_sudoku_fixed_sudoku_p20 | sudoku_fixed | UNKNOWN, 300.2 | 69, 7.6 s, UNKNOWN, 0.98 | 69, 7.9 s, UNKNOWN, 0.94 | 51, 3.0 s, UNKNOWN, 0.92 |
| 2023_kidney-exchange_3_20_0.30_4 | kidney-exchange | SAT, 300.1 | 1, 0.4 s, SAT, 1.02 | 1, 0.4 s, SAT, 0.97 | 1, 0.4 s, SAT, 0.98 |
| 2023_evm-super-compilation_isolated_block_6_0_input | evm-super-compilation | SAT, 300.1 | 236, 3.2 s, UNKNOWN, 1.05 | 236, 3.4 s, UNKNOWN, 0.97 | 251, 3.0 s, UNKNOWN, 1.05 |
| 2021_perfect_square_195 | perfect_square | UNKNOWN, 300.2 | 0, 0.1 s, UNKNOWN, 1.07 | 0, 0.1 s, UNKNOWN, 1.05 | 0, 0.1 s, UNKNOWN, 1.04 |
| 2021_pentominoes-zayenz_size_10_tiles_10_seed_17_strategy_target | pentominoes-zayenz | UNKNOWN, 300.4 | 0, 10.2 s, UNKNOWN, 1.04 | 0, 10.2 s, UNKNOWN, 1.04 | 0, 3.2 s, UNKNOWN, 1.00 |
| 2019_fox-geese-corn_foxgeesecorn_54 | fox-geese-corn | SAT, 300.1 | 17, 0.1 s, SAT, 1.12 | 17, 0.1 s, SAT, 1.00 | 17, 0.1 s, SAT, 1.22 |
| 2018_seat-moving_sm-20-20-00 | seat-moving | SAT, 300.1 | 240, 2.3 s, OPT, 0.88 | 240, 2.5 s, OPT, 0.88 | 454, 2.8 s, OPT, 0.46 |
| 2017_steelmillslab_bench_13_0 | steelmillslab | OPT, 248.6 | 6, 7.6 s, OPT, 1.03 | 5, 5.4 s, OPT, 1.02 | 2, 3.0 s, OPT, 1.01 |
| 2017_mario_mario_medium_1 | mario | SAT, 300.1 | 84, 6.4 s, SAT, 1.01 | 84, 10.0 s, SAT, 0.98 | 84, 3.0 s, SAT, 0.99 |
| 2017_ma-path-finding_ins_g16_p10_a20 | ma-path-finding | SAT, 249.7 | 2287, 11.5 s, SAT, 0.91 | 1944, 11.4 s, SAT, 0.91 | 1, 4.3 s, SAT, 1.00 |
| 2016_maximum-dag_25_06 | maximum-dag | SAT, 300.1 | 0, 0.0 s, SAT, 1.06 | 0, 0.0 s, SAT, 0.96 | 0, 0.0 s, SAT, 0.96 |
| 2016_elitserien_handball20 | elitserien | SAT, 300.3 | 36, 7.3 s, SAT, 0.94 | 36, 8.5 s, SAT, 0.90 | 29, 3.0 s, SAT, 0.86 |
| 2015_p1f_15 | p1f | UNKNOWN, 300.2 | 1208, 3.9 s, UNKNOWN, 1.26 | 1208, 4.3 s, UNKNOWN, 1.18 | 1133, 3.0 s, UNKNOWN, 1.11 |
| 2013_pentominoes-int_04 | pentominoes-int | UNKNOWN, 302.3 | 1, 11.1 s, UNKNOWN, 1.02 | 0, 10.7 s, UNKNOWN, 1.01 | 0, 3.8 s, UNKNOWN, 1.03 |
| 2013_l2p_l2p2 | l2p | SAT, 300.3 | 190, 1.6 s, SAT, 1.11 | 190, 1.5 s, SAT, 1.13 | 190, 1.5 s, SAT, 1.00 |
| 2013_ghoulomb_4-9-10 | ghoulomb | SAT, 300.1 | 16, 0.0 s, SAT, 1.01 | 16, 0.0 s, SAT, 0.97 | 15, 0.0 s, SAT, 0.90 |
| 2012_filters_ewf_1_1 | filters | OPT, 276.2 | 314, 2.2 s, SAT, 0.91 | 314, 2.5 s, OPT, 0.96 | 314, 2.8 s, OPT, 0.96 |
| 2011_pentominoes_07 | pentominoes | UNKNOWN, 300.4 | 0, 10.3 s, UNKNOWN, 0.99 | 0, 10.3 s, UNKNOWN, 1.01 | 0, 3.3 s, UNKNOWN, 0.89 |
| 2011_depot-placement_ts225_6 | depot-placement | SAT, 300.8 | 0, 0.1 s, SAT, 1.00 | 0, 0.2 s, SAT, 1.00 | 0, 0.2 s, SAT, 0.99 |
| 2011_costas-array_16 | costas-array | SAT, 183.0 | 13, 1.4 s, UNKNOWN, 1.67 | 13, 1.5 s, UNKNOWN, 1.72 | 13, 1.5 s, UNKNOWN, 1.65 |
| 2011_wwtpp-real_ex02840_2400_100 | wwtpp-real | UNSAT, 15.1 | 20, 0.1 s, UNSAT, 0.01 | 20, 0.1 s, UNSAT, 0.01 | 14, 0.1 s, UNSAT, 0.01 |
| 2019_rotating-workforce_Example1242 | rotating-workforce | SAT, 9.4 | 0, 10.0 s, SAT, 2.58 | 0, 10.0 s, SAT, 2.57 | 121, 3.0 s, UNKNOWN, 28.51 |
| 2011_solbat_sb_13_13_5_3 | solbat | UNKNOWN, 300.1 | 66, 2.4 s, UNKNOWN, 1.06 | 66, 2.4 s, UNKNOWN, 1.12 | 266, 2.9 s, SAT, 0.41 |
| 2026_sdn-chain_d26n600-5 | sdn-chain | OPT, 20.7 | 0, 2.5 s, OPT, 1.11 | 0, 2.6 s, OPT, 1.11 | 104, 3.0 s, OPT, 0.71 |
| 2025_stripboard_stripboard_w20_h15_l7_c6_n24 | stripboard | OPT, 30.9 | 113, 3.5 s, UNKNOWN, 7.52 | 113, 3.4 s, UNKNOWN, 7.77 | 83, 3.0 s, UNKNOWN, 7.92 |
| 2016_oocsp_racks_oocsp_racks_030_e6_cc | oocsp_racks | SAT, 6.8 | 126, 4.4 s, SAT, 0.97 | 126, 4.4 s, SAT, 0.97 | 12, 3.1 s, SAT, 1.11 |
| 2013_nonogram_dom_10 | nonogram | UNKNOWN, 300.1 | 4, 1.2 s, SAT, 0.11 | 4, 1.2 s, SAT, 0.11 | 4, 1.2 s, SAT, 0.11 |
| 2020_soccer-computational_xIGData_24_24_16_1 | soccer-computational | SAT, 164.1 | 92, 1.9 s, SAT, 0.25 | 92, 2.0 s, SAT, 0.25 | 92, 2.0 s, SAT, 0.25 |
| 2013_rubik_6-cube | rubik | SAT, 71.7 | 160, 1.0 s, SAT, 0.13 | 160, 1.3 s, SAT, 0.13 | 137, 1.0 s, SAT, 0.14 |
| 2018_cargo_challenge25 | cargo | OPT, 1.3 | 564, 10.8 s, OPT, 9.11 | 563, 10.0 s, OPT, 8.39 | 36, 3.0 s, OPT, 3.06 |
| 2021_ATSP_instance10_0p25 | ATSP | OPT, 128.1 | 1, 2.1 s, OPT, 1.41 | 1, 2.2 s, OPT, 1.41 | 72, 2.2 s, OPT, 0.49 |
| 2024_monitor-placement-1id_igp_weight_based_rocketfuel_rf1755_real_hard | monitor-placement-1id | OPT, 3.7 | 4, 0.3 s, OPT, 4.18 | 4, 0.2 s, OPT, 4.18 | 4, 0.2 s, OPT, 4.18 |
| 2017_rcpsp-wet_j30_1_3-wet | rcpsp-wet | OPT, 101.1 | 41, 0.2 s, OPT, 0.76 | 41, 0.2 s, OPT, 0.76 | 37, 0.2 s, OPT, 0.76 |
| 2011_ship-schedule_4Ships | ship-schedule | OPT, 1.8 | 725, 2.0 s, OPT, 2.58 | 725, 2.3 s, OPT, 2.58 | 499, 2.2 s, OPT, 2.52 |
| 2016_zephyrus_12__8__6__3 | zephyrus | OPT, 2.6 | 20, 0.5 s, OPT, 0.31 | 20, 0.5 s, OPT, 0.31 | 70, 0.6 s, OPT, 0.35 |
| 2013_league_model15-4-3 | league | OPT, 2.3 | 15, 0.1 s, OPT, 0.50 | 15, 0.1 s, OPT, 0.50 | 10, 0.1 s, OPT, 0.50 |
| 2024_word-equations_word_equations_02_track_8-int | word-equations | OPT, 4.3 | 221, 6.8 s, OPT, 1.93 | 221, 6.9 s, OPT, 1.93 | 37, 3.0 s, OPT, 1.36 |
| 2021_opt-cryptoanalysis_r4 | opt-cryptoanalysis | SAT, 300.1 | 1, 1.5 s, SAT, 0.90 | 1, 1.5 s, SAT, 0.95 | 1, 1.5 s, SAT, 0.87 |
| 2024_network_50_cstr_MODEL2204190004 | network_50_cstr | OPT, 117.0 | 1732, 10.0 s, OPT, 0.45 | 1650, 10.0 s, OPT, 0.44 | 972, 3.0 s, UNKNOWN, 1.89 |
| 2014_rectangle-packing_rpp22_false | rectangle-packing | SAT, 4.2 | 14, 3.9 s, SAT, 1.79 | 14, 3.9 s, SAT, 1.79 | 3, 2.8 s, SAT, 1.72 |
| 2025_mondoku_12-12-8 | mondoku | SAT, 300.1 | 327, 2.3 s, SAT, 0.99 | 327, 2.7 s, SAT, 1.07 | 327, 2.8 s, SAT, 1.04 |
| 2026_community-detection-2021_rnd_n100_e5000_s100_d70_c4_p90 | community-detection-2021 | SAT, 300.2 | 73, 6.7 s, SAT, 0.99 | 73, 5.2 s, SAT, 1.06 | 51, 3.0 s, SAT, 1.00 |
| 2016_java-auto-gen_binpack_11 | java-auto-gen | SAT, 300.1 | 11, 1.8 s, SAT, 1.10 | 11, 1.9 s, SAT, 0.97 | 10, 2.0 s, SAT, 1.13 |
| 2020_stable-goods_s-d6 | stable-goods | OPT, 145.3 | 428, 2.9 s, OPT, 0.54 | 428, 3.2 s, OPT, 0.54 | 491, 3.0 s, OPT, 0.57 |
| 2023_mrcpsp_j30_41_8 | mrcpsp | OPT, 53.8 | 0, 4.9 s, OPT, 1.07 | 0, 4.9 s, OPT, 1.07 | 1, 3.2 s, OPT, 1.28 |
| 2012_mspsp_hard_03 | mspsp | OPT, 9.0 | 7, 2.8 s, OPT, 1.36 | 7, 3.6 s, OPT, 1.36 | 5, 3.0 s, OPT, 1.35 |
| 2020_pillars-and-planks_p-d2 | pillars-and-planks | UNKNOWN, 300.1 | 31, 0.4 s, UNKNOWN, 0.90 | 31, 0.4 s, UNKNOWN, 0.83 | 31, 0.7 s, UNKNOWN, 0.95 |
| 2022_rotating-workforce-scheduling_rws-instance-e-100-s-2 | rotating-workforce-scheduling | UNKNOWN, 300.9 | 0, 3.0 s, UNKNOWN, 1.26 | 0, 3.1 s, UNKNOWN, 1.33 | 15, 3.0 s, UNKNOWN, 1.33 |
| 2020_gbac_UD9-gbac | gbac | SAT, 300.9 | 2, 1.6 s, SAT, 0.99 | 2, 1.9 s, SAT, 1.00 | 83, 2.3 s, SAT, 0.99 |
| 2024_portal_small_3 | portal | SAT, 300.2 | 246, 3.9 s, SAT, 0.99 | 246, 4.0 s, SAT, 1.13 | 221, 3.0 s, SAT, 1.07 |
| 2012_parity-learning_48_24_6.1 | parity-learning | UNKNOWN, 300.1 | 0, 0.0 s, UNKNOWN, 1.00 | 0, 0.0 s, UNKNOWN, 1.10 | 0, 0.0 s, UNKNOWN, 1.02 |
| 2021_vrp-submission_toy_D_2v_4l_w_reload | vrp-submission | SAT, 300.2 | 20, 0.5 s, SAT, 0.99 | 20, 0.5 s, SAT, 1.05 | 26, 0.5 s, SAT, 1.02 |
| 2012_amaze2_2012-03-15 | amaze2 | UNKNOWN, 300.3 | 6, 1.7 s, UNKNOWN, 0.98 | 6, 1.9 s, UNKNOWN, 1.02 | 4, 1.7 s, UNKNOWN, 1.02 |
| 2020_cable_tree_wiring_A073 | cable_tree_wiring | SAT, 305.7 | 1, 33.2 s, UNKNOWN, 0.99 | 0, 15.5 s, UNKNOWN, 0.89 | 0, 12.1 s, SAT, 1.04 |
| 2019_stack-cuttingstock_d14 | stack-cuttingstock | SAT, 300.2 | 63, 0.8 s, SAT, 1.20 | 63, 0.8 s, SAT, 1.25 | 63, 0.8 s, SAT, 1.13 |
| 2018_train_instance.16 | train | SAT, 300.4 | 7, 3.2 s, SAT, 0.94 | 7, 3.0 s, SAT, 0.94 | 2, 2.8 s, SAT, 0.90 |
| 2017_routing-flexible_routing_GCM_0006 | routing-flexible | SAT, 301.0 | 45, 2.7 s, SAT, 0.88 | 45, 2.8 s, SAT, 0.95 | 53, 2.7 s, SAT, 1.03 |
| 2021_MZNC_connect_connect__0018 | MZNC_connect | UNKNOWN, 300.5 | 26, 299.1 s, UNKNOWN, 0.69 | 26, 6.0 s, UNKNOWN, 1.06 | 26, 3.1 s, UNKNOWN, 1.09 |
| 2011_prize-collecting_30-5-6-7 | prize-collecting | SAT, 300.1 | 1432, 1.7 s, SAT, 0.87 | 1432, 1.6 s, SAT, 0.85 | 1432, 1.9 s, SAT, 0.85 |
| 2011_ship-schedule_5ShipsMixed | ship-schedule | OPT, 2.7 | 855, 2.0 s, OPT, 1.97 | 855, 2.2 s, OPT, 1.97 | 567, 2.2 s, OPT, 1.91 |
| 2012_ship-schedule_8ShipsUnconst | ship-schedule | OPT, 4.5 | 935, 2.4 s, OPT, 1.78 | 935, 2.7 s, OPT, 1.78 | 0, 2.1 s, OPT, 1.61 |
| 2013_cargo_challenge07_1s_133 | cargo | OPT, 12.6 | 641, 11.9 s, OPT, 1.19 | 640, 10.1 s, OPT, 1.03 | 36, 3.0 s, OPT, 0.95 |
| 2013_cargo_challenge10_15966f_2060 | cargo | SAT, 300.9 | 857, 11.9 s, SAT, 1.31 | 856, 2.7 s, SAT, 1.36 | 32, 3.0 s, SAT, 1.05 |
| 2014_jp-encoding_data1000 | jp-encoding | SAT, 300.4 | 1638, 10.1 s, SAT, 1.05 | 1646, 10.1 s, SAT, 1.10 | 53, 3.1 s, SAT, 1.04 |
| 2014_jp-encoding_data400 | jp-encoding | SAT, 300.3 | 3833, 6.5 s, SAT, 1.08 | 3833, 6.8 s, SAT, 1.04 | 1998, 3.1 s, SAT, 1.00 |
| 2015_p1f_12 | p1f | UNKNOWN, 300.2 | 569, 1.5 s, UNKNOWN, 0.92 | 569, 2.4 s, UNKNOWN, 0.94 | 527, 1.3 s, UNKNOWN, 0.81 |
| 2016_filters_ewf_1_2 | filters | OPT, 292.9 | 314, 2.3 s, OPT, 1.04 | 314, 2.8 s, OPT, 1.04 | 213, 3.0 s, OPT, 1.03 |
| 2016_prize-collecting_32-4-8-2 | prize-collecting | SAT, 300.1 | 1682, 2.2 s, SAT, 0.86 | 1682, 2.9 s, SAT, 0.84 | 1675, 3.0 s, SAT, 0.87 |
| 2016_prize-collecting_32-4-8-5 | prize-collecting | SAT, 300.2 | 1682, 3.9 s, SAT, 0.78 | 1682, 2.7 s, SAT, 0.93 | 1682, 2.9 s, SAT, 0.87 |
| 2017_jp-encoding_data1400 | jp-encoding | SAT, 300.4 | 166, 10.2 s, SAT, 1.10 | 166, 10.2 s, SAT, 1.05 | 43, 3.2 s, SAT, 1.13 |
| 2017_ma-path-finding_ins_g24_p10_a05 | ma-path-finding | OPT, 274.8 | 228, 11.5 s, OPT, 1.02 | 202, 11.7 s, OPT, 1.02 | 0, 4.7 s, OPT, 1.00 |
| 2020_p1f-pjs_10 | p1f-pjs | OPT, 87.8 | 303, 0.6 s, OPT, 0.58 | 303, 0.7 s, OPT, 0.58 | 278, 0.6 s, OPT, 1.00 |
| 2020_stable-goods_s-d19 | stable-goods | UNKNOWN, 300.4 | 2044, 7.3 s, SAT, 0.86 | 2044, 7.4 s, SAT, 1.05 | 92, 3.3 s, UNKNOWN, 1.00 |
| 2020_stable-goods_s-d8 | stable-goods | SAT, 300.2 | 944, 6.0 s, SAT, 0.84 | 944, 4.5 s, SAT, 0.94 | 829, 3.0 s, SAT, 0.91 |
| 2021_p1f-pjs_22 | p1f-pjs | UNKNOWN, 300.8 | 218, 10.0 s, UNKNOWN, 1.01 | 218, 10.0 s, UNKNOWN, 0.97 | 35, 3.0 s, UNKNOWN, 0.96 |
| 2022_ma-path-finding_ins_g16_p10_a30 | ma-path-finding | REFUSED, 135.2 | 1587, 12.2 s, REFUSED, 1.06 | 1358, 12.2 s, REFUSED, 1.05 | 0, 5.2 s, REFUSED, 1.02 |
| 2024_network_50_cstr_toy_network_1000_m | network_50_cstr | SAT, 300.1 | 0, 4.4 s, SAT, 1.00 | 0, 4.4 s, SAT, 0.99 | 0, 3.0 s, SAT, 0.97 |
| 2025_mondoku_14-14-8 | mondoku | SAT, 300.2 | 315, 2.5 s, SAT, 1.08 | 315, 3.0 s, SAT, 0.90 | 317, 3.0 s, SAT, 1.02 |
| 2025_products-and-shelves_ps-50-09 | products-and-shelves | SAT, 300.6 | 647, 4.3 s, SAT, 1.09 | 647, 4.4 s, SAT, 1.04 | 0, 3.1 s, SAT, 1.11 |

