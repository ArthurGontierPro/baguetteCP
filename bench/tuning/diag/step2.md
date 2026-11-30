# D-0283 step 2: the diag campaign

runs done: 720 of 720. Ratios ARM / BASE as step 1 (median | [q1, q3] | gm | >1.2 | <0.8 | n).

REJECTED proofs: none. Checks VERIFIED: 142, unchecked or timed out: 2.

## --no-proof

| arm | complete | of which verified |
|---|---|---|
| off | 36 | - |
| offb | 35 | - |
| root | 35 | - |
| rec | 40 | - |
| cls | 34 | - |
| prb | 34 | - |

Both arms complete:

| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm |
|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 35 | 35 | 1.010 | [0.982, 1.042] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 |
| root vs off | 31 | 6 | 0.888 | [0.705, 1.106] | 0.884 | [0.720, 1.081] | 0.925 | [0.751, 1.123] | 0.955 |
| rec vs off | 32 | 1 | 0.945 | [0.556, 1.643] | 0.916 | [0.572, 1.513] | 1.022 | [0.651, 1.634] | 0.896 |
| rec vs off-b | 31 | 1 | 0.928 | [0.542, 1.664] | 0.922 | [0.571, 1.558] | 1.032 | [0.654, 1.696] | 0.894 |
| classes vs off | 28 | 1 | 1.230 | [0.773, 2.027] | 1.151 | [0.775, 1.808] | 1.311 | [0.876, 2.037] | 0.878 |
| classes vs off-b | 27 | 1 | 1.247 | [0.765, 2.101] | 1.166 | [0.769, 1.862] | 1.327 | [0.874, 2.108] | 0.878 |
| probe vs off | 31 | 8 | 1.053 | [0.637, 1.689] | 1.044 | [0.631, 1.648] | 0.581 | [0.273, 1.045] | 1.798 |
| probe vs off-b | 31 | 8 | 1.035 | [0.620, 1.670] | 1.044 | [0.631, 1.648] | 0.581 | [0.273, 1.045] | 1.798 |

Neither arm complete (instructions per node, nodes reached):

| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |
|---|---|---|---|---|---|
| off-b vs off (NOISE) | 24 | 1.007 | [1.002, 1.013] | 1.010 | 0/0/17 |
| root vs off | 20 | 0.992 | [0.833, 1.135] | 0.969 | 3/5/5 |
| rec vs off | 16 | 1.074 | [0.992, 1.192] | 0.989 | 2/6/3 |
| rec vs off-b | 16 | 1.076 | [0.985, 1.201] | 0.970 | 2/6/3 |
| classes vs off | 18 | 1.056 | [0.801, 1.437] | 0.924 | 2/3/6 |
| classes vs off-b | 18 | 1.076 | [0.808, 1.478] | 0.891 | 2/3/6 |
| probe vs off | 21 | 1.061 | [1.023, 1.109] | 0.965 | 0/5/9 |
| probe vs off-b | 22 | 1.046 | [1.009, 1.091] | 0.959 | 0/5/9 |

### Minimisation, what the rule does (diag: minimise), per instance with >= 100 learned clauses

| arm | n | width before (lits/clause) | shortened share | removed per clause | removed share of lits | minimise CPU s | CPU share of wall | learned LBD<=6 share | width>=16 share |
|---|---|---|---|---|---|---|---|---|---|
| off | 58 | 34.9 [23.6, 76.8] | 0 [0, 0] | 0 [0, 0] | 0 [0, 0] | 0.032 [0.004, 0.121] | 0.000349 [0.000176, 0.000713] | 0.122 [0.0587, 0.254] | 0.809 [0.581, 0.927] |
| root | 58 | 33.1 [18.5, 60.5] | 0.375 [0.119, 0.695] | 0.96 [0.317, 2.86] | 0.0308 [0.00917, 0.0981] | 0.0765 [0.014, 0.219] | 0.000855 [0.000373, 0.00141] | 0.154 [0.0656, 0.299] | 0.743 [0.439, 0.921] |
| rec | 58 | 31.7 [19.8, 60.6] | 0.797 [0.629, 0.89] | 5.52 [2.45, 16.1] | 0.225 [0.0972, 0.319] | 2.21 [0.45, 5.29] | 0.0173 [0.00958, 0.0471] | 0.162 [0.081, 0.322] | 0.663 [0.349, 0.874] |

Per instance, rec against off (both complete or both not): the share of literals removed against the instructions ratio

| instance | family | removed share | shortened share | rec CPU share | status off / rec | wall off / rec | instr ratio | nodes ratio |
|---|---|---|---|---|---|---|---|---|
| 2025_products-and-shelves_ps-25-01 | products-and-shelves | 0.318 | 0.961 | 0.043 | SAT / OPT | 300.2 / 142.1 | 0.42 | 0.54 |
| 2025_atsp_instance11_0p25 | atsp | 0.130 | 0.790 | 0.084 | SAT / SAT | 300.2 / 300.2 | 0.96 | 0.76 |
| 2023_sudoku_fixed_sudoku_p20 | sudoku_fixed | 0.710 | 0.981 | 0.088 | SAT / UNKNOWN | 253.3 / 300.1 | 1.16 | 1.20 |
| 2023_kidney-exchange_3_20_0.30_4 | kidney-exchange | 0.502 | 0.959 | 0.050 | SAT / OPT | 300.1 / 191.6 | 0.48 | 1.28 |
| 2023_evm-super-compilation_isolated_block_6_0_input | evm-super-compilation | 0.180 | 0.790 | 0.025 | SAT / OPT | 300.1 / 152.4 | 0.53 | 0.60 |
| 2021_perfect_square_195 | perfect_square | 0.045 | 0.359 | 0.010 | UNKNOWN / SAT | 300.1 / 118.2 | 0.45 | 0.45 |
| 2021_pentominoes-zayenz_size_10_tiles_10_seed_17_strategy_target | pentominoes-zayenz | 0.357 | 0.894 | 0.003 | UNKNOWN / SAT | 300.1 / 68.9 | 0.25 | 0.23 |
| 2019_fox-geese-corn_foxgeesecorn_54 | fox-geese-corn | 0.272 | 0.888 | 0.006 | SAT / OPT | 300.1 / 284.4 | 0.98 | 0.96 |
| 2018_seat-moving_sm-20-20-00 | seat-moving | 0.092 | 0.794 | 0.017 | SAT / SAT | 300.1 / 300.1 | 0.96 | 1.07 |
| 2017_steelmillslab_bench_13_0 | steelmillslab | 0.089 | 0.688 | 0.112 | OPT / OPT | 80.8 / 83.5 | 0.83 | 0.89 |
| 2017_mario_mario_medium_1 | mario | 0.448 | 0.980 | 0.211 | SAT / OPT | 300.1 / 186.0 | 0.62 | 0.50 |
| 2017_ma-path-finding_ins_g16_p10_a20 | ma-path-finding | 0.453 | 0.552 | 0.016 | OPT / OPT | 284.7 / 287.1 | 0.99 | 1.01 |
| 2016_maximum-dag_25_06 | maximum-dag | 0.106 | 0.824 | 0.028 | OPT / OPT | 111.9 / 21.2 | 0.19 | 0.28 |
| 2016_elitserien_handball20 | elitserien | 0.159 | 0.817 | 0.067 | OPT / SAT | 194.4 / 300.1 | 1.45 | 1.53 |
| 2015_p1f_15 | p1f | 0.231 | 0.648 | 0.010 | UNSAT / UNSAT | 268.4 / 278.0 | 0.74 | 0.76 |
| 2013_pentominoes-int_04 | pentominoes-int | 0.354 | 0.654 | 0.022 | SAT / SAT | 200.1 / 85.0 | 0.42 | 0.48 |
| 2013_l2p_l2p2 | l2p | 0.234 | 0.890 | 0.018 | SAT / UNKNOWN | 300.2 / 300.1 | 0.92 | 0.88 |
| 2013_ghoulomb_4-9-10 | ghoulomb | 0.617 | 0.979 | 0.008 | SAT / SAT | 300.1 / 300.1 | 1.02 | 1.03 |
| 2012_filters_ewf_1_1 | filters | 0.273 | 0.794 | 0.006 | OPT / OPT | 164.0 / 168.5 | 0.82 | 0.84 |
| 2011_pentominoes_07 | pentominoes | 0.254 | 0.848 | 0.006 | SAT / UNKNOWN | 153.4 / 300.1 | 1.42 | 1.43 |
| 2011_depot-placement_ts225_6 | depot-placement | 0.296 | 0.948 | 0.052 | SAT / OPT | 300.7 / 120.6 | 0.40 | 1.92 |
| 2011_costas-array_16 | costas-array | 0.587 | 0.962 | 0.011 | SAT / UNKNOWN | 110.0 / 300.1 | 2.92 | 1.64 |
| 2011_wwtpp-real_ex02840_2400_100 | wwtpp-real | 0.379 | 0.890 | 0.006 | UNSAT / UNSAT | 5.9 / 8.0 | 1.41 | 1.34 |
| 2019_rotating-workforce_Example1242 | rotating-workforce | 0.225 | 0.898 | 0.047 | SAT / SAT | 4.9 / 185.3 | 33.90 | 29.36 |
| 2011_solbat_sb_13_13_5_3 | solbat | 0.097 | 0.532 | 0.067 | SAT / SAT | 200.7 / 7.2 | 0.04 | 0.07 |
| 2026_sdn-chain_d26n600-5 | sdn-chain | 0.143 | 0.752 | 0.145 | OPT / OPT | 8.8 / 262.1 | 27.11 | 25.05 |
| 2025_stripboard_stripboard_w20_h15_l7_c6_n24 | stripboard | 0.253 | 0.629 | 0.016 | OPT / OPT | 8.4 / 13.9 | 1.47 | 2.67 |
| 2016_oocsp_racks_oocsp_racks_030_e6_cc | oocsp_racks | 0.225 | 0.860 | 0.039 | SAT / SAT | 2.9 / 70.3 | 19.73 | 27.07 |
| 2013_nonogram_dom_10 | nonogram | 0.085 | 0.627 | 0.016 | SAT / SAT | 189.0 / 65.2 | 0.43 | 0.50 |
| 2020_soccer-computational_xIGData_24_24_16_1 | soccer-computational | 0.055 | 0.535 | 0.051 | SAT / SAT | 59.0 / 5.1 | 0.10 | 0.14 |
| 2013_rubik_6-cube | rubik | 0.168 | 0.618 | 0.007 | SAT / SAT | 54.2 / 67.0 | 1.04 | 1.04 |
| 2018_cargo_challenge25 | cargo | 0.319 | 0.913 | 0.014 | OPT / OPT | 0.6 / 0.6 | 1.16 | 1.19 |
| 2021_ATSP_instance10_0p25 | ATSP | 0.098 | 0.564 | 0.030 | OPT / OPT | 30.4 / 167.6 | 4.53 | 3.74 |
| 2024_monitor-placement-1id_igp_weight_based_rocketfuel_rf1755_real_hard | monitor-placement-1id | 0.091 | 0.754 | 0.033 | OPT / OPT | 1.6 / 2.5 | 1.46 | 1.38 |
| 2017_rcpsp-wet_j30_1_3-wet | rcpsp-wet | 0.193 | 0.829 | 0.010 | OPT / OPT | 53.9 / 13.6 | 0.26 | 0.52 |
| 2016_zephyrus_12__8__6__3 | zephyrus | 0.088 | 0.379 | 0.077 | OPT / OPT | 1.1 / 0.3 | 0.25 | 0.15 |
| 2013_league_model15-4-3 | league | 0.139 | 0.702 | 0.051 | OPT / OPT | 1.1 / 0.4 | 0.33 | 0.42 |
| 2024_word-equations_word_equations_02_track_8-int | word-equations | 0.196 | 0.091 | 0.001 | OPT / OPT | 1.4 / 1.6 | 1.00 | 1.00 |
| 2021_opt-cryptoanalysis_r4 | opt-cryptoanalysis | 0.152 | 0.962 | 0.013 | OPT / OPT | 111.6 / 68.0 | 0.61 | 0.67 |
| 2024_network_50_cstr_MODEL2204190004 | network_50_cstr | 0.391 | 0.475 | 0.046 | OPT / OPT | 4.4 / 6.3 | 1.43 | 1.14 |
| 2014_rectangle-packing_rpp22_false | rectangle-packing | 0.025 | 0.202 | 0.009 | SAT / SAT | 1.9 / 1.7 | 0.99 | 1.01 |
| 2025_mondoku_12-12-8 | mondoku | 0.079 | 0.493 | 0.028 | OPT / OPT | 143.4 / 165.1 | 1.15 | 1.00 |
| 2026_community-detection-2021_rnd_n100_e5000_s100_d70_c4_p90 | community-detection-2021 | 0.552 | 0.971 | 0.085 | OPT / OPT | 248.6 / 95.5 | 0.36 | 0.85 |
| 2016_java-auto-gen_binpack_11 | java-auto-gen | 0.208 | 0.844 | 0.025 | OPT / OPT | 187.0 / 66.1 | 0.41 | 0.45 |
| 2020_stable-goods_s-d6 | stable-goods | 0.398 | 0.961 | 0.043 | OPT / OPT | 62.5 / 21.2 | 0.41 | 0.53 |
| 2023_mrcpsp_j30_41_8 | mrcpsp | 0.330 | 0.918 | 0.006 | OPT / OPT | 30.7 / 92.5 | 2.19 | 2.41 |
| 2012_mspsp_hard_03 | mspsp | 0.368 | 0.758 | 0.005 | OPT / OPT | 3.7 / 3.4 | 0.99 | 1.03 |
| 2020_pillars-and-planks_p-d2 | pillars-and-planks | 0.250 | 0.800 | 0.016 | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 1.02 | 0.99 |
| 2022_rotating-workforce-scheduling_rws-instance-e-100-s-2 | rotating-workforce-scheduling | 0.000 | 0.010 | 0.022 | UNKNOWN / UNKNOWN | 300.2 / 300.2 | 0.98 | 0.96 |
| 2020_gbac_UD9-gbac | gbac | 0.114 | 0.859 | 0.073 | SAT / SAT | 300.2 / 300.3 | 0.96 | 1.13 |
| 2024_portal_small_3 | portal | 0.244 | 0.801 | 0.007 | SAT / UNKNOWN | 300.1 / 300.1 | 1.53 | 0.80 |
| 2012_parity-learning_48_24_6.1 | parity-learning | 0.087 | 0.684 | 0.015 | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 1.08 | 1.08 |
| 2021_vrp-submission_toy_D_2v_4l_w_reload | vrp-submission | 0.025 | 0.078 | 0.000 | TIMEOUT / TIMEOUT | 425.2 / 425.2 | 0.93 | - |
| 2012_amaze2_2012-03-15 | amaze2 | 0.094 | 0.723 | 0.012 | UNKNOWN / UNKNOWN | 300.2 / 300.2 | 0.98 | 0.94 |
| 2020_cable_tree_wiring_A073 | cable_tree_wiring | 0.281 | 0.852 | 0.026 | SAT / SAT | 300.8 / 300.7 | 1.31 | 1.07 |
| 2019_stack-cuttingstock_d14 | stack-cuttingstock | 0.066 | 0.696 | 0.011 | SAT / SAT | 300.1 / 300.1 | 1.07 | 1.10 |
| 2018_train_instance.16 | train | 0.256 | 0.856 | 0.004 | SAT / SAT | 300.1 / 300.1 | 1.12 | 1.00 |
| 2017_routing-flexible_routing_GCM_0006 | routing-flexible | 0.257 | 0.832 | 0.017 | SAT / SAT | 300.1 / 300.1 | 1.17 | 1.14 |

### Probing, what the pass does (probe: census), every instance

| instance | family | candidates | probed | failed | passes | runs | CPU s | budget hit | status off / prb | wall off / prb | instr ratio | nodes ratio |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2025_products-and-shelves_ps-25-01 | products-and-shelves | 19881 | 3723 | 442 | 1 | 5001605 | 2.21 | yes | SAT / SAT | 300.2 / 300.2 | 0.94 | 0.89 |
| 2025_atsp_instance11_0p25 | atsp | 5155 | 3852 | 2 | 1 | 5015363 | 2.02 | yes | SAT / OPT | 300.2 / 190.2 | 0.62 | 0.64 |
| 2023_sudoku_fixed_sudoku_p20 | sudoku_fixed | 338 | 3307 | 69 | 5 | 4030067 | 4.29 | no | SAT / UNKNOWN | 253.3 / 300.2 | 1.20 | 1.18 |
| 2023_kidney-exchange_3_20_0.30_4 | kidney-exchange | 527 | 2108 | 1 | 2 | 697560 | 0.34 | no | SAT / SAT | 300.1 / 300.1 | 1.05 | 0.90 |
| 2023_evm-super-compilation_isolated_block_6_0_input | evm-super-compilation | 3818 | 10762 | 236 | 2 | 5000579 | 2.76 | yes | SAT / UNKNOWN | 300.1 / 300.1 | 1.03 | 1.02 |
| 2021_perfect_square_195 | perfect_square | 1200 | 2400 | 0 | 1 | 127306 | 0.11 | no | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 1.02 | 1.01 |
| 2021_pentominoes-zayenz_size_10_tiles_10_seed_17_strategy_target | pentominoes-zayenz | 44797 | 626 | 0 | 1 | 7656 | 10.21 | yes | UNKNOWN / UNKNOWN | 300.1 / 300.2 | 1.01 | 0.97 |
| 2019_fox-geese-corn_foxgeesecorn_54 | fox-geese-corn | 226 | 827 | 17 | 2 | 61034 | 0.03 | no | SAT / SAT | 300.1 / 300.1 | 1.23 | 1.23 |
| 2018_seat-moving_sm-20-20-00 | seat-moving | 8084 | 2362 | 240 | 1 | 5002947 | 1.72 | yes | SAT / OPT | 300.1 / 91.4 | 0.33 | 0.38 |
| 2017_steelmillslab_bench_13_0 | steelmillslab | 24529 | 11 | 6 | 1 | 5596960 | 3.27 | yes | OPT / OPT | 80.8 / 90.9 | 1.03 | 1.00 |
| 2017_mario_mario_medium_1 | mario | 2077 | 11265 | 84 | 3 | 5000153 | 6.00 | yes | SAT / OPT | 300.1 / 138.3 | 0.51 | 0.43 |
| 2017_ma-path-finding_ins_g16_p10_a20 | ma-path-finding | 239377 | 8910 | 4375 | 1 | 5001549 | 3.23 | yes | OPT / SAT | 284.7 / 300.8 | 1.06 | 1.00 |
| 2016_maximum-dag_25_06 | maximum-dag | 240 | 480 | 0 | 1 | 15977 | 0.01 | no | OPT / OPT | 111.9 / 115.0 | 1.00 | 1.00 |
| 2016_elitserien_handball20 | elitserien | 10883 | 4844 | 36 | 1 | 5003581 | 6.63 | yes | OPT / SAT | 194.4 / 300.2 | 1.64 | 1.58 |
| 2015_p1f_15 | p1f | 9674 | 32498 | 1208 | 2 | 1833870 | 2.04 | no | UNSAT / UNKNOWN | 268.4 / 300.1 | 0.84 | 0.89 |
| 2013_pentominoes-int_04 | pentominoes-int | 296883 | 46 | 1 | 1 | 1384 | 10.84 | yes | SAT / UNKNOWN | 200.1 / 300.5 | 1.47 | 1.36 |
| 2013_l2p_l2p2 | l2p | 4323 | 16378 | 190 | 2 | 3419959 | 1.11 | no | SAT / SAT | 300.2 / 300.1 | 1.03 | 1.01 |
| 2013_ghoulomb_4-9-10 | ghoulomb | 6 | 96 | 16 | 8 | 2199 | 0.00 | no | SAT / SAT | 300.1 / 300.1 | 0.94 | 0.96 |
| 2012_filters_ewf_1_1 | filters | 646 | 1799 | 314 | 2 | 2684147 | 0.77 | no | OPT / OPT | 164.0 / 151.4 | 0.96 | 0.94 |
| 2011_pentominoes_07 | pentominoes | 28866 | 802 | 0 | 1 | 9354 | 10.24 | yes | SAT / SAT | 153.4 / 195.7 | 1.06 | 1.00 |
| 2011_depot-placement_ts225_6 | depot-placement | 214 | 428 | 0 | 1 | 35897 | 0.16 | no | SAT / SAT | 300.7 / 300.6 | 1.03 | 1.00 |
| 2011_costas-array_16 | costas-array | 136 | 3808 | 13 | 14 | 3385861 | 1.47 | no | SAT / SAT | 110.0 / 235.1 | 2.26 | 1.61 |
| 2011_wwtpp-real_ex02840_2400_100 | wwtpp-real | 1116 | 854 | 20 | 1 | 77535 | 0.03 | no | UNSAT / UNSAT | 5.9 / 0.1 | 0.01 | 0.00 |
| 2019_rotating-workforce_Example1242 | rotating-workforce | 5658 | 9589 | 0 | 1 | 3092015 | 10.02 | yes | SAT / SAT | 4.9 / 15.0 | 3.76 | 1.00 |
| 2011_solbat_sb_13_13_5_3 | solbat | 7946 | 4598 | 66 | 1 | 5003513 | 2.27 | yes | SAT / SAT | 200.7 / 193.9 | 0.96 | 0.98 |
| 2026_sdn-chain_d26n600-5 | sdn-chain | 35415 | 7144 | 0 | 1 | 5000374 | 2.67 | yes | OPT / OPT | 8.8 / 11.3 | 1.25 | 1.00 |
| 2025_stripboard_stripboard_w20_h15_l7_c6_n24 | stripboard | 4184 | 5717 | 113 | 1 | 5003185 | 3.06 | yes | OPT / OPT | 8.4 / 241.2 | 15.39 | 30.52 |
| 2016_oocsp_racks_oocsp_racks_030_e6_cc | oocsp_racks | 12377 | 512 | 126 | 1 | 5004957 | 2.82 | yes | SAT / SAT | 2.9 / 4.2 | 1.26 | 0.37 |
| 2013_nonogram_dom_10 | nonogram | 3269 | 13048 | 4 | 2 | 164920 | 1.14 | no | SAT / SAT | 189.0 / 11.2 | 0.10 | 0.12 |
| 2020_soccer-computational_xIGData_24_24_16_1 | soccer-computational | 3771 | 11601 | 92 | 2 | 5000260 | 1.51 | yes | SAT / SAT | 59.0 / 12.2 | 0.25 | 0.32 |
| 2013_rubik_6-cube | rubik | 2052 | 6126 | 160 | 2 | 5000414 | 1.11 | yes | SAT / SAT | 54.2 / 6.6 | 0.14 | 0.18 |
| 2018_cargo_challenge25 | cargo | 4249 | 6597 | 572 | 1 | 5642480 | 1.73 | yes | OPT / OPT | 0.6 / 2.7 | 6.32 | 1.78 |
| 2021_ATSP_instance10_0p25 | ATSP | 2907 | 1721 | 1 | 1 | 5005710 | 2.20 | yes | OPT / OPT | 30.4 / 43.5 | 1.50 | 1.47 |
| 2024_monitor-placement-1id_igp_weight_based_rocketfuel_rf1755_real_hard | monitor-placement-1id | 1770 | 7047 | 4 | 2 | 1124892 | 0.20 | no | OPT / OPT | 1.6 / 7.0 | 4.14 | 2.59 |
| 2017_rcpsp-wet_j30_1_3-wet | rcpsp-wet | 189 | 1059 | 41 | 3 | 280253 | 0.12 | no | OPT / OPT | 53.9 / 36.8 | 0.72 | 0.81 |
| 2011_ship-schedule_4Ships | ship-schedule | 4135 | 4397 | 725 | 1 | 5002387 | 1.52 | yes | OPT / OPT | 0.5 / 2.0 | 4.86 | 1.00 |
| 2016_zephyrus_12__8__6__3 | zephyrus | 1415 | 5224 | 20 | 2 | 1492177 | 0.41 | no | OPT / OPT | 1.1 / 0.5 | 0.48 | 0.04 |
| 2013_league_model15-4-3 | league | 415 | 2306 | 15 | 3 | 229457 | 0.08 | no | OPT / OPT | 1.1 / 0.5 | 0.49 | 0.52 |
| 2024_word-equations_word_equations_02_track_8-int | word-equations | 16424 | 732 | 221 | 1 | 5000031 | 3.23 | yes | OPT / OPT | 1.4 / 4.3 | 2.48 | 0.70 |
| 2021_opt-cryptoanalysis_r4 | opt-cryptoanalysis | 4289 | 17156 | 1 | 2 | 153328 | 1.44 | no | OPT / OPT | 111.6 / 123.0 | 1.02 | 1.00 |
| 2024_network_50_cstr_MODEL2204190004 | network_50_cstr | 5773 | 25642 | 1920 | 4 | 4982555 | 10.00 | yes | OPT / OPT | 4.4 / 12.1 | 3.14 | 0.21 |
| 2014_rectangle-packing_rpp22_false | rectangle-packing | 20389 | 1618 | 14 | 1 | 5013062 | 3.54 | yes | SAT / SAT | 1.9 / 5.2 | 2.40 | 0.85 |
| 2025_mondoku_12-12-8 | mondoku | 4643 | 16935 | 327 | 2 | 5008693 | 1.79 | yes | OPT / OPT | 143.4 / 174.3 | 1.11 | 0.97 |
| 2026_community-detection-2021_rnd_n100_e5000_s100_d70_c4_p90 | community-detection-2021 | 5246 | 4458 | 73 | 1 | 5000041 | 5.38 | yes | OPT / OPT | 248.6 / 218.9 | 0.89 | 1.00 |
| 2016_java-auto-gen_binpack_11 | java-auto-gen | 2783 | 12129 | 11 | 3 | 5000277 | 1.59 | yes | OPT / OPT | 187.0 / 160.6 | 0.98 | 0.95 |
| 2020_stable-goods_s-d6 | stable-goods | 2286 | 18732 | 428 | 5 | 5000039 | 2.84 | yes | OPT / OPT | 62.5 / 28.5 | 0.56 | 0.55 |
| 2023_mrcpsp_j30_41_8 | mrcpsp | 63295 | 840 | 0 | 1 | 5009165 | 3.62 | yes | OPT / OPT | 30.7 / 36.1 | 1.11 | 1.00 |
| 2012_mspsp_hard_03 | mspsp | 20093 | 1274 | 7 | 1 | 5005672 | 2.93 | yes | OPT / OPT | 3.7 / 7.0 | 1.66 | 1.04 |
| 2020_pillars-and-planks_p-d2 | pillars-and-planks | 1988 | 7886 | 31 | 2 | 1021778 | 0.37 | no | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 1.16 | 1.07 |
| 2022_rotating-workforce-scheduling_rws-instance-e-100-s-2 | rotating-workforce-scheduling | 9734 | 4258 | 0 | 1 | 5000795 | 3.06 | yes | UNKNOWN / UNKNOWN | 300.2 / 300.2 | 0.95 | 0.94 |
| 2020_gbac_UD9-gbac | gbac | 44191 | 141 | 2 | 1 | 5016012 | 1.69 | yes | SAT / SAT | 300.2 / 300.3 | 0.85 | 0.90 |
| 2024_portal_small_3 | portal | 3169 | 28546 | 246 | 5 | 5003380 | 3.77 | yes | SAT / SAT | 300.1 / 300.1 | 1.15 | 1.01 |
| 2012_parity-learning_48_24_6.1 | parity-learning | 314 | 628 | 0 | 1 | 14922 | 0.01 | no | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 0.97 | 0.97 |
| 2021_vrp-submission_toy_D_2v_4l_w_reload | vrp-submission | 734 | 2878 | 20 | 2 | 749296 | 0.29 | no | TIMEOUT / TIMEOUT | 425.2 / 425.2 | 1.04 | - |
| 2012_amaze2_2012-03-15 | amaze2 | 57073 | 4723 | 6 | 1 | 5000081 | 1.86 | yes | UNKNOWN / UNKNOWN | 300.2 / 300.2 | 0.99 | 0.96 |
| 2020_cable_tree_wiring_A073 | cable_tree_wiring | 118219 | 54 | 2 | 1 | 5245944 | 5.53 | yes | SAT / SAT | 300.8 / 300.8 | 1.05 | 0.93 |
| 2019_stack-cuttingstock_d14 | stack-cuttingstock | 1394 | 7608 | 63 | 3 | 3346117 | 0.75 | no | SAT / SAT | 300.1 / 300.1 | 1.03 | 1.02 |
| 2018_train_instance.16 | train | 2344 | 1695 | 7 | 1 | 5001722 | 3.21 | yes | SAT / SAT | 300.1 / 300.1 | 1.09 | 0.91 |
| 2017_routing-flexible_routing_GCM_0006 | routing-flexible | 15035 | 1252 | 45 | 1 | 5005011 | 1.83 | yes | SAT / SAT | 300.1 / 300.1 | 1.00 | 0.71 |
| 2021_MZNC_connect_connect__0018 | MZNC_connect | 601 | 339 | 27 | 1 | 5949595 | 4.76 | yes | UNKNOWN / TIMEOUT | 355.5 / 425.2 | 1.46 | - |

Both complete: with a failed literal n=26 instr gm 0.986, probe CPU share of the run median 0.100; without n=5 instr gm 1.407, CPU share 0.100

### Cost classes, propagator runs per node (diag: classes, engine classes with the arity rule)

| class | off runs/node (median) | classes runs/node (median) | ratio gm | eff share off -> classes (median) | n |
|---|---|---|---|---|---|
| cheap | 674 [214, 1.9e+03] | 844 [364, 2.54e+03] | 1.554 | 0.114 -> 0.108 | 59 |
| row | 118 [36.6, 378] | 117 [30.6, 279] | 0.758 | 0.151 -> 0.165 | 53 |
| learned_row | 22.8 [1.24, 277] | 5.39 [1.11, 32.4] | 0.292 | 0.001 -> 0.000 | 37 |
| global | 4.15 [2.71, 16.3] | 1.42 [0.579, 8.41] | 0.420 | 0.284 -> 0.292 | 33 |

Per instance, classes against off: global runs per node, cheap runs per node, instructions per node, nodes

| instance | family | global runs/node off -> cls | cheap runs/node off -> cls | instr/node ratio | status off / cls | instr ratio | nodes ratio |
|---|---|---|---|---|---|---|---|
| 2025_products-and-shelves_ps-25-01 | products-and-shelves | 0.0 -> 0.0 | 196 -> 294 | 1.17 | SAT / SAT | 0.85 | 0.73 |
| 2025_atsp_instance11_0p25 | atsp | 0.0 -> 0.0 | 674 -> 1509 | 1.05 | SAT / OPT | 0.60 | 0.57 |
| 2023_sudoku_fixed_sudoku_p20 | sudoku_fixed | 75.6 -> 70.7 | 1860 -> 2776 | 1.02 | SAT / UNKNOWN | 1.09 | 1.07 |
| 2023_kidney-exchange_3_20_0.30_4 | kidney-exchange | 2.7 -> 1.1 | 510 -> 1120 | 0.31 | SAT / SAT | 0.57 | 1.87 |
| 2023_evm-super-compilation_isolated_block_6_0_input | evm-super-compilation | 3.4 -> 0.3 | 1069 -> 1129 | 0.67 | SAT / OPT | 0.70 | 1.04 |
| 2021_perfect_square_195 | perfect_square | 1.6 -> 1.2 | 115 -> 193 | 0.95 | UNKNOWN / UNKNOWN | 0.89 | 0.94 |
| 2021_pentominoes-zayenz_size_10_tiles_10_seed_17_strategy_target | pentominoes-zayenz | 16.7 -> 15.4 | 58 -> 83 | 1.01 | UNKNOWN / UNKNOWN | 1.02 | 1.01 |
| 2019_fox-geese-corn_foxgeesecorn_54 | fox-geese-corn | 0.0 -> 0.0 | 887 -> 1173 | 1.00 | SAT / SAT | 1.14 | 1.14 |
| 2018_seat-moving_sm-20-20-00 | seat-moving | 2.8 -> 0.5 | 1899 -> 2427 | 0.99 | SAT / OPT | 0.06 | 0.07 |
| 2017_steelmillslab_bench_13_0 | steelmillslab | 0.0 -> 0.0 | 2468 -> 3242 | 0.96 | OPT / SAT | 3.07 | 3.19 |
| 2017_mario_mario_medium_1 | mario | 3.8 -> 1.4 | 642 -> 1177 | 1.09 | SAT / SAT | 1.01 | 0.92 |
| 2017_ma-path-finding_ins_g16_p10_a20 | ma-path-finding | 14.2 -> 8.0 | 17566 -> 246154 | 3.13 | OPT / SAT | 1.55 | 0.50 |
| 2016_maximum-dag_25_06 | maximum-dag | 0.0 -> 0.0 | 268 -> 399 | 1.19 | OPT / SAT | 2.17 | 1.81 |
| 2016_elitserien_handball20 | elitserien | 82.5 -> 35.4 | 1674 -> 2080 | 0.82 | OPT / OPT | 0.94 | 1.14 |
| 2015_p1f_15 | p1f | 20.9 -> 15.2 | 724 -> 786 | 0.87 | UNSAT / UNSAT | 0.81 | 0.94 |
| 2013_pentominoes-int_04 | pentominoes-int | 25.5 -> 23.9 | 14 -> 30 | 1.16 | SAT / UNKNOWN | 1.50 | 1.29 |
| 2013_l2p_l2p2 | l2p | 0.0 -> 0.1 | 649 -> 634 | 0.55 | SAT / OPT | 0.29 | 0.53 |
| 2013_ghoulomb_4-9-10 | ghoulomb | 3.2 -> 1.2 | 99 -> 286 | 0.32 | SAT / OPT | 0.43 | 1.35 |
| 2012_filters_ewf_1_1 | filters | 3.8 -> 0.8 | 620 -> 839 | 0.96 | OPT / SAT | 1.46 | 1.52 |
| 2011_pentominoes_07 | pentominoes | 19.4 -> 17.8 | 49 -> 102 | 0.98 | SAT / UNKNOWN | 1.39 | 1.41 |
| 2011_depot-placement_ts225_6 | depot-placement | 1.9 -> 0.7 | 114 -> 176 | 0.24 | SAT / OPT | 0.19 | 0.78 |
| 2011_costas-array_16 | costas-array | 23.2 -> 8.4 | 136 -> 517 | 0.59 | SAT / UNKNOWN | 2.40 | 4.06 |
| 2011_wwtpp-real_ex02840_2400_100 | wwtpp-real | 0.0 -> 0.0 | 1056 -> 1325 | 1.36 | UNSAT / UNSAT | 1.31 | 0.97 |
| 2019_rotating-workforce_Example1242 | rotating-workforce | 7.5 -> 5.8 | 142 -> 369 | 0.85 | SAT / SAT | 41.45 | 48.49 |
| 2011_solbat_sb_13_13_5_3 | solbat | 0.0 -> 0.0 | 2130 -> 2520 | 0.79 | SAT / SAT | 0.59 | 0.75 |
| 2026_sdn-chain_d26n600-5 | sdn-chain | 0.0 -> 0.0 | 349 -> 460 | 1.51 | OPT / OPT | 15.59 | 10.31 |
| 2025_stripboard_stripboard_w20_h15_l7_c6_n24 | stripboard | 2.6 -> 0.5 | 363 -> 586 | 0.23 | OPT / OPT | 0.89 | 3.92 |
| 2016_oocsp_racks_oocsp_racks_030_e6_cc | oocsp_racks | 0.0 -> 0.0 | 1885 -> 2263 | 0.78 | SAT / SAT | 9.86 | 12.66 |
| 2013_nonogram_dom_10 | nonogram | 22.2 -> 17.2 | 414 -> 573 | 1.03 | SAT / SAT | 1.12 | 1.09 |
| 2020_soccer-computational_xIGData_24_24_16_1 | soccer-computational | 0.1 -> 0.0 | 214 -> 254 | 0.72 | SAT / SAT | 0.26 | 0.36 |
| 2013_rubik_6-cube | rubik | 0.0 -> 0.0 | 3680 -> 2756 | 0.75 | SAT / SAT | 0.27 | 0.35 |
| 2018_cargo_challenge25 | cargo | 0.4 -> 0.2 | 73 -> 85 | 0.94 | OPT / OPT | 1.29 | 1.38 |
| 2021_ATSP_instance10_0p25 | ATSP | 0.0 -> 0.0 | 1065 -> 1372 | 0.92 | OPT / OPT | 0.78 | 0.85 |
| 2024_monitor-placement-1id_igp_weight_based_rocketfuel_rf1755_real_hard | monitor-placement-1id | 0.0 -> 0.0 | 757 -> 1054 | 1.23 | OPT / OPT | 1.71 | 1.39 |
| 2017_rcpsp-wet_j30_1_3-wet | rcpsp-wet | 7.9 -> 1.7 | 344 -> 364 | 0.41 | OPT / OPT | 0.40 | 0.98 |
| 2011_ship-schedule_4Ships | ship-schedule | 0.0 -> 0.0 | 953 -> 978 | 0.99 | OPT / OPT | 0.99 | 1.00 |
| 2016_zephyrus_12__8__6__3 | zephyrus | 0.0 -> 0.0 | 39 -> 178 | 2.02 | OPT / OPT | 0.21 | 0.10 |
| 2013_league_model15-4-3 | league | 0.0 -> 0.0 | 324 -> 322 | 0.85 | OPT / OPT | 0.41 | 0.49 |
| 2024_word-equations_word_equations_02_track_8-int | word-equations | 0.0 -> 0.0 | 3190 -> 5062 | 1.36 | OPT / OPT | 1.15 | 0.84 |
| 2021_opt-cryptoanalysis_r4 | opt-cryptoanalysis | 16.3 -> 10.7 | 149 -> 327 | 0.88 | OPT / OPT | 1.95 | 2.23 |
| 2024_network_50_cstr_MODEL2204190004 | network_50_cstr | 0.0 -> 0.0 | 127 -> 170 | 0.98 | OPT / OPT | 1.00 | 1.02 |
| 2014_rectangle-packing_rpp22_false | rectangle-packing | 2.7 -> 0.6 | 3574 -> 5447 | 0.96 | SAT / SAT | 2.30 | 2.41 |
| 2025_mondoku_12-12-8 | mondoku | 4.3 -> 1.9 | 210 -> 215 | 0.80 | OPT / OPT | 0.39 | 0.49 |
| 2026_community-detection-2021_rnd_n100_e5000_s100_d70_c4_p90 | community-detection-2021 | 1.9 -> 0.8 | 592 -> 574 | 0.32 | OPT / OPT | 0.47 | 1.47 |
| 2016_java-auto-gen_binpack_11 | java-auto-gen | 1.2 -> 0.2 | 2051 -> 2540 | 1.09 | OPT / OPT | 1.20 | 1.10 |
| 2020_stable-goods_s-d6 | stable-goods | 0.0 -> 0.0 | 931 -> 1341 | 1.24 | OPT / OPT | 0.87 | 0.71 |
| 2023_mrcpsp_j30_41_8 | mrcpsp | 0.0 -> 0.0 | 4751 -> 5573 | 0.89 | OPT / OPT | 1.51 | 1.70 |
| 2012_mspsp_hard_03 | mspsp | 7.7 -> 2.0 | 1981 -> 3278 | 1.07 | OPT / OPT | 2.20 | 2.06 |
| 2020_pillars-and-planks_p-d2 | pillars-and-planks | 3.9 -> 0.5 | 725 -> 839 | 0.99 | UNKNOWN / UNKNOWN | 1.13 | 1.14 |
| 2022_rotating-workforce-scheduling_rws-instance-e-100-s-2 | rotating-workforce-scheduling | 4.1 -> 3.9 | 589 -> 737 | 1.01 | UNKNOWN / UNKNOWN | 1.01 | 1.00 |
| 2020_gbac_UD9-gbac | gbac | 6.1 -> 3.0 | 1984 -> 2669 | 0.97 | SAT / SAT | 0.97 | 0.99 |
| 2024_portal_small_3 | portal | 0.0 -> 0.0 | 1127 -> 844 | 6.78 | SAT / SAT | 2.06 | 0.30 |
| 2012_parity-learning_48_24_6.1 | parity-learning | 0.0 -> 0.0 | 410 -> 530 | 0.91 | UNKNOWN / UNKNOWN | 0.96 | 1.06 |
| 2012_amaze2_2012-03-15 | amaze2 | 0.0 -> 0.0 | 10127 -> 13848 | 1.30 | UNKNOWN / UNKNOWN | 1.02 | 0.79 |
| 2020_cable_tree_wiring_A073 | cable_tree_wiring | 4.7 -> 1.4 | 6485 -> 39243 | 1.18 | SAT / SAT | 0.52 | 0.44 |
| 2019_stack-cuttingstock_d14 | stack-cuttingstock | 0.0 -> 0.0 | 444 -> 809 | 0.53 | SAT / SAT | 0.80 | 1.49 |
| 2018_train_instance.16 | train | 0.0 -> 0.0 | 1674 -> 11445 | 2.06 | SAT / SAT | 1.26 | 0.61 |
| 2017_routing-flexible_routing_GCM_0006 | routing-flexible | 0.0 -> 0.0 | 4935 -> 7400 | 0.96 | SAT / SAT | 1.02 | 1.07 |
| 2021_MZNC_connect_connect__0018 | MZNC_connect | 0.0 -> 0.0 | 35901 -> 25721 | 0.70 | UNKNOWN / UNKNOWN | 1.08 | 1.53 |

## with proof

| arm | complete | of which verified |
|---|---|---|
| off | 23 | 23 |
| offb | 24 | 24 |
| root | 24 | 24 |
| rec | 29 | 27 |
| cls | 21 | 21 |
| prb | 23 | 23 |

Both arms complete:

| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm |
|---|---|---|---|---|---|---|---|---|---|
| off-b vs off (NOISE) | 23 | 23 | 1.020 | [0.990, 1.059] | 1.000 | [1.000, 1.000] | 1.000 | [1.000, 1.000] | 1.000 |
| root vs off | 21 | 3 | 0.875 | [0.675, 1.143] | 0.884 | [0.688, 1.143] | 0.877 | [0.659, 1.139] | 1.008 |
| rec vs off | 18 | 1 | 0.940 | [0.568, 1.568] | 0.934 | [0.575, 1.532] | 1.000 | [0.603, 1.693] | 0.935 |
| rec vs off-b | 19 | 1 | 0.918 | [0.586, 1.528] | 0.929 | [0.600, 1.517] | 0.990 | [0.630, 1.646] | 0.938 |
| classes vs off | 19 | 1 | 0.935 | [0.625, 1.470] | 0.914 | [0.630, 1.382] | 1.012 | [0.660, 1.608] | 0.904 |
| classes vs off-b | 19 | 1 | 0.919 | [0.607, 1.432] | 0.914 | [0.630, 1.382] | 1.012 | [0.660, 1.608] | 0.904 |
| probe vs off | 20 | 5 | 0.780 | [0.404, 1.357] | 0.810 | [0.416, 1.395] | 0.396 | [0.128, 0.838] | 2.043 |
| probe vs off-b | 21 | 5 | 0.769 | [0.404, 1.338] | 0.816 | [0.427, 1.392] | 0.413 | [0.142, 0.856] | 1.976 |

Neither arm complete (instructions per node, nodes reached):

| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |
|---|---|---|---|---|---|
| off-b vs off (NOISE) | 36 | 1.003 | [0.997, 1.010] | 1.011 | 0/0/22 |
| root vs off | 34 | 1.063 | [0.973, 1.183] | 0.959 | 7/7/6 |
| rec vs off | 26 | 1.021 | [0.923, 1.140] | 0.996 | 8/5/3 |
| rec vs off-b | 26 | 1.020 | [0.924, 1.134] | 0.981 | 8/5/3 |
| classes vs off | 35 | 1.008 | [0.885, 1.168] | 1.000 | 9/3/9 |
| classes vs off-b | 34 | 1.021 | [0.891, 1.203] | 0.983 | 9/3/8 |
| probe vs off | 34 | 1.051 | [1.006, 1.107] | 0.984 | 4/3/14 |
| probe vs off-b | 34 | 1.050 | [1.007, 1.102] | 0.970 | 4/3/14 |

### Minimisation, what the rule does (diag: minimise), per instance with >= 100 learned clauses

| arm | n | width before (lits/clause) | shortened share | removed per clause | removed share of lits | minimise CPU s | CPU share of wall | learned LBD<=6 share | width>=16 share |
|---|---|---|---|---|---|---|---|---|---|
| off | 57 | 34.3 [22.2, 67.3] | 0 [0, 0] | 0 [0, 0] | 0 [0, 0] | 0.027 [0.004, 0.078] | 0.00023 [9.51e-05, 0.000334] | 0.14 [0.0714, 0.297] | 0.77 [0.524, 0.923] |
| root | 57 | 31.8 [18.1, 58.3] | 0.369 [0.082, 0.675] | 1.02 [0.262, 2.27] | 0.0308 [0.00909, 0.0921] | 0.062 [0.013, 0.138] | 0.00046 [0.000206, 0.000683] | 0.154 [0.0839, 0.401] | 0.717 [0.39, 0.894] |
| rec | 57 | 31.8 [19.2, 58.2] | 0.79 [0.627, 0.894] | 5.07 [2.45, 13.8] | 0.208 [0.0961, 0.319] | 1.61 [0.48, 3.45] | 0.00934 [0.00527, 0.0198] | 0.168 [0.0766, 0.341] | 0.657 [0.299, 0.889] |

Per instance, rec against off (both complete or both not): the share of literals removed against the instructions ratio

| instance | family | removed share | shortened share | rec CPU share | status off / rec | wall off / rec | instr ratio | nodes ratio |
|---|---|---|---|---|---|---|---|---|
| 2025_products-and-shelves_ps-25-01 | products-and-shelves | 0.318 | 0.961 | 0.026 | SAT / OPT | 300.2 / 240.2 | 0.84 | 1.04 |
| 2025_atsp_instance11_0p25 | atsp | 0.134 | 0.858 | 0.039 | SAT / SAT | 300.9 / 300.6 | 1.08 | 0.60 |
| 2023_sudoku_fixed_sudoku_p20 | sudoku_fixed | 0.730 | 0.984 | 0.020 | UNKNOWN / UNKNOWN | 300.2 / 300.2 | 0.90 | 0.88 |
| 2023_kidney-exchange_3_20_0.30_4 | kidney-exchange | 0.486 | 0.953 | 0.023 | SAT / SAT | 300.1 / 300.1 | 0.81 | 1.31 |
| 2023_evm-super-compilation_isolated_block_6_0_input | evm-super-compilation | 0.180 | 0.790 | 0.014 | SAT / OPT | 300.1 / 250.2 | 0.99 | 1.00 |
| 2021_perfect_square_195 | perfect_square | 0.045 | 0.378 | 0.002 | UNKNOWN / UNKNOWN | 300.1 / 300.2 | 1.04 | 0.99 |
| 2021_pentominoes-zayenz_size_10_tiles_10_seed_17_strategy_target | pentominoes-zayenz | 0.357 | 0.894 | 0.002 | UNKNOWN / SAT | 300.5 / 173.5 | 0.59 | 0.59 |
| 2019_fox-geese-corn_foxgeesecorn_54 | fox-geese-corn | 0.244 | 0.866 | 0.005 | SAT / SAT | 300.1 / 300.1 | 1.09 | 0.96 |
| 2018_seat-moving_sm-20-20-00 | seat-moving | 0.101 | 0.772 | 0.009 | SAT / SAT | 300.1 / 300.1 | 1.16 | 1.21 |
| 2017_steelmillslab_bench_13_0 | steelmillslab | 0.089 | 0.688 | 0.053 | OPT / OPT | 242.5 / 177.6 | 0.67 | 0.89 |
| 2017_mario_mario_medium_1 | mario | 0.380 | 0.973 | 0.061 | SAT / SAT | 300.1 / 300.1 | 0.99 | 0.77 |
| 2017_ma-path-finding_ins_g16_p10_a20 | ma-path-finding | 0.502 | 0.481 | 0.003 | SAT / SAT | 304.5 / 302.0 | 0.96 | - |
| 2016_maximum-dag_25_06 | maximum-dag | 0.106 | 0.824 | 0.008 | SAT / OPT | 300.1 / 78.8 | 0.31 | 0.41 |
| 2016_elitserien_handball20 | elitserien | 0.133 | 0.736 | 0.016 | SAT / SAT | 300.3 / 300.2 | 0.99 | 1.42 |
| 2015_p1f_15 | p1f | 0.226 | 0.624 | 0.007 | UNKNOWN / UNKNOWN | 300.2 / 300.2 | 0.92 | 0.95 |
| 2013_pentominoes-int_04 | pentominoes-int | 0.354 | 0.654 | 0.011 | UNKNOWN / SAT | 301.9 / 185.6 | 0.62 | 0.71 |
| 2013_l2p_l2p2 | l2p | 0.253 | 0.906 | 0.011 | SAT / UNKNOWN | 300.3 / 300.2 | 1.09 | 0.87 |
| 2013_ghoulomb_4-9-10 | ghoulomb | 0.602 | 0.977 | 0.006 | SAT / SAT | 300.1 / 300.2 | 1.08 | 1.03 |
| 2012_filters_ewf_1_1 | filters | 0.273 | 0.794 | 0.005 | SAT / OPT | 300.1 / 263.6 | 0.85 | 0.84 |
| 2011_pentominoes_07 | pentominoes | 0.186 | 0.809 | 0.003 | UNKNOWN / UNKNOWN | 300.4 / 300.4 | 1.16 | 1.11 |
| 2011_depot-placement_ts225_6 | depot-placement | 0.296 | 0.948 | 0.019 | SAT / OPT | 300.5 / 199.8 | 0.64 | 1.94 |
| 2011_costas-array_16 | costas-array | 0.581 | 0.961 | 0.009 | SAT / UNKNOWN | 161.7 / 300.1 | 1.55 | 1.23 |
| 2011_wwtpp-real_ex02840_2400_100 | wwtpp-real | 0.379 | 0.890 | 0.003 | UNSAT / UNSAT | 14.6 / 20.8 | 1.42 | 1.34 |
| 2019_rotating-workforce_Example1242 | rotating-workforce | 0.233 | 0.902 | 0.028 | SAT / UNKNOWN | 9.9 / 300.2 | 28.23 | 23.82 |
| 2011_solbat_sb_13_13_5_3 | solbat | 0.097 | 0.532 | 0.030 | UNKNOWN / SAT | 300.1 / 21.7 | 0.07 | 0.10 |
| 2026_sdn-chain_d26n600-5 | sdn-chain | 0.029 | 0.768 | 0.066 | OPT / SAT | 21.0 / 300.3 | 14.61 | 7.91 |
| 2025_stripboard_stripboard_w20_h15_l7_c6_n24 | stripboard | 0.253 | 0.629 | 0.006 | OPT / OPT | 33.0 / 59.0 | 1.59 | 2.67 |
| 2016_oocsp_racks_oocsp_racks_030_e6_cc | oocsp_racks | 0.225 | 0.860 | 0.020 | SAT / SAT | 7.0 / 157.6 | 20.55 | 27.07 |
| 2013_nonogram_dom_10 | nonogram | 0.085 | 0.627 | 0.008 | UNKNOWN / SAT | 300.1 / 157.3 | 0.53 | 0.58 |
| 2020_soccer-computational_xIGData_24_24_16_1 | soccer-computational | 0.055 | 0.535 | 0.020 | SAT / SAT | 170.7 / 15.8 | 0.11 | 0.14 |
| 2013_rubik_6-cube | rubik | 0.168 | 0.618 | 0.006 | SAT / SAT | 89.6 / 86.6 | 1.04 | 1.04 |
| 2018_cargo_challenge25 | cargo | 0.319 | 0.913 | 0.007 | OPT / OPT | 1.3 / 1.4 | 1.15 | 1.19 |
| 2021_ATSP_instance10_0p25 | ATSP | 0.049 | 0.567 | 0.009 | OPT / SAT | 128.1 / 300.3 | 2.79 | 1.48 |
| 2024_monitor-placement-1id_igp_weight_based_rocketfuel_rf1755_real_hard | monitor-placement-1id | 0.091 | 0.754 | 0.016 | OPT / OPT | 3.9 / 5.7 | 1.48 | 1.38 |
| 2017_rcpsp-wet_j30_1_3-wet | rcpsp-wet | 0.193 | 0.829 | 0.007 | OPT / OPT | 92.6 / 27.3 | 0.33 | 0.52 |
| 2016_zephyrus_12__8__6__3 | zephyrus | 0.088 | 0.379 | 0.025 | OPT / OPT | 2.5 / 0.7 | 0.26 | 0.15 |
| 2013_league_model15-4-3 | league | 0.139 | 0.702 | 0.022 | OPT / OPT | 2.2 / 0.8 | 0.37 | 0.42 |
| 2024_word-equations_word_equations_02_track_8-int | word-equations | 0.196 | 0.091 | 0.000 | OPT / OPT | 4.3 / 4.3 | 1.00 | 1.00 |
| 2021_opt-cryptoanalysis_r4 | opt-cryptoanalysis | 0.152 | 0.962 | 0.005 | SAT / OPT | 300.1 / 253.5 | 0.79 | 0.83 |
| 2024_network_50_cstr_MODEL2204190004 | network_50_cstr | 0.391 | 0.475 | 0.001 | OPT / OPT | 112.8 / 189.5 | 1.69 | 1.14 |
| 2014_rectangle-packing_rpp22_false | rectangle-packing | 0.025 | 0.202 | 0.006 | SAT / SAT | 4.2 / 4.2 | 0.99 | 1.01 |
| 2025_mondoku_12-12-8 | mondoku | 0.071 | 0.447 | 0.016 | OPT / SAT | 297.6 / 300.2 | 0.89 | 0.78 |
| 2026_community-detection-2021_rnd_n100_e5000_s100_d70_c4_p90 | community-detection-2021 | 0.544 | 0.968 | 0.018 | SAT / SAT | 300.2 / 300.1 | 0.97 | 1.09 |
| 2016_java-auto-gen_binpack_11 | java-auto-gen | 0.208 | 0.844 | 0.014 | SAT / OPT | 300.1 / 132.6 | 0.47 | 0.48 |
| 2020_stable-goods_s-d6 | stable-goods | 0.398 | 0.961 | 0.021 | OPT / OPT | 134.5 / 62.4 | 0.45 | 0.53 |
| 2023_mrcpsp_j30_41_8 | mrcpsp | 0.330 | 0.918 | 0.004 | OPT / OPT | 55.3 / 131.4 | 2.12 | 2.41 |
| 2012_mspsp_hard_03 | mspsp | 0.368 | 0.758 | 0.003 | OPT / OPT | 7.8 / 7.8 | 0.99 | 1.03 |
| 2020_pillars-and-planks_p-d2 | pillars-and-planks | 0.224 | 0.780 | 0.011 | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 0.96 | 0.97 |
| 2022_rotating-workforce-scheduling_rws-instance-e-100-s-2 | rotating-workforce-scheduling | 0.000 | 0.003 | 0.006 | UNKNOWN / UNKNOWN | 301.0 / 300.6 | 1.01 | 1.00 |
| 2020_gbac_UD9-gbac | gbac | 0.143 | 0.875 | 0.028 | SAT / SAT | 301.1 / 300.9 | 0.95 | 0.89 |
| 2024_portal_small_3 | portal | 0.235 | 0.799 | 0.005 | SAT / UNKNOWN | 300.2 / 300.2 | 1.43 | 0.71 |
| 2012_parity-learning_48_24_6.1 | parity-learning | 0.087 | 0.693 | 0.011 | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 1.06 | 1.07 |
| 2021_vrp-submission_toy_D_2v_4l_w_reload | vrp-submission | 0.025 | 0.078 | 0.000 | SAT / SAT | 300.2 / 300.4 | 0.66 | 1.09 |
| 2012_amaze2_2012-03-15 | amaze2 | 0.096 | 0.673 | 0.005 | UNKNOWN / UNKNOWN | 300.3 / 300.4 | 0.99 | 0.93 |
| 2019_stack-cuttingstock_d14 | stack-cuttingstock | 0.064 | 0.701 | 0.009 | SAT / SAT | 300.1 / 300.1 | 1.29 | 1.31 |
| 2018_train_instance.16 | train | 0.271 | 0.836 | 0.003 | SAT / SAT | 300.4 / 300.4 | 1.08 | 1.05 |
| 2017_routing-flexible_routing_GCM_0006 | routing-flexible | 0.255 | 0.862 | 0.014 | SAT / SAT | 300.5 / 300.6 | 1.09 | 1.08 |

### Probing, what the pass does (probe: census), every instance

| instance | family | candidates | probed | failed | passes | runs | CPU s | budget hit | status off / prb | wall off / prb | instr ratio | nodes ratio |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2025_products-and-shelves_ps-25-01 | products-and-shelves | 19881 | 3723 | 442 | 1 | 5001605 | 2.60 | yes | SAT / SAT | 300.2 / 300.2 | 0.95 | 0.97 |
| 2025_atsp_instance11_0p25 | atsp | 5155 | 3852 | 2 | 1 | 5015363 | 2.27 | yes | SAT / SAT | 300.9 / 300.9 | 1.08 | 0.68 |
| 2023_sudoku_fixed_sudoku_p20 | sudoku_fixed | 338 | 3307 | 69 | 5 | 4030067 | 7.47 | no | UNKNOWN / UNKNOWN | 300.2 / 300.2 | 0.94 | 0.92 |
| 2023_kidney-exchange_3_20_0.30_4 | kidney-exchange | 527 | 2108 | 1 | 2 | 697560 | 0.35 | no | SAT / SAT | 300.1 / 300.1 | 0.97 | 0.95 |
| 2023_evm-super-compilation_isolated_block_6_0_input | evm-super-compilation | 3818 | 10762 | 236 | 2 | 5000579 | 3.16 | yes | SAT / UNKNOWN | 300.1 / 300.1 | 1.08 | 1.06 |
| 2021_perfect_square_195 | perfect_square | 1200 | 2400 | 0 | 1 | 127306 | 0.11 | no | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 1.03 | 1.03 |
| 2021_pentominoes-zayenz_size_10_tiles_10_seed_17_strategy_target | pentominoes-zayenz | 44797 | 690 | 0 | 1 | 8274 | 10.19 | yes | UNKNOWN / UNKNOWN | 300.5 / 300.4 | 1.08 | 1.03 |
| 2019_fox-geese-corn_foxgeesecorn_54 | fox-geese-corn | 226 | 827 | 17 | 2 | 61034 | 0.07 | no | SAT / SAT | 300.1 / 300.1 | 1.25 | 1.07 |
| 2018_seat-moving_sm-20-20-00 | seat-moving | 8084 | 2362 | 240 | 1 | 5002947 | 2.37 | yes | SAT / OPT | 300.1 / 255.9 | 0.88 | 0.89 |
| 2017_steelmillslab_bench_13_0 | steelmillslab | 24529 | 11 | 6 | 1 | 5596960 | 6.32 | yes | OPT / OPT | 242.5 / 270.9 | 1.03 | 1.00 |
| 2017_mario_mario_medium_1 | mario | 2077 | 11265 | 84 | 3 | 5000153 | 6.16 | yes | SAT / SAT | 300.1 / 300.1 | 1.00 | 0.67 |
| 2017_ma-path-finding_ins_g16_p10_a20 | ma-path-finding | 239377 | 4362 | 2137 | 1 | 2598180 | 11.40 | yes | SAT / SAT | 304.5 / 301.6 | 0.97 | - |
| 2016_maximum-dag_25_06 | maximum-dag | 240 | 480 | 0 | 1 | 15977 | 0.01 | no | SAT / SAT | 300.1 / 300.1 | 1.04 | 1.03 |
| 2016_elitserien_handball20 | elitserien | 10883 | 4844 | 36 | 1 | 5003581 | 6.51 | yes | SAT / SAT | 300.3 / 300.6 | 0.96 | 1.19 |
| 2015_p1f_15 | p1f | 9674 | 32498 | 1208 | 2 | 1833870 | 4.63 | no | UNKNOWN / UNKNOWN | 300.2 / 300.3 | 0.83 | 0.88 |
| 2013_pentominoes-int_04 | pentominoes-int | 296883 | 44 | 1 | 1 | 1304 | 11.46 | yes | UNKNOWN / UNKNOWN | 301.9 / 301.7 | 1.05 | 1.09 |
| 2013_l2p_l2p2 | l2p | 4323 | 16378 | 190 | 2 | 3419959 | 1.51 | no | SAT / SAT | 300.3 / 300.3 | 1.03 | 1.01 |
| 2013_ghoulomb_4-9-10 | ghoulomb | 6 | 96 | 16 | 8 | 2199 | 0.01 | no | SAT / SAT | 300.1 / 300.1 | 1.03 | 1.01 |
| 2012_filters_ewf_1_1 | filters | 646 | 1799 | 314 | 2 | 2684147 | 2.38 | no | SAT / OPT | 300.1 / 289.1 | 0.97 | 0.95 |
| 2011_pentominoes_07 | pentominoes | 28866 | 794 | 0 | 1 | 9287 | 10.32 | yes | UNKNOWN / UNKNOWN | 300.4 / 300.4 | 1.14 | 1.10 |
| 2011_depot-placement_ts225_6 | depot-placement | 214 | 428 | 0 | 1 | 35897 | 0.15 | no | SAT / SAT | 300.5 / 300.6 | 1.05 | 1.00 |
| 2011_costas-array_16 | costas-array | 136 | 3808 | 13 | 14 | 3385861 | 1.47 | no | SAT / UNKNOWN | 161.7 / 300.1 | 1.62 | 1.39 |
| 2011_wwtpp-real_ex02840_2400_100 | wwtpp-real | 1116 | 854 | 20 | 1 | 77535 | 0.06 | no | UNSAT / UNSAT | 14.6 / 0.1 | 0.01 | 0.00 |
| 2019_rotating-workforce_Example1242 | rotating-workforce | 5658 | 9622 | 0 | 1 | 3106963 | 10.01 | yes | SAT / SAT | 9.9 / 19.8 | 2.62 | 1.00 |
| 2011_solbat_sb_13_13_5_3 | solbat | 7946 | 4598 | 66 | 1 | 5003513 | 2.70 | yes | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 0.95 | 0.94 |
| 2026_sdn-chain_d26n600-5 | sdn-chain | 35415 | 7144 | 0 | 1 | 5000374 | 2.62 | yes | OPT / OPT | 21.0 / 23.5 | 1.11 | 1.00 |
| 2025_stripboard_stripboard_w20_h15_l7_c6_n24 | stripboard | 4184 | 5717 | 113 | 1 | 5003185 | 3.41 | yes | OPT / UNKNOWN | 33.0 / 300.1 | 7.39 | 14.18 |
| 2016_oocsp_racks_oocsp_racks_030_e6_cc | oocsp_racks | 12377 | 512 | 126 | 1 | 5004957 | 4.57 | yes | SAT / SAT | 7.0 / 7.3 | 0.97 | 0.37 |
| 2013_nonogram_dom_10 | nonogram | 3269 | 13048 | 4 | 2 | 164920 | 1.15 | no | UNKNOWN / SAT | 300.1 / 30.3 | 0.12 | 0.14 |
| 2020_soccer-computational_xIGData_24_24_16_1 | soccer-computational | 3771 | 11601 | 92 | 2 | 5000260 | 2.00 | yes | SAT / SAT | 170.7 / 42.6 | 0.25 | 0.32 |
| 2013_rubik_6-cube | rubik | 2052 | 6126 | 160 | 2 | 5000414 | 0.99 | yes | SAT / SAT | 89.6 / 7.9 | 0.13 | 0.18 |
| 2018_cargo_challenge25 | cargo | 4249 | 6099 | 564 | 1 | 3768858 | 10.65 | yes | OPT / OPT | 1.3 / 13.0 | 9.12 | 1.78 |
| 2021_ATSP_instance10_0p25 | ATSP | 2907 | 1721 | 1 | 1 | 5005710 | 2.25 | yes | OPT / OPT | 128.1 / 173.6 | 1.41 | 1.47 |
| 2024_monitor-placement-1id_igp_weight_based_rocketfuel_rf1755_real_hard | monitor-placement-1id | 1770 | 7047 | 4 | 2 | 1124892 | 0.22 | no | OPT / OPT | 3.9 / 16.6 | 4.18 | 2.59 |
| 2017_rcpsp-wet_j30_1_3-wet | rcpsp-wet | 189 | 1059 | 41 | 3 | 280253 | 0.18 | no | OPT / OPT | 92.6 / 63.4 | 0.76 | 0.81 |
| 2011_ship-schedule_4Ships | ship-schedule | 4135 | 4397 | 725 | 1 | 5002387 | 2.01 | yes | OPT / OPT | 1.9 / 3.6 | 2.58 | 1.00 |
| 2016_zephyrus_12__8__6__3 | zephyrus | 1415 | 5224 | 20 | 2 | 1492177 | 0.48 | no | OPT / OPT | 2.5 / 0.7 | 0.31 | 0.04 |
| 2013_league_model15-4-3 | league | 415 | 2306 | 15 | 3 | 229457 | 0.10 | no | OPT / OPT | 2.2 / 1.1 | 0.50 | 0.52 |
| 2024_word-equations_word_equations_02_track_8-int | word-equations | 16424 | 732 | 221 | 1 | 5000031 | 6.19 | yes | OPT / OPT | 4.3 / 9.0 | 1.93 | 0.70 |
| 2021_opt-cryptoanalysis_r4 | opt-cryptoanalysis | 4289 | 17156 | 1 | 2 | 153328 | 1.46 | no | SAT / SAT | 300.1 / 300.1 | 0.95 | 0.95 |
| 2024_network_50_cstr_MODEL2204190004 | network_50_cstr | 5773 | 15844 | 1685 | 3 | 2639439 | 10.01 | yes | OPT / OPT | 112.8 / 50.8 | 0.44 | 0.20 |
| 2014_rectangle-packing_rpp22_false | rectangle-packing | 20389 | 1618 | 14 | 1 | 5013062 | 3.64 | yes | SAT / SAT | 4.2 / 7.4 | 1.79 | 0.85 |
| 2025_mondoku_12-12-8 | mondoku | 4643 | 16935 | 327 | 2 | 5008693 | 2.40 | yes | OPT / SAT | 297.6 / 300.2 | 0.97 | 0.90 |
| 2026_community-detection-2021_rnd_n100_e5000_s100_d70_c4_p90 | community-detection-2021 | 5246 | 4458 | 73 | 1 | 5000041 | 6.50 | yes | SAT / SAT | 300.2 / 300.2 | 0.95 | 0.96 |
| 2016_java-auto-gen_binpack_11 | java-auto-gen | 2783 | 12129 | 11 | 3 | 5000277 | 1.74 | yes | SAT / SAT | 300.1 / 300.1 | 0.96 | 0.94 |
| 2020_stable-goods_s-d6 | stable-goods | 2286 | 18732 | 428 | 5 | 5000039 | 2.96 | yes | OPT / OPT | 134.5 / 65.5 | 0.54 | 0.55 |
| 2023_mrcpsp_j30_41_8 | mrcpsp | 63295 | 840 | 0 | 1 | 5009165 | 3.63 | yes | OPT / OPT | 55.3 / 58.0 | 1.07 | 1.00 |
| 2012_mspsp_hard_03 | mspsp | 20093 | 1274 | 7 | 1 | 5005672 | 2.33 | yes | OPT / OPT | 7.8 / 10.1 | 1.36 | 1.04 |
| 2020_pillars-and-planks_p-d2 | pillars-and-planks | 1988 | 7886 | 31 | 2 | 1021778 | 0.39 | no | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 1.18 | 1.16 |
| 2022_rotating-workforce-scheduling_rws-instance-e-100-s-2 | rotating-workforce-scheduling | 9734 | 4258 | 0 | 1 | 5000795 | 3.07 | yes | UNKNOWN / UNKNOWN | 301.0 / 300.7 | 1.05 | 1.01 |
| 2020_gbac_UD9-gbac | gbac | 44191 | 141 | 2 | 1 | 5016012 | 1.86 | yes | SAT / SAT | 301.1 / 301.0 | 1.01 | 1.00 |
| 2024_portal_small_3 | portal | 3169 | 28546 | 246 | 5 | 5003380 | 4.12 | yes | SAT / SAT | 300.2 / 300.2 | 1.02 | 0.93 |
| 2012_parity-learning_48_24_6.1 | parity-learning | 314 | 628 | 0 | 1 | 14922 | 0.01 | no | UNKNOWN / UNKNOWN | 300.1 / 300.1 | 1.03 | 1.03 |
| 2021_vrp-submission_toy_D_2v_4l_w_reload | vrp-submission | 734 | 2878 | 20 | 2 | 749296 | 0.46 | no | SAT / SAT | 300.2 / 300.2 | 0.92 | 1.00 |
| 2012_amaze2_2012-03-15 | amaze2 | 57073 | 4723 | 6 | 1 | 5000081 | 1.80 | yes | UNKNOWN / UNKNOWN | 300.3 / 300.3 | 1.10 | 1.08 |
| 2020_cable_tree_wiring_A073 | cable_tree_wiring | 118219 | 53 | 1 | 1 | 3422510 | 36.11 | yes | UNKNOWN / UNKNOWN | 303.9 / 305.1 | 1.04 | - |
| 2019_stack-cuttingstock_d14 | stack-cuttingstock | 1394 | 7608 | 63 | 3 | 3346117 | 1.30 | no | SAT / SAT | 300.1 / 300.2 | 1.26 | 1.24 |
| 2018_train_instance.16 | train | 2344 | 1695 | 7 | 1 | 5001722 | 3.13 | yes | SAT / SAT | 300.4 / 300.4 | 1.04 | 0.95 |
| 2017_routing-flexible_routing_GCM_0006 | routing-flexible | 15035 | 1252 | 45 | 1 | 5005011 | 2.88 | yes | SAT / SAT | 300.5 / 300.5 | 1.27 | 0.85 |
| 2021_MZNC_connect_connect__0018 | MZNC_connect | 601 | 339 | 26 | 1 | 5949593 | 299.21 | no | UNKNOWN / UNKNOWN | 300.4 / 300.4 | 0.70 | 0.01 |

Both complete: with a failed literal n=17 instr gm 0.730, probe CPU share of the run median 0.197; without n=3 instr gm 1.460, CPU share 0.112

### Cost classes, propagator runs per node (diag: classes, engine classes with the arity rule)

| class | off runs/node (median) | classes runs/node (median) | ratio gm | eff share off -> classes (median) | n |
|---|---|---|---|---|---|
| cheap | 619 [214, 1.72e+03] | 757 [337, 2.27e+03] | 1.429 | 0.117 -> 0.114 | 58 |
| row | 112 [36.6, 384] | 108 [26.2, 279] | 0.755 | 0.153 -> 0.168 | 52 |
| learned_row | 31.8 [2.19, 216] | 5.88 [1.22, 27.4] | 0.305 | 0.002 -> 0.000 | 35 |
| global | 3.79 [2.45, 17.3] | 1.24 [0.533, 10.8] | 0.424 | 0.290 -> 0.275 | 32 |

Per instance, classes against off: global runs per node, cheap runs per node, instructions per node, nodes

| instance | family | global runs/node off -> cls | cheap runs/node off -> cls | instr/node ratio | status off / cls | instr ratio | nodes ratio |
|---|---|---|---|---|---|---|---|
| 2025_products-and-shelves_ps-25-01 | products-and-shelves | 0.0 -> 0.0 | 168 -> 246 | 1.22 | SAT / SAT | 0.98 | 0.80 |
| 2025_atsp_instance11_0p25 | atsp | 0.0 -> 0.0 | 396 -> 588 | 2.54 | SAT / SAT | 1.26 | 0.49 |
| 2023_sudoku_fixed_sudoku_p20 | sudoku_fixed | 73.9 -> 67.1 | 1719 -> 2417 | 0.91 | UNKNOWN / UNKNOWN | 0.90 | 0.99 |
| 2023_kidney-exchange_3_20_0.30_4 | kidney-exchange | 2.6 -> 1.1 | 471 -> 872 | 0.48 | SAT / SAT | 0.69 | 1.44 |
| 2023_evm-super-compilation_isolated_block_6_0_input | evm-super-compilation | 3.2 -> 0.3 | 984 -> 1042 | 0.77 | SAT / UNKNOWN | 0.90 | 1.18 |
| 2021_perfect_square_195 | perfect_square | 1.6 -> 1.2 | 63 -> 95 | 0.96 | UNKNOWN / UNKNOWN | 1.08 | 1.12 |
| 2021_pentominoes-zayenz_size_10_tiles_10_seed_17_strategy_target | pentominoes-zayenz | 17.3 -> 15.6 | 49 -> 69 | 0.95 | UNKNOWN / UNKNOWN | 1.01 | 1.06 |
| 2019_fox-geese-corn_foxgeesecorn_54 | fox-geese-corn | 0.0 -> 0.0 | 695 -> 1071 | 1.18 | SAT / SAT | 1.31 | 1.11 |
| 2018_seat-moving_sm-20-20-00 | seat-moving | 2.4 -> 0.5 | 1746 -> 2427 | 1.08 | SAT / OPT | 0.17 | 0.15 |
| 2017_steelmillslab_bench_13_0 | steelmillslab | 0.0 -> 0.0 | 2468 -> 2266 | 0.54 | OPT / SAT | 1.10 | 2.03 |
| 2017_mario_mario_medium_1 | mario | 3.4 -> 1.3 | 547 -> 993 | 1.04 | SAT / SAT | 0.96 | 0.92 |
| 2016_maximum-dag_25_06 | maximum-dag | 0.0 -> 0.0 | 260 -> 337 | 0.83 | SAT / SAT | 0.98 | 1.19 |
| 2016_elitserien_handball20 | elitserien | 74.1 -> 31.7 | 1391 -> 1859 | 0.64 | SAT / SAT | 0.82 | 1.27 |
| 2015_p1f_15 | p1f | 21.7 -> 15.5 | 663 -> 690 | 1.03 | UNKNOWN / UNKNOWN | 0.94 | 0.91 |
| 2013_pentominoes-int_04 | pentominoes-int | 25.9 -> 23.7 | 11 -> 15 | 0.98 | UNKNOWN / UNKNOWN | 1.02 | 1.03 |
| 2013_l2p_l2p2 | l2p | 0.0 -> 0.1 | 472 -> 616 | 1.10 | SAT / SAT | 0.95 | 0.87 |
| 2013_ghoulomb_4-9-10 | ghoulomb | 3.1 -> 1.2 | 81 -> 244 | 0.56 | SAT / SAT | 0.87 | 1.56 |
| 2012_filters_ewf_1_1 | filters | 3.8 -> 0.8 | 617 -> 723 | 0.67 | SAT / SAT | 0.77 | 1.15 |
| 2011_pentominoes_07 | pentominoes | 19.3 -> 18.0 | 43 -> 72 | 0.99 | UNKNOWN / UNKNOWN | 1.10 | 1.11 |
| 2011_depot-placement_ts225_6 | depot-placement | 1.9 -> 0.7 | 114 -> 176 | 0.31 | SAT / OPT | 0.24 | 0.78 |
| 2011_costas-array_16 | costas-array | 23.2 -> 8.4 | 136 -> 482 | 0.44 | SAT / UNKNOWN | 1.29 | 2.94 |
| 2011_wwtpp-real_ex02840_2400_100 | wwtpp-real | 0.0 -> 0.0 | 1056 -> 1325 | 1.23 | UNSAT / UNSAT | 1.18 | 0.97 |
| 2019_rotating-workforce_Example1242 | rotating-workforce | 7.5 -> 5.8 | 142 -> 356 | 0.95 | SAT / UNKNOWN | 26.41 | 27.85 |
| 2011_solbat_sb_13_13_5_3 | solbat | 0.0 -> 0.0 | 2075 -> 2541 | 0.90 | UNKNOWN / UNKNOWN | 0.92 | 1.03 |
| 2026_sdn-chain_d26n600-5 | sdn-chain | 0.0 -> 0.0 | 349 -> 388 | 1.54 | OPT / SAT | 14.56 | 9.42 |
| 2025_stripboard_stripboard_w20_h15_l7_c6_n24 | stripboard | 2.6 -> 0.5 | 363 -> 586 | 0.27 | OPT / OPT | 1.07 | 3.92 |
| 2016_oocsp_racks_oocsp_racks_030_e6_cc | oocsp_racks | 0.0 -> 0.0 | 1885 -> 2263 | 0.81 | SAT / SAT | 10.27 | 12.66 |
| 2013_nonogram_dom_10 | nonogram | 22.2 -> 17.3 | 385 -> 525 | 0.97 | UNKNOWN / UNKNOWN | 1.02 | 1.05 |
| 2020_soccer-computational_xIGData_24_24_16_1 | soccer-computational | 0.1 -> 0.0 | 214 -> 254 | 0.82 | SAT / SAT | 0.29 | 0.36 |
| 2013_rubik_6-cube | rubik | 0.0 -> 0.0 | 3680 -> 2756 | 0.76 | SAT / SAT | 0.27 | 0.35 |
| 2018_cargo_challenge25 | cargo | 0.4 -> 0.2 | 73 -> 85 | 0.98 | OPT / OPT | 1.36 | 1.38 |
| 2021_ATSP_instance10_0p25 | ATSP | 0.0 -> 0.0 | 1065 -> 1372 | 0.93 | OPT / OPT | 0.79 | 0.85 |
| 2024_monitor-placement-1id_igp_weight_based_rocketfuel_rf1755_real_hard | monitor-placement-1id | 0.0 -> 0.0 | 757 -> 1054 | 1.16 | OPT / OPT | 1.61 | 1.39 |
| 2017_rcpsp-wet_j30_1_3-wet | rcpsp-wet | 7.9 -> 1.7 | 344 -> 364 | 0.48 | OPT / OPT | 0.47 | 0.98 |
| 2011_ship-schedule_4Ships | ship-schedule | 0.0 -> 0.0 | 953 -> 978 | 1.00 | OPT / OPT | 1.00 | 1.00 |
| 2016_zephyrus_12__8__6__3 | zephyrus | 0.0 -> 0.0 | 39 -> 178 | 2.31 | OPT / OPT | 0.24 | 0.10 |
| 2013_league_model15-4-3 | league | 0.0 -> 0.0 | 324 -> 322 | 0.93 | OPT / OPT | 0.45 | 0.49 |
| 2024_word-equations_word_equations_02_track_8-int | word-equations | 0.0 -> 0.0 | 3190 -> 5062 | 1.54 | OPT / OPT | 1.30 | 0.84 |
| 2021_opt-cryptoanalysis_r4 | opt-cryptoanalysis | 16.0 -> 10.8 | 131 -> 207 | 0.94 | SAT / SAT | 0.91 | 0.96 |
| 2024_network_50_cstr_MODEL2204190004 | network_50_cstr | 0.0 -> 0.0 | 127 -> 170 | 0.60 | OPT / OPT | 0.61 | 1.02 |
| 2014_rectangle-packing_rpp22_false | rectangle-packing | 2.7 -> 0.6 | 3574 -> 5447 | 1.00 | SAT / SAT | 2.42 | 2.41 |
| 2025_mondoku_12-12-8 | mondoku | 4.3 -> 1.9 | 210 -> 215 | 0.87 | OPT / OPT | 0.43 | 0.49 |
| 2026_community-detection-2021_rnd_n100_e5000_s100_d70_c4_p90 | community-detection-2021 | 1.9 -> 0.7 | 462 -> 517 | 0.65 | SAT / SAT | 0.96 | 1.47 |
| 2016_java-auto-gen_binpack_11 | java-auto-gen | 1.1 -> 0.2 | 2007 -> 2349 | 1.04 | SAT / SAT | 0.95 | 0.91 |
| 2020_stable-goods_s-d6 | stable-goods | 0.0 -> 0.0 | 931 -> 1341 | 1.22 | OPT / OPT | 0.86 | 0.71 |
| 2023_mrcpsp_j30_41_8 | mrcpsp | 0.0 -> 0.0 | 4751 -> 5573 | 0.89 | OPT / OPT | 1.52 | 1.70 |
| 2012_mspsp_hard_03 | mspsp | 7.7 -> 2.0 | 1981 -> 3278 | 0.92 | OPT / OPT | 1.90 | 2.06 |
| 2020_pillars-and-planks_p-d2 | pillars-and-planks | 3.8 -> 0.5 | 665 -> 755 | 0.93 | UNKNOWN / UNKNOWN | 1.05 | 1.13 |
| 2022_rotating-workforce-scheduling_rws-instance-e-100-s-2 | rotating-workforce-scheduling | 4.4 -> 4.2 | 620 -> 758 | 1.08 | UNKNOWN / UNKNOWN | 1.14 | 1.05 |
| 2020_gbac_UD9-gbac | gbac | 5.2 -> 3.1 | 1568 -> 2274 | 1.36 | SAT / SAT | 0.96 | 0.70 |
| 2024_portal_small_3 | portal | 0.0 -> 0.0 | 1005 -> 826 | 5.42 | SAT / SAT | 1.90 | 0.35 |
| 2012_parity-learning_48_24_6.1 | parity-learning | 0.0 -> 0.0 | 357 -> 464 | 0.95 | UNKNOWN / UNKNOWN | 1.03 | 1.08 |
| 2021_vrp-submission_toy_D_2v_4l_w_reload | vrp-submission | 0.5 -> 0.3 | 11544 -> 22963 | 0.95 | SAT / SAT | 0.95 | 1.00 |
| 2012_amaze2_2012-03-15 | amaze2 | 0.0 -> 0.0 | 9398 -> 12191 | 1.16 | UNKNOWN / UNKNOWN | 1.02 | 0.88 |
| 2019_stack-cuttingstock_d14 | stack-cuttingstock | 0.0 -> 0.0 | 400 -> 695 | 0.79 | SAT / SAT | 1.22 | 1.54 |
| 2018_train_instance.16 | train | 0.0 -> 0.0 | 1575 -> 8267 | 1.48 | SAT / SAT | 1.13 | 0.77 |
| 2017_routing-flexible_routing_GCM_0006 | routing-flexible | 0.0 -> 0.0 | 4601 -> 7624 | 1.09 | SAT / SAT | 1.20 | 1.10 |
| 2021_MZNC_connect_connect__0018 | MZNC_connect | 0.0 -> 0.0 | 25798 -> 31328 | 0.94 | UNKNOWN / UNKNOWN | 0.94 | 1.00 |

