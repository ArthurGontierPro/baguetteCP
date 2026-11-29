#!/usr/bin/env bash
# D-0277: the ten tuning-set instances of D-0273/D-0275, proof, old and new interleaved.
# usage: mktune.sh ARM [NODES] > queue      (ARM B: 300 s runs; PB: probes at NODES)
ARM=$1; N=${2:-}
for id in 2021_flowshop-workers_5stat_ex3 2022_rotating-workforce-scheduling_rws-instance-e-80-s-1 \
  2021_MZNC_connect_connect__0083_02 2025_ihtc-2024-kletzander_i02 2020_minimal-decision-sets_cleve_train5 \
  2020_tower_challenge_tower_070_070_15_070-06 2016_java-auto-gen_routing_7 2018_test-scheduling_t30m10r3-15 \
  2023_speck-optimisation_hard_0 2026_orthorio_challenge_01; do
  case $ARM in
    PB) echo "$id PB base $N"; echo "$id PB m5 $N" ;;
    *) echo "$id $ARM base"; echo "$id $ARM new" ;;
  esac
done
