#!/bin/bash
# agent-proofcost2 (D-0391), section 4 (c): the 21 instances series D-0389 refused with the proof, each arm paired with
# `def` at the series' settings (1 200 s, 16 GiB, MemoryMax=32G, --max-heap-mb 8192), one round, proofs deleted once
# hashed. gcc.sh BIN OUTROOT ARM=PARAMS ...; side A def, side B the arm, in OUTROOT/<arm>.
set -u
S=/cluster/arthur/baguette-results/proofcost2/scripts
bin=$1; root=$2; shift 2
mkdir -p "$root"; echo $$ > "$root/pid"
for a in "$@"; do
  n=${a%%=*}; p=${a#*=}
  INST=/scratch/arthur/proofcost2/inst_ref TO=1200 EXTRA="OCAMLRUNPARAM=v=0x400" EXTRA_B="OCAMLRUNPARAM=$p,v=0x400" \
    $S/pairs.sh "$root/$n" 21 proof 1 "$bin" "$bin" /cluster/arthur/baguette-results/proofcost2/refused21.tsv > "$root/$n.log" 2>&1 &
done
wait
touch "$root/DONE"
