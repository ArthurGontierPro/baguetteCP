#!/bin/bash
# agent-proofcost2 (D-0391), section 4 (a) and (b): each arm paired with `def` on sample22 at its node budgets, with the
# proof, three rounds, cycles by perf stat; the arms given run at the same time. gca.sh BIN OUTROOT ARM=PARAMS ...
# (e.g. o200=o=200). Each arm's pairs in OUTROOT/<arm>; side A is def (OCAMLRUNPARAM=v=0x400), side B the arm.
set -u
S=/cluster/arthur/baguette-results/proofcost2/scripts
bin=$1; root=$2; shift 2
mkdir -p "$root"; echo $$ > "$root/pid"
for a in "$@"; do
  n=${a%%=*}; p=${a#*=}
  EXTRA="OCAMLRUNPARAM=v=0x400" EXTRA_B="OCAMLRUNPARAM=$p,v=0x400" PERFSTAT=1 \
    $S/pairs.sh "$root/$n" 22 proof 3 "$bin" "$bin" /cluster/arthur/baguette-results/proofcost2/sample22.tsv > "$root/$n.log" 2>&1 &
done
wait
touch "$root/DONE"
