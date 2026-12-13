#!/bin/bash
# agent-proofcost (D-0384). pairs.sh OUT PAR MODE REPS BIN_A BIN_B [LIST]: each instance of LIST (budget.tsv format) run
# under both binaries at the same time (one pair = two slots), REPS rounds, at its node budget; KEEP=0 (md5 kept).
set -u
S=/cluster/arthur/baguette-results/proofcost/scripts
out=$1; par=$2; mode=$3; reps=$4; ba=$5; bb=$6; LIST=${7:-/cluster/arthur/baguette-results/proofcost/budget.tsv}
mkdir -p "$out"; echo $$ > "$out/pid"
for r in $(seq 1 "$reps"); do awk -F'\t' -v r=$r '{print $1, $4, r}' "$LIST"; done |
  xargs -P "$par" -L 1 bash -c 'id=$0; n=$1; r=$2; lim=(); [ "$n" != 0 ] && lim=(BAGUETTE_NODE_LIMIT=$n)
    KEEP=0 '"$S"'/run1.sh '"$ba"' /scratch/arthur/proofcost/inst/$id.fzn '"$out"'/$id.A.r$r '"$mode"' ${TO:-1200} "${lim[@]}" > /dev/null &
    KEEP=0 '"$S"'/run1.sh '"$bb"' /scratch/arthur/proofcost/inst/$id.fzn '"$out"'/$id.B.r$r '"$mode"' ${TO:-1200} "${lim[@]}" > /dev/null &
    wait'
touch "$out/DONE"
