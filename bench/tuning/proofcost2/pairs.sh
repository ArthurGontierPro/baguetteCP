#!/bin/bash
# agent-proofcost2 (D-0391), after D-0384's pairs.sh. pairs.sh OUT PAR MODE REPS BIN_A BIN_B [LIST]: each instance of
# LIST (budget.tsv format) run under both binaries at the same time (one pair = two slots), REPS rounds, at its node
# budget; KEEP=0 (md5 kept). PERFSTAT=1 for cycles and instructions. Extra environment for both sides in EXTRA
# ("VAR=VALUE ..."), for side B alone in EXTRA_B. Pidfile OUT/pid.
set -u
S=/cluster/arthur/baguette-results/proofcost2/scripts
out=$1; par=$2; mode=$3; reps=$4; ba=$5; bb=$6; LIST=${7:-/cluster/arthur/baguette-results/proofcost2/budget.tsv}
inst=${INST:-/scratch/arthur/proofcost2/inst}
mkdir -p "$out"; echo $$ > "$out/pid"
export EXTRA=${EXTRA:-} EXTRA_B=${EXTRA_B:-}
for r in $(seq 1 "$reps"); do awk -F'\t' -v r=$r '{print $1, $4, r}' "$LIST"; done |
  xargs -P "$par" -L 1 bash -c 'id=$0; n=$1; r=$2; lim=(); [ "$n" != 0 ] && lim=(BAGUETTE_NODE_LIMIT=$n)
    KEEP=0 '"$S"'/run1.sh '"$ba"' '"$inst"'/$id.fzn '"$out"'/$id.A.r$r '"$mode"' ${TO:-1200} "${lim[@]}" $EXTRA > /dev/null &
    KEEP=0 '"$S"'/run1.sh '"$bb"' '"$inst"'/$id.fzn '"$out"'/$id.B.r$r '"$mode"' ${TO:-1200} "${lim[@]}" $EXTRA $EXTRA_B > /dev/null &
    wait'
touch "$out/DONE"
