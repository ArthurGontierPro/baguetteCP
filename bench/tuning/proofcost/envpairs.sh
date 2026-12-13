#!/bin/bash
# agent-proofcost (D-0384). envpairs.sh OUT PAR MODE BIN LIST VAR=VALUE: each instance under BIN twice at the same time,
# A with the defaults and B with VAR=VALUE, at its node budget; KEEP=0; one round.
set -u
S=/cluster/arthur/baguette-results/proofcost/scripts
out=$1; par=$2; mode=$3; bin=$4; LIST=$5; kv=$6
mkdir -p "$out"; echo $$ > "$out/pid"
awk -F'\t' '{print $1, $4}' "$LIST" |
  xargs -P "$par" -L 1 bash -c 'id=$0; n=$1
    KEEP=0 '"$S"'/run1.sh '"$bin"' /scratch/arthur/proofcost/inst/$id.fzn '"$out"'/$id.A.r1 '"$mode"' 1200 BAGUETTE_NODE_LIMIT=$n > /dev/null &
    KEEP=0 '"$S"'/run1.sh '"$bin"' /scratch/arthur/proofcost/inst/$id.fzn '"$out"'/$id.B.r1 '"$mode"' 1200 BAGUETTE_NODE_LIMIT=$n '"$kv"' > /dev/null &
    wait'
touch "$out/DONE"
