#!/bin/bash
# agent-proofcost2 (D-0391), after D-0384's batch.sh. A batch of run1.sh jobs, PAR at a time:
#   batch.sh BIN OUTDIR PAR MODES [VAR=VALUE ...]
# Reads LIST (default budget.tsv: id kind family N ...); MODES is "proof noproof" or one of them. Each job runs at
# BAGUETTE_NODE_LIMIT=N (no limit when N is 0) and timeout TO (default 1200). Pidfile OUTDIR/pid.
# The modes of one instance are interleaved (proof and noproof of an instance start next to each other).
set -u
S=/cluster/arthur/baguette-results/proofcost2/scripts
bin=$1; out=$2; par=$3; modes=$4; shift 4
mkdir -p "$out"; echo $$ > "$out/pid"
inst=${INST:-/scratch/arthur/proofcost2/inst}
LIST=${LIST:-/cluster/arthur/baguette-results/proofcost2/budget.tsv}
export EXTRA="$*"
awk -F'\t' -v ms="$modes" '{n=split(ms,M," "); for(i=1;i<=n;i++) print $1, $4, M[i]}' "$LIST" |
  xargs -P "$par" -L 1 bash -c 'id=$0; n=$1; m=$2
    lim=(); [ "$n" != 0 ] && lim=(BAGUETTE_NODE_LIMIT=$n)
    '"$S"'/run1.sh '"$bin"' '"$inst"'/$id.fzn '"$out"'/$id.$m $m ${TO:-1200} "${lim[@]}" $EXTRA > /dev/null' 
echo done > "$out/DONE"
