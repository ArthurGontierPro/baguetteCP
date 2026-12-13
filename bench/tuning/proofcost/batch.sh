#!/bin/bash
# agent-proofcost (D-0384). A batch of run1.sh jobs, PAR at a time:  batch.sh BIN OUTDIR PAR MODES [VAR=VALUE ...]
# Reads budget.tsv (id kind family N ...); MODES is "proof noproof" or one of them. Each job runs at
# BAGUETTE_NODE_LIMIT=N (no limit when N is 0) and timeout TO (default 1200). Pidfile OUTDIR/pid.
set -u
S=/cluster/arthur/baguette-results/proofcost/scripts
bin=$1; out=$2; par=$3; modes=$4; shift 4
mkdir -p "$out"; echo $$ > "$out/pid"
inst=/scratch/arthur/proofcost/inst
LIST=${LIST:-/cluster/arthur/baguette-results/proofcost/budget.tsv}
for m in $modes; do awk -F'\t' -v m=$m '{print $1, $4, m}' "$LIST"; done |
  xargs -P "$par" -L 1 bash -c 'id=$0; n=$1; m=$2; shift 2
    lim=(); [ "$n" != 0 ] && lim=(BAGUETTE_NODE_LIMIT=$n)
    '"$S"'/run1.sh '"$bin"' '"$inst"'/$id.fzn '"$out"'/$id.$m $m ${TO:-1200} "${lim[@]}" '"$*"' > /dev/null'
echo done > "$out/DONE"
