#!/bin/bash
# agent-proofcost3 (D-0393). scan.sh BIN LIST OUT TO [VAR=VALUE ...]: each instance of LIST (first column an id) solved
# once by BIN with the proof for TO seconds (run1.sh, the series' flags, KEEP=0), BAGUETTE_DIAG=1 added; the D-0393
# diag line (settled lines after an ia, hinted and not) and run1's summary in OUT/<id>.scan. PAR at a time (default 80).
# Pidfile OUT/pid.
set -u
S=/cluster/arthur/baguette-results/proofcost3/scripts
BIN=$1; LIST=$2; OUT=$3; TO=$4; shift 4
mkdir -p "$OUT"; echo $$ > "$OUT/pid"
export BIN OUT TO S EXTRA="$*" INST=${INST:-/scratch/arthur/proofcost3/inst}
cut -f1 "$LIST" | grep -v '^#' | xargs -P "${PAR:-80}" -n 1 bash -c 'id=$0; p=$OUT/$id
  KEEP=0 $S/run1.sh $BIN $INST/$id.fzn $p proof $TO BAGUETTE_DIAG=1 $EXTRA > /dev/null
  d=$(grep -o "hinted=[0-9]* unhinted=[0-9]*" $p.err | head -1)
  echo "$id ${d:-hinted=0 unhinted=0} $(cat $p.sum)" > $p.scan
  rm -f $p.err.big'
touch "$OUT/DONE"
