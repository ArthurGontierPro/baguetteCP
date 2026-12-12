#!/bin/bash
# D-0361 (agent-pbsearch): pbsearch_jobs.sh OUTDIR BIN MODE "ARMS" IDSFILE [SEEDS] -> job lines for pbqr_runner.sh (seed 0 = BAGUETTE_SEED unset)
. "$(dirname "$0")/pbsearch_arms.sh"
O=$1; B=$2; M=$3; ARMS=$4; IDS=$5; SEEDS=${6:-"0 1 2 3"}; F=/scratch/arthur/cdcl/pbclause/camp/fzn
while read -r i; do [ -z "$i" ] && continue
 for a in $ARMS; do v=ARM_$a; for s in $SEEDS; do
  E=${!v}; [ $s -gt 0 ] && E=$E,BAGUETTE_SEED=$s
  echo "$O/$i.$a$s$M $E $B $M $F/$i.baguette.fzn"
 done; done
done < $IDS
