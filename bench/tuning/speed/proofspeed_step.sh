#!/bin/bash
# D-0369 (agent-proofspeed): one step's measurement on qr72 def at 60 000 nodes: proofspeed_pairs.sh for BIN_A against
# BIN_B under L and under C' in the modes MODES ("P" or "P N"), ROUNDS rounds each, the series of one mode at the same
# time. OUT/<arm><mode>/ per series; OUT/pid, OUT/done.
#   setsid nohup proofspeed_step.sh OUT BIN_A BIN_B "MODES" ROUNDS > OUT/log 2>&1 < /dev/null &
OUT=$1; A=$2; B=$3; MODES=$4; R=${5:-4}; HERE=$(cd "$(dirname "$0")" && pwd)
echo $$ > $OUT/pid
Z=/scratch/arthur/cdcl/pbclause/camp/fzn/H_qr72_bag_def.baguette.fzn
CP=BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_CLAUSE=rowclause,BAGUETTE_PB_PROPAGATE_MAX=50,BAGUETTE_PB_COUNT_OPEN=on,BAGUETTE_PB_HYBRID=on,BAGUETTE_PB_MAX_TERMS=50
for m in $MODES; do
  mkdir -p $OUT/L$m $OUT/K$m
  $HERE/proofspeed_pairs.sh $OUT/L$m $A $B - $m 60000 $Z $R > $OUT/L$m/log 2>&1 &
  $HERE/proofspeed_pairs.sh $OUT/K$m $A $B $CP $m 60000 $Z $R > $OUT/K$m/log 2>&1 &
  wait
done
touch $OUT/done
