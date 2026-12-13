#!/bin/bash
# D-0383: one test model on two binaries, default flags with proof: stdout, exit, .opb and .pbp md5 per binary
#   kc_model.sh OUT FZN BIN_A BIN_B
OUT=$1; Z=$2; A=$3; B=$4; n=$(basename $Z .fzn); P=/scratch/arthur/keycopy/mproof
for t in A B; do
  b=$A; [ $t = B ] && b=$B
  (ulimit -v 4000000; timeout 300 $b --proof $P/$n.$t $Z > $OUT/$n.$t.out 2> /dev/null; echo "exit $?" >> $OUT/$n.$t.out)
  { md5sum < $P/$n.$t.opb; md5sum < $P/$n.$t.pbp; } 2>/dev/null | cut -c1-32 >> $OUT/$n.$t.out
  rm -f $P/$n.$t.opb $P/$n.$t.pbp
done
if cmp -s $OUT/$n.A.out $OUT/$n.B.out; then echo "$n SAME"; else echo "$n DIFFERENT"; fi > $OUT/$n.verdict
