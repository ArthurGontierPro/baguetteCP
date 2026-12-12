#!/bin/bash
# D-0369 (agent-proofspeed, from D-0366's qrspeed_pairs.sh): PAIRED cycles of two binaries on one instance at a fixed node budget: ROUNDS rounds, each
# round the two runs at the same time (A then B launched together, the order alternating), so that both see the same
# load; perf stat instructions and cycles, BAGUETTE_NODE_LIMIT=NODES, MODE N or P (with proof the proof's md5 kept in
# OUT/<r>.<A|B>.pbpmd5 and the proof deleted, not checked: the identity runs check it). Writes OUT/<r>.<A|B>.{perf,err,out}, its own PID to OUT/pid, OUT/done at the end.
#   setsid nohup qrspeed_pairs.sh OUT BIN_A BIN_B ENV MODE NODES FZN ROUNDS > OUT/log 2>&1 < /dev/null &
OUT=$1; A=$2; B=$3; E=$4; MODE=$5; NODES=$6; Z=$7; R=${8:-3}
echo $$ > $OUT/pid
[ "$E" = "-" ] && E=""
one() {
  local tag=$1 bin=$2 o=$OUT/$1
  local PF="--no-proof"; [ "$MODE" = P ] && PF="--proof $o"
  env ${E//,/ } BAGUETTE_NODE_LIMIT=$NODES systemd-run --user --scope -q -p MemoryMax=32G \
    perf stat -e instructions:u,cycles:u -x, -o $o.perf $bin $PF --stats --max-heap-mb 8192 $Z > $o.out 2> $o.err
  [ -f $o.pbp ] && md5sum < $o.pbp | cut -c1-32 > $o.pbpmd5
  rm -f $o.pbp $o.opb
}
for r in $(seq 1 $R); do
  if [ $((r % 2)) = 1 ]; then one $r.A $A & one $r.B $B & else one $r.B $B & one $r.A $A & fi
  wait
done
touch $OUT/done
