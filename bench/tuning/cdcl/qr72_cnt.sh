#!/bin/bash
# D-0363 (agent-qr72): counters of fixed-node-budget runs, with the proof's lines by kind and the checker's time.
# A job line: "NAME ENV MODE NODES FZN [BIN]" (ENV comma-separated or "-"; MODE N without proof, P with proof; BIN, when
# given, in place of the command line's). Runs every
# line at once (keep the list short), each in its own scope (MemoryMax=32G) under perf stat instructions and cycles and
# /usr/bin/time (NAME.time: "TIME wall peak_kB"), with BAGUETTE_NODE_LIMIT=NODES BAGUETTE_DIAG=1 BAGUETTE_PB_WAKE_DIAG=1.
# With proof: the proof's lines and bytes by first token (NAME.kinds, from qr72_kinds.awk), then veripb 3.0.2 on it
# (NAME.veripb, NAME.vtime "VTIME wall peak_kB"); a rejection is appended to OUT/rejected and the proof kept, otherwise
# the proof is deleted once checked. Writes its own PID to OUT/cnt.pid and each job's to NAME.pid.
#   setsid nohup qr72_cnt.sh OUT BIN LIST > OUT/cnt.log 2>&1 < /dev/null &
OUT=$1; BIN=$2; LIST=$3; V=/users/grad/arthur/.cargo/bin/veripb; HERE=$(cd "$(dirname "$0")" && pwd)
echo $$ > $OUT/cnt.pid
run() {
  local N=$1 E=$2 MODE=$3 NODES=$4 Z=$5 BIN=${6:-$BIN} o=$OUT/$1
  echo $BASHPID > $o.pid
  [ "$E" = "-" ] && E=""
  local PF="--no-proof"; [ "$MODE" = P ] && PF="--proof $o"
  env ${E//,/ } BAGUETTE_NODE_LIMIT=$NODES BAGUETTE_DIAG=1 BAGUETTE_PB_WAKE_DIAG=1 \
    systemd-run --user --scope -q -p MemoryMax=32G \
    perf stat -e instructions:u,cycles:u -x, -o $o.perf /usr/bin/time -f 'TIME %e %M' -o $o.time \
    $BIN $PF --stats --max-heap-mb 8192 --time-limit 3000 $Z > $o.out 2> $o.err
  echo $? > $o.exit
  if [ -f $o.pbp ]; then
    awk -f $HERE/qr72_kinds.awk $o.pbp > $o.kinds
    md5sum < $o.pbp | cut -c1-32 > $o.pbpmd5
    systemd-run --user --scope -q -p MemoryMax=64G /usr/bin/time -f 'VTIME %e %M' -o $o.vtime \
      timeout 7200 $V $o.opb $o.pbp > $o.veripb 2>&1; echo "exit $?" >> $o.veripb
    if grep -q -E 'Checking error|Verification error' $o.veripb; then echo "$o" >> $OUT/rejected
    else rm -f $o.pbp $o.opb; fi
  fi
  touch $o.done
}
while read -r N E MODE NODES Z B; do
  [ -z "$N" ] && continue
  run $N $E $MODE $NODES $Z $B &
done < $LIST
wait
touch $OUT/cnt.done
