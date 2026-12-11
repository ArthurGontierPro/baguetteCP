#!/bin/bash
# D-0353 (agent-pbcount): pbcount_runner.sh, and every proof CHECKED. A run with proof (MODE P) is followed by veripb
# 3.0.2 (~/.cargo/bin/veripb, timeout VERIPB_TL s, 3600 by default, in its own MemoryMax=32G scope) on its .opb and
# .pbp, the checker's output in O.veripb with its exit status; a rejection ("Checking error" or "Verification error")
# is copied to JOBS.rejected. Then the proof's md5 in O.pbpmd5 and the proof deleted.
#   setsid nohup pbcount_runner_v.sh JOBS MAXP > JOBS.log 2>&1 < /dev/null &
J=$1; M=$2; V=/users/grad/arthur/.cargo/bin/veripb; TL=${VERIPB_TL:-3600}
echo $$ > $J.pid
run() {
  local O=$1 E=$2 B=$3 MODE=$4 Z=$5 N=$6
  echo $BASHPID > $O.pid
  [ "$E" = "-" ] && E=""
  local PF="--no-proof"; [ "$MODE" = P ] && PF="--proof $O"
  env ${E//,/ } BAGUETTE_NODE_LIMIT=$N systemd-run --user --scope -q -p MemoryMax=32G \
    perf stat -e instructions:u,cycles:u -x, -o $O.perf $B $PF --stats --max-heap-mb 8192 $Z > $O.out 2> $O.err
  echo $? > $O.exit
  if [ -f $O.pbp ]; then
    systemd-run --user --scope -q -p MemoryMax=32G timeout $TL $V $O.opb $O.pbp > $O.veripb 2>&1; echo "exit $?" >> $O.veripb
    if grep -q -E 'Checking error|Verification error' $O.veripb; then echo "$O" >> $J.rejected; fi
    md5sum < $O.pbp | cut -c1-32 > $O.pbpmd5; rm -f $O.pbp $O.opb $O.*.rows
  fi
}
while read -r O E B MODE Z N; do
  [ -z "$O" ] && continue
  mkdir -p $(dirname $O)
  while [ $(jobs -rp | wc -l) -ge $M ]; do wait -n; done
  run $O $E $B $MODE $Z $N &
done < $J
wait
echo done > $J.done
