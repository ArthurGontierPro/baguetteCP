#!/bin/bash
# D-0353 (agent-pbcount): D-0350's runner.sh with a free node budget per line. Runs a job list with at most MAXP jobs at
# once, detached; writes its own PID to JOBS.pid and each job's to OUT.pid. A line: "O ENV BIN MODE FZN NODES" (ENV
# comma-separated or "-", MODE N without proof or P with proof: the proof written at O.pbp, its md5 kept in O.pbpmd5,
# the proof deleted). Each job: its own scope (MemoryMax=32G), perf stat instructions and cycles, --stats
# --max-heap-mb 8192, BAGUETTE_NODE_LIMIT=NODES.
#   setsid nohup pbcount_runner.sh JOBS MAXP > JOBS.log 2>&1 < /dev/null &   (stopping: kill $(cat JOBS.pid), then the jobs' pids)
J=$1; M=$2
echo $$ > $J.pid
run() {
  local O=$1 E=$2 B=$3 MODE=$4 Z=$5 N=$6
  echo $BASHPID > $O.pid
  [ "$E" = "-" ] && E=""
  local PF="--no-proof"; [ "$MODE" = P ] && PF="--proof $O"
  env ${E//,/ } BAGUETTE_NODE_LIMIT=$N systemd-run --user --scope -q -p MemoryMax=32G \
    perf stat -e instructions:u,cycles:u -x, -o $O.perf $B $PF --stats --max-heap-mb 8192 $Z > $O.out 2> $O.err
  echo $? > $O.exit
  if [ -f $O.pbp ]; then md5sum < $O.pbp | cut -c1-32 > $O.pbpmd5; rm -f $O.pbp $O.opb $O.*.rows; fi
}
while read -r O E B MODE Z N; do
  [ -z "$O" ] && continue
  mkdir -p $(dirname $O)
  while [ $(jobs -rp | wc -l) -ge $M ]; do wait -n; done
  run $O $E $B $MODE $Z $N &
done < $J
wait
echo done > $J.done
