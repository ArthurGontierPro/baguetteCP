#!/bin/bash
# D-0358 (agent-pbqr): pbcount_runner_v.sh with a TIME LIMIT instead of a node budget, for runs to the answer. Runs a job
# list with at most MAXP jobs at once, detached; writes its own PID to JOBS.pid and each job's to O.pid. A line:
# "O ENV BIN MODE FZN" (ENV comma-separated or "-", MODE N without proof or P with proof). Each job: its own scope
# (MemoryMax=32G), perf stat instructions, /usr/bin/time (O.time: "TIME wall peak_kB"), --stats --max-heap-mb 8192
# --time-limit TL (300 by default). With proof the answer's proof is checked by veripb 3.0.2 (timeout VERIPB_TL s, 3600 by
# default, its own MemoryMax=64G scope), the output in O.veripb with its exit status; a rejection is appended to
# JOBS.rejected (and the proof kept); otherwise the proof's md5 goes to O.pbpmd5 and the proof is deleted.
#   setsid nohup pbqr_runner.sh JOBS MAXP > JOBS.log 2>&1 < /dev/null &   (stopping: kill $(cat JOBS.pid), then O.pid's)
J=$1; M=$2; V=/users/grad/arthur/.cargo/bin/veripb; VTL=${VERIPB_TL:-3600}; TL=${TL:-300}
echo $$ > $J.pid
run() {
  local O=$1 E=$2 B=$3 MODE=$4 Z=$5
  echo $BASHPID > $O.pid
  [ "$E" = "-" ] && E=""
  local PF="--no-proof"; [ "$MODE" = P ] && PF="--proof $O"
  env ${E//,/ } systemd-run --user --scope -q -p MemoryMax=32G \
    perf stat -e instructions:u -x, -o $O.perf /usr/bin/time -f 'TIME %e %M' -o $O.time \
    timeout $((TL + 120)) $B $PF --stats --max-heap-mb 8192 --time-limit $TL $Z > $O.out 2> $O.err
  echo $? > $O.exit
  if [ -f $O.pbp ]; then
    if grep -q -E '^(==========|=====UNSATISFIABLE=====|----------)$' $O.out; then
      systemd-run --user --scope -q -p MemoryMax=64G /usr/bin/time -f 'VTIME %e %M' -o $O.vtime \
        timeout $VTL $V $O.opb $O.pbp > $O.veripb 2>&1; echo "exit $?" >> $O.veripb
    fi
    md5sum < $O.pbp | cut -c1-32 > $O.pbpmd5
    if [ -s $O.veripb ] && grep -q -E 'Checking error|Verification error' $O.veripb; then echo "$O" >> $J.rejected
    else rm -f $O.pbp $O.opb $O.*.rows; fi
  fi
  touch $O.done
}
while read -r O E B MODE Z; do
  [ -z "$O" ] && continue
  mkdir -p $(dirname $O)
  while [ $(jobs -rp | wc -l) -ge $M ]; do wait -n; done
  run $O $E $B $MODE $Z &
done < $J
wait
echo done > $J.done
