#!/bin/bash
# D-0304 (agent-pbwake): compare5's sched.sh (D-0301) with MAXP 24 and a start gate (arthur's main*+veripb at or
# under START=64 before the first launch). sched.sh JOBS: each line "NAME ENV FLAGS FZN" through job.sh, launched in file order.
# Gates before each launch, re-checked every 10 s:
#   - at most MAXP (default 40) of mine running (pids of my job.sh in JOBS.pids, checked by kill -0);
#   - every process of user arthur named main* or veripb (agent-refused, gates, mine) under 88;
#   - /scratch has at least 4000 GB free (series2 stops at 2000 GB; stay far above it);
#   - no $C/STOP and no $C/ALARM file (a REJECTED proof stops new launches; running jobs finish).
C=/scratch/arthur/reif/ho
T=/cluster/arthur/baguette-results/reif/tools
JOBS=$1; MAXP=${MAXP:-24}; START=${START:-64}
while [ $(ps -u arthur -o comm= | grep -cE '^(main|veripb)') -gt $START ]; do sleep 30; done
echo "start gate passed $(date -Is) node $(ps -u arthur -o comm= | grep -cE '^(main|veripb)')"
: > $JOBS.pids
running() { local n=0; for p in $(cat $JOBS.pids); do kill -0 $p 2>/dev/null && n=$((n+1)); done; echo $n; }
while read -r line; do
  [ -z "$line" ] && continue
  while :; do
    if [ -f $C/STOP ] || [ -f $C/ALARM ]; then echo "stopped $(date -Is)" > $JOBS.stopped; wait; exit 0; fi
    [ -f $C/MAXP ] && MAXP=$(cat $C/MAXP)
    mine=$(running)
    node=$(ps -u arthur -o comm= | grep -cE '^(main|veripb)')
    free=$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)
    if [ "$mine" -lt "$MAXP" ] && [ "$node" -lt 88 ] && [ "$free" -gt 4000 ]; then break; fi
    sleep 10
  done
  $T/ho_job.sh $line &
  echo $! >> $JOBS.pids
  sleep 0.5
done < $JOBS
wait
echo ALLDONE > $JOBS.done
