#!/bin/bash
# M19-config-T14 (D-0309), after D-0307's sched.sh. sched.sh JOBS: each line "NAME ENV FLAGS FZN" through job.sh,
# launched in file order, pinned to cores 0-83 by the launcher (the gate holds 84-95). Re-checked every 10 s
# before each launch:
#   - at most MAXP (default 32) of mine running (pids of my job.sh in JOBS.pids, checked by kill -0);
#   - arthur's main* + veripb processes under 88 (mine included);
#   - /scratch has at least 2000 GB free;
#   - no $C/STOP and no $C/ALARM file (a REJECTED proof stops new launches; running jobs finish).
T=$(cd "$(dirname "$0")" && pwd)
JOBS=$1; MAXP=${MAXP:-32}
: > $JOBS.pids
running() { local n=0; for p in $(cat $JOBS.pids); do kill -0 $p 2>/dev/null && n=$((n+1)); done; echo $n; }
node() { ps -u arthur -o comm= | grep -cE '^(main|veripb)'; }
echo "first launch $(date -Is) node=$(node)" > $JOBS.started
while read -r line; do
  [ -z "$line" ] && continue
  while :; do
    if [ -f $C/STOP ] || [ -f $C/ALARM ]; then echo "stopped $(date -Is)" > $JOBS.stopped; wait; exit 0; fi
    mine=$(running)
    n=$(node)
    free=$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)
    if [ "$mine" -lt "$MAXP" ] && [ "$n" -lt 88 ] && [ "$free" -gt 2000 ]; then break; fi
    sleep 10
  done
  echo "$(date -Is) node=$n mine=$mine $line" | cut -d" " -f1-4 >> $JOBS.launchlog
  $T/job.sh $line &
  echo $! >> $JOBS.pids
  sleep 0.3
done < $JOBS
wait
echo ALLDONE > $JOBS.done
