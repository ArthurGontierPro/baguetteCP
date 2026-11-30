#!/bin/bash
# D-0287: run the job list. Starts only once user arthur's main*/veripb processes are under START (60); then at
# most MAXJ (20) of mine at once, a launch held while that count is at 88 or more (so the total stays under
# 88 counting the one launched) or /scratch has under 2000 GB free; stops on ALARM (a REJECTED proof).
# The process to stop for one run is in <out>/<name>.pid (see job.sh); this scheduler's own PID is in
# $C/sched.pid. Launch detached:
#   setsid nohup bench/tuning/classes/sched.sh /scratch/arthur/diag3/all.jobs > /scratch/arthur/diag3/sched.log 2>&1 &
C=${DIAG_DIR:-/scratch/arthur/diag3}
JOB=$(dirname "$(readlink -f "$0")")/job.sh
MAXJ=${MAXJ:-20}
START=${START:-60}
LIST=$1
echo $$ > $C/sched.pid
count() { ps -u arthur -o comm= | grep -c -E '^(main|veripb)'; }
while [ $(count) -ge $START ]; do sleep 30; done
echo "$(date -Is) start gate passed, node $(count)"
mine=()
while read -r N B E F Z; do
  [ -f $C/ALARM ] && { echo "ALARM, stopping $(date -Is)"; break; }
  [ -f $C/out/$N.done ] && continue
  while :; do
    live=()
    for p in "${mine[@]}"; do kill -0 $p 2>/dev/null && live+=($p); done
    mine=("${live[@]}")
    node=$(count)
    free=$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)
    if [ ${#mine[@]} -lt $MAXJ ] && [ $node -lt 87 ] && [ $free -gt 2000 ]; then break; fi
    sleep 5
  done
  bash $JOB $N $B $E $F $Z &
  mine+=($!)
  echo "$(date -Is) start $N mine ${#mine[@]} node $node"
done < $LIST
wait
echo "DONE $(date -Is)"
touch $C/all.jobs.done
