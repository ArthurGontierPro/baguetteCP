#!/bin/bash
# D-0292: run the job list. First waits until user arthur's main*/veripb processes are under 60, then at
# most MAXJ (24) of mine at once, a launch held while arthur's main*/veripb processes reach 88 or /scratch
# has under 2000 GB free; stops on ALARM (a REJECTED proof). Each job's PID goes to $C/jobs.pids (kill by
# those PIDs only). Launch detached:
#   setsid nohup bench/tuning/rec/sched.sh /scratch/arthur/rec/all.jobs > /scratch/arthur/rec/sched.log 2>&1 &
C=${REC_DIR:-/scratch/arthur/rec}
JOB=$(dirname "$(readlink -f "$0")")/job.sh
MAXJ=${MAXJ:-24}
LIST=$1
count() { ps -u arthur -o comm= | grep -c -E '^(main|veripb)'; }
until [ "$(count)" -lt 60 ]; do sleep 30; done
echo "$(date -Is) node $(count), starting"
mine=()
while read -r N E F Z; do
  [ -f $C/ALARM ] && { echo "ALARM, stopping $(date -Is)"; break; }
  [ -f $C/out/$N.done ] && continue
  while :; do
    live=()
    for p in "${mine[@]}"; do kill -0 $p 2>/dev/null && live+=($p); done
    mine=("${live[@]}")
    node=$(count)
    free=$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)
    if [ ${#mine[@]} -lt $MAXJ ] && [ $node -lt 88 ] && [ $free -gt 2000 ]; then break; fi
    sleep 5
  done
  bash $JOB $N $E $F $Z &
  p=$!; mine+=($p); echo $p >> $C/jobs.pids
  echo "$(date -Is) start $N pid $p mine ${#mine[@]} node $node"
done < $LIST
wait
echo "DONE $(date -Is)"
touch $C/all.jobs.done
