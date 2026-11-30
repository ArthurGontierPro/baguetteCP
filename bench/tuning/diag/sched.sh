#!/bin/bash
# D-0283 step 2: run the job list, at most MAXJ (24) of mine at once, a launch held while user arthur's
# main*/veripb processes reach 88 or /scratch has under 2000 GB free; stops on ALARM (a REJECTED proof).
# Each job's PID goes to $C/jobs.pids (kill by those PIDs only). Launch detached:
#   setsid nohup bench/tuning/diag/sched.sh /scratch/arthur/diag/all.jobs > /scratch/arthur/diag/sched.log 2>&1 &
C=${DIAG_DIR:-/scratch/arthur/diag}
JOB=$(dirname "$(readlink -f "$0")")/job.sh
MAXJ=${MAXJ:-24}
LIST=$1
mine=()
while read -r N E F Z; do
  [ -f $C/ALARM ] && { echo "ALARM, stopping $(date -Is)"; break; }
  [ -f $C/out/$N.done ] && continue
  while :; do
    live=()
    for p in "${mine[@]}"; do kill -0 $p 2>/dev/null && live+=($p); done
    mine=("${live[@]}")
    node=$(ps -u arthur -o comm= | grep -c -E '^(main|veripb)')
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
