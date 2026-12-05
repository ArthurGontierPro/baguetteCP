#!/bin/bash
# M25-gap-T4 (D-0325): bench/tuning/cdcl/sched.sh with the cap read at every launch. sched.sh JOBS: each line
# "NAME ENV FLAGS FZN" through $TOOLS/job.sh (bench/tuning/cdcl/), in file order. The cap on my running jobs is
# $C/maxp when that file exists, else MAXP_AFTER (default 30) once /scratch/arthur/cdcl/s1/s1.jobs.done exists (the
# orchestrator's campaign s1 is over), else MAXP_BEFORE (default 12). The other conditions are sched.sh's: arthur's
# main* + veripb under NODECAP, /scratch with MINFREE GB free, the proofs under PROOFCAP GB, no $C/STOP, no $C/ALARM.
JOBS=$1; NODECAP=${NODECAP:-88}; MINFREE=${MINFREE:-2000}; PROOFCAP=${PROOFCAP:-250}
maxp() {
  if [ -f $C/maxp ]; then cat $C/maxp
  elif [ -f /scratch/arthur/cdcl/s1/s1.jobs.done ]; then echo ${MAXP_AFTER:-30}
  else echo ${MAXP_BEFORE:-12}; fi
}
proofs() { if [ -d $C/proofs ]; then du -s -BG $C/proofs 2>/dev/null | cut -f1 | tr -dc 0-9; else echo 0; fi; }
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
    if [ "$mine" -lt "$(maxp)" ] && [ "$n" -lt "$NODECAP" ] && [ "$free" -gt "$MINFREE" ] && [ "$(proofs)" -lt "$PROOFCAP" ]; then break; fi
    sleep 10
  done
  echo "$(date -Is) node=$n mine=$mine cap=$(maxp) $line" | cut -d" " -f1-5 >> $JOBS.launchlog
  $TOOLS/job.sh $line &
  echo $! >> $JOBS.pids
  sleep 0.3
done < $JOBS
wait
echo ALLDONE > $JOBS.done
