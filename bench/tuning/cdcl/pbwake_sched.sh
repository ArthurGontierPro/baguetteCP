#!/bin/bash
# D-0342 (agent-pbwake2): sched.sh (D-0315, D-0328) with two changes, for a campaign whose runs must share a cap
# with other measurements of the same session:
#   - the runs at once are counted by the campaign's LOCKS ($C/out/*.lock, one per running job.sh, whoever launched
#     it), so a scheduler restarted on the same list counts the jobs its predecessor left running;
#   - the cap is read before each launch from $C/MAXP when that file exists (else $MAXP, default 28).
# Otherwise as sched.sh: pbwake_sched.sh JOBS, each line "NAME ENV FLAGS FZN" through job.sh in file order; arthur's
# main* + veripb processes under NODECAP; /scratch free above MINFREE GB; proofs under PROOFCAP GB; no $C/STOP, no
# $C/ALARM. Launch it as launch.sh launches sched.sh (setsid, taskset, its PID in a file).
JOBS=$1; MAXP=${MAXP:-28}; NODECAP=${NODECAP:-88}; MINFREE=${MINFREE:-2000}; PROOFCAP=${PROOFCAP:-250}
proofs() { if [ -d $C/proofs ]; then du -s -BG $C/proofs 2>/dev/null | cut -f1 | tr -dc 0-9; else echo 0; fi; }
touch $JOBS.pids
running() { ls -d $C/out/*.lock 2>/dev/null | wc -l; }
cap() { if [ -s $C/MAXP ]; then tr -dc 0-9 < $C/MAXP; else echo $MAXP; fi; }
node() { ps -u arthur -o comm= | grep -cE '^(main|veripb)'; }
echo "first launch $(date -Is) node=$(node)" >> $JOBS.started
while read -r line; do
  [ -z "$line" ] && continue
  n=${line%% *}
  [ -f $C/out/$n.done ] && continue
  [ -d $C/out/$n.lock ] && continue
  while :; do
    if [ -f $C/STOP ] || [ -f $C/ALARM ]; then echo "stopped $(date -Is)" > $JOBS.stopped; wait; exit 0; fi
    mine=$(running)
    nd=$(node)
    free=$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)
    if [ "$mine" -lt "$(cap)" ] && [ "$nd" -lt "$NODECAP" ] && [ "$free" -gt "$MINFREE" ] && [ "$(proofs)" -lt "$PROOFCAP" ]; then break; fi
    sleep 10
  done
  echo "$(date -Is) node=$nd mine=$mine $line" | cut -d" " -f1-4 >> $JOBS.launchlog
  $TOOLS/job.sh $line &
  echo $! >> $JOBS.pids
  sleep 0.5
done < $JOBS
wait
echo ALLDONE > $JOBS.done
