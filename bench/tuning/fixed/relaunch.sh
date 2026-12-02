#!/bin/bash
# M19-config-T14 (D-0309): change the parallelism of a running campaign without going over the cap.
#   relaunch.sh DIR JOBS BIN TARGET
# Stops the scheduler's launches (DIR/STOP), waits until at most 4 of its jobs are alive (they end by their own
# time limit; nothing is killed), then launches again with MAXP = TARGET minus the jobs still alive. Finished
# runs are skipped by job.sh (NAME.done). Run it detached: it can wait for several minutes.
T=$(cd "$(dirname "$0")" && pwd)
C=$1; J=$2; B=$3; TARGET=$4
P=$C/$(basename $J).pids
alive() { local n=0; for p in $(cat $P 2>/dev/null); do kill -0 $p 2>/dev/null && n=$((n+1)); done; echo $n; }
touch $C/STOP
while [ "$(alive)" -gt 4 ]; do sleep 10; done
left=$(alive)
cat $P >> $C/pids.earlier 2>/dev/null
rm -f $C/STOP $C/$(basename $J).stopped
cat $C/$(basename $J).launchlog >> $C/launchlog.earlier 2>/dev/null
MAXP=$((TARGET - left)) $T/launch.sh $C $J $B > $C/relaunch.out 2>&1
echo "relaunched $(date -Is) MAXP=$((TARGET - left)) left=$left" >> $C/relaunch.log
