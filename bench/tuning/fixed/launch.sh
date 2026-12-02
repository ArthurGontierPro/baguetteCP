#!/bin/bash
# M19-config-T14 (D-0309): start a campaign on fataepyc-06, detached and pinned to cores 0-83.
#   launch.sh DIR JOBS BIN     (DIR the campaign directory under /scratch, JOBS copied into it; STUDY=1 for a
#   study campaign: job.sh then adds BAGUETTE_DIAG=1 and keeps the tail of stdout only)
# The scheduler's PID (a setsid session leader) goes to DIR/sched.pid, the job PIDs to DIR/<jobs>.pids.
T=$(cd "$(dirname "$0")" && pwd)
C=$1; J=$2; B=$3
mkdir -p $C
cp $J $C/$(basename $J)
uptime > $C/launch.uptime; ps -u arthur -o pid,etime,comm,args | cut -c1-160 > $C/launch.ps; df -h /scratch > $C/launch.df
md5sum $B > $C/launch.md5
cd $C
C=$C BIN=$B TL=${TL:-300} MAXP=${MAXP:-32} STUDY=$STUDY setsid nohup taskset -c 0-83 bash $T/sched.sh $C/$(basename $J) > $C/sched.log 2>&1 < /dev/null &
echo $! > $C/sched.pid
cat $C/sched.pid
