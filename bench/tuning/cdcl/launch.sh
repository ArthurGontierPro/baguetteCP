#!/bin/bash
# M19-config-T23 (D-0328), D-0315's bench/tuning/pb/launch.sh: start a campaign on this node, detached and pinned.
#   launch.sh DIR JOBS BIN CORES     (DIR the campaign directory, absolute, under /scratch/arthur/cdcl; JOBS copied
#   into it; CORES a taskset list: 0-83 on fataepyc-06, where the gates hold 84-95.)
# TOOLS is this script's directory. The scheduler's PID (a setsid session leader) goes to DIR/sched.pid, the PIDs
# of its jobs to DIR/<jobs>.pids. Stopping: touch DIR/STOP, the running jobs finish by their own --time-limit.
T=$(cd "$(dirname "$0")" && pwd)
C=$1; J=$2; B=$3; CORES=$4
case "$C" in /scratch/arthur/cdcl/?*) ;; *) echo "launch.sh: DIR must be under /scratch/arthur/cdcl" >&2; exit 2 ;; esac
mkdir -p $C
cp $J $C/$(basename $J)
uptime > $C/launch.uptime; ps -u arthur -o pid,etime,comm,args | cut -c1-160 > $C/launch.ps; df -h /scratch > $C/launch.df
md5sum $B > $C/launch.md5
cd $C
C=$C BIN=$B TOOLS=$T TL=${TL:-300} MAXP=${MAXP:-24} NODECAP=${NODECAP:-88} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-300} \
  setsid nohup taskset -c $CORES bash $T/sched.sh $C/$(basename $J) > $C/sched.log 2>&1 < /dev/null &
echo $! > $C/sched.pid
cat $C/sched.pid
