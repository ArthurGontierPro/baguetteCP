#!/bin/bash
# M25-gap-T4 (D-0325): bench/tuning/cdcl/launch.sh with bench/holes/sched.sh (the cap read at every launch).
#   launch.sh DIR JOBS BIN CORES     (DIR under /scratch/arthur/cdcl; CORES a taskset list, 0-83 on fataepyc-06)
# The scheduler's PID (a setsid session leader) goes to DIR/sched.pid, its jobs' PIDs to DIR/<jobs>.pids.
# Stopping: touch DIR/STOP, the running jobs finish by their own --time-limit.
H=$(cd "$(dirname "$0")" && pwd)
T=$(cd "$H/../tuning/cdcl" && pwd)
C=$1; J=$2; B=$3; CORES=$4
case "$C" in /scratch/arthur/cdcl/?*) ;; *) echo "launch.sh: DIR must be under /scratch/arthur/cdcl" >&2; exit 2 ;; esac
mkdir -p $C
cp $J $C/$(basename $J)
uptime > $C/launch.uptime; ps -u arthur -o pid,etime,comm,args | cut -c1-160 > $C/launch.ps; df -h /scratch > $C/launch.df
md5sum $B > $C/launch.md5
cd $C
C=$C BIN=$B TOOLS=$T TL=${TL:-300} NODECAP=${NODECAP:-88} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-300} \
  setsid nohup taskset -c $CORES bash $H/sched.sh $C/$(basename $J) > $C/sched.log 2>&1 < /dev/null &
echo $! > $C/sched.pid
cat $C/sched.pid
