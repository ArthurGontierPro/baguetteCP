#!/bin/bash
# M19-config-T20 (D-0320): bench/tuning/cdcl/launch.sh (D-0328) for the guide's campaigns on the loop. Starts a
# campaign on this node, detached and pinned.
#   launch.sh DIR JOBS BIN CORES     (DIR the campaign directory, absolute, under /scratch/arthur/cdcl/lns-; JOBS
#   copied into it; CORES a taskset list: 0-83 on fataepyc-06, where the gates hold 84-95.)
# The scripts and the binary are COPIED into DIR/tools and DIR/bin first, so that an edit or a rebuild cannot change a
# campaign that runs. The scheduler's PID (a setsid session leader) goes to DIR/sched.pid, the PIDs of its jobs to
# DIR/<jobs>.pids. Stopping: touch DIR/STOP, the running jobs finish by their own --time-limit. The number of runs
# at once is DIR/MAXP when that file exists (read before every launch), MAXP from the environment otherwise.
S=$(cd "$(dirname "$0")" && pwd)
C=$1; J=$2; B0=$3; CORES=$4
case "$C" in /scratch/arthur/cdcl/lns-?*) ;; *) echo "launch.sh: DIR must be under /scratch/arthur/cdcl/lns-" >&2; exit 2 ;; esac
mkdir -p $C/tools $C/bin
cp $S/*.sh $S/*.py $C/tools/
cp $S/../../../../tools/compare/arms_compare.py $C/tools/ 2>/dev/null
B=$C/bin/$(basename $B0); cp $B0 $B
T=$C/tools
cp $J $C/$(basename $J)
uptime > $C/launch.uptime; ps -u arthur -o pid,etime,comm,args | cut -c1-160 > $C/launch.ps; df -h /scratch > $C/launch.df
md5sum $B > $C/launch.md5
cd $C
C=$C BIN=$B TOOLS=$T TL=${TL:-300} MAXP=${MAXP:-24} NODECAP=${NODECAP:-88} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-300} \
  setsid nohup taskset -c $CORES bash $T/sched.sh $C/$(basename $J) > $C/sched.log 2>&1 < /dev/null &
echo $! > $C/sched.pid
cat $C/sched.pid
