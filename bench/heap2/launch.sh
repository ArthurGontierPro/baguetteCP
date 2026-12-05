#!/bin/bash
# M21-memory-T6 (D-0334): bench/gc/launch.sh passing PROBE, ADDR_KB, MEMMAX and MEMPER through.
# M21-memory-T5 (D-0326), after D-0315's bench/tuning/pb/launch.sh: start a campaign on the node this is run on,
# detached and pinned.
#   launch.sh DIR JOBS BIN CORES     (DIR the campaign directory under /scratch/arthur/gc, JOBS copied into it,
#   CORES a taskset list: 0-83 on fataepyc-06, where the gates hold 84-95)
# TOOLS is this script's directory, which must be visible from the node (the copy under
# /cluster/arthur/baguette-results/gc/tools when the node is not the worktree's). The scheduler's PID (a setsid
# session leader) goes to DIR/sched.pid, the PIDs of its jobs to DIR/<jobs>.pids. Stopping: touch DIR/STOP, the
# running jobs finish by their own --time-limit.
T=$(cd "$(dirname "$0")" && pwd)
C=$1; J=$2; B=$3; CORES=$4
mkdir -p "$C"
cp "$J" "$C/$(basename "$J")"
uptime > "$C/launch.uptime"; ps -u arthur -o pid,etime,comm,args | cut -c1-160 > "$C/launch.ps"; df -h /scratch > "$C/launch.df"
free -g > "$C/launch.free"
md5sum "$B" > "$C/launch.md5"
cd "$C" || exit 1
C=$C BIN=$B TOOLS=$T TL=${TL:-300} MAXP=${MAXP:-12} NODECAP=${NODECAP:-84} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-200} \
  ALWAYS_MD5=$ALWAYS_MD5 PROBE=$PROBE ADDR_KB=$ADDR_KB MEMMAX=$MEMMAX MEMPER=$MEMPER HEAPMB=$HEAPMB \
  setsid nohup taskset -c "$CORES" bash "$T/sched.sh" "$C/$(basename "$J")" > "$C/sched.log" 2>&1 < /dev/null &
echo $! > "$C/sched.pid"
cat "$C/sched.pid"
