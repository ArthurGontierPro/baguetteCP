#!/bin/bash
# D-0314 (agent-reif): stop campaign A and the held-out campaign, by the PIDs they recorded and nothing else.
#   1. the schedulers (so that nothing new starts): /scratch/arthur/reif/a_pool.pid (the pool and its
#      workers), /scratch/arthur/reif/ho/sched.pid;
#   2. the job shells of the held-out campaign (all.jobs.pids);
#   3. every solver and checker whose pidfile this campaign wrote (ho_pidexec.sh), checked to be OURS before
#      the signal: the process must still exist and its command line must name /scratch/arthur/reif.
# Prints what it signals. Kills nothing by name.
W=/scratch/arthur/reif
sig() { # PID WHAT
  if kill -0 "$1" 2> /dev/null; then echo "TERM $1 ($2)"; kill "$1" 2> /dev/null; fi
}
for p in $(cat $W/a_pool.pid 2> /dev/null); do sig "$p" "A pool"; done
p=$(cat $W/ho/sched.pid 2> /dev/null); [ -n "$p" ] && sig "$p" "ho sched"
for p in $(cat $W/ho/all.jobs.pids 2> /dev/null); do sig "$p" "ho job shell"; done
for f in $W/runA/*/*.pid $W/runA/*/*.vpid $W/ho/out/*.pid $W/ho/out/*.vpid; do
  [ -f "$f" ] || continue
  p=$(cat "$f")
  [ -n "$p" ] || continue
  if kill -0 "$p" 2> /dev/null && tr '\0' ' ' < /proc/$p/cmdline 2> /dev/null | grep -q '/scratch/arthur/reif'; then
    sig "$p" "$(basename "$f")"
  fi
done
