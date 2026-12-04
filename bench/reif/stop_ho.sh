#!/bin/bash
# D-0314 (agent-reif): stop the held-out campaign only, by the PIDs it recorded (as stop_all.sh, without campaign A).
W=/scratch/arthur/reif
sig() { if kill -0 "$1" 2> /dev/null; then echo "TERM $1 ($2)"; kill "$1" 2> /dev/null; fi; }
p=$(cat $W/ho/sched.pid 2> /dev/null); [ -n "$p" ] && sig "$p" "ho sched"
for p in $(cat $W/ho/all.jobs.pids 2> /dev/null); do sig "$p" "ho job shell"; done
for f in $W/ho/out/*.pid $W/ho/out/*.vpid; do
  [ -f "$f" ] || continue
  p=$(cat "$f"); [ -n "$p" ] || continue
  if kill -0 "$p" 2> /dev/null && tr '\0' ' ' < /proc/$p/cmdline 2> /dev/null | grep -q '/scratch/arthur/reif'; then sig "$p" "$(basename "$f")"; fi
done
