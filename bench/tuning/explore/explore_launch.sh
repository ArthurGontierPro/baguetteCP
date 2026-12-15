#!/bin/bash
# D-0398: run a jobs file (one explore_job.sh argument line a job) with at most P at once, detached; the xargs
# leader's PID in JOBS.pid, cleanup by that file only.  explore_launch.sh JOBS P
J=$1; P=${2:-80}; T=$(dirname "$(readlink -f "$0")")
# Trailing blanks are stripped first: xargs -L continues a line that ends in a blank onto the next one.
setsid nohup bash -c "sed 's/[[:space:]]*\$//' $J | xargs -P $P -L 1 $T/explore_job.sh > $J.log 2>&1; touch $J.done" > /dev/null 2>&1 &
echo $! > "$J.pid"
