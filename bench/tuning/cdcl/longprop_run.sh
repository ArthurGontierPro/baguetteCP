#!/bin/bash
# D-0382: run a jobs file, P at a time: lp_run.sh JOBS P   (its PID in JOBS.pid)
echo $$ > "$1.pid"
xargs -P "$2" -I{} bash -c '{}' < "$1"
touch "$1.done"
