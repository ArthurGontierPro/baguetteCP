#!/usr/bin/env bash
# Run a queue of "ID ARM TAG [NODES]" lines, P at a time (default 8). Launch detached:
#   setsid nohup bash dispatch.sh QUEUE [P] > QUEUE.log 2>&1 &
# Writes its PID (the process-group leader) to QUEUE.pid, QUEUE.done at the end.
# Cleanup is `kill -- -$(cat QUEUE.pid)`, nothing else.
set -u
Q=$1; P=${2:-8}
D=$(cd "$(dirname "$0")" && pwd)
echo $$ > "$Q.pid"
rm -f "$Q.done"
xargs -P "$P" -L 1 bash "$D/run1.sh" < "$Q"
date -Is > "$Q.done"
