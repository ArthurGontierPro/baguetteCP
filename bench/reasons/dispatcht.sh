#!/usr/bin/env bash
# Run a queue of "ID ARM TAG" lines, P at a time (default 12). Launch detached:
#   setsid nohup ./dispatch.sh QUEUE [P] > QUEUE.log 2>&1 &
# Writes its PID (the process-group leader) to QUEUE.pid, QUEUE.done at the end.
# Cleanup is `kill -- -$(cat QUEUE.pid)`, nothing else.
set -u
Q=$1; P=${2:-12}
D=$(cd "$(dirname "$0")" && pwd)
echo $$ > "$Q.pid"
rm -f "$Q.done"
xargs -P "$P" -L 1 "$D/run1t.sh" < "$Q"
date -Is > "$Q.done"
