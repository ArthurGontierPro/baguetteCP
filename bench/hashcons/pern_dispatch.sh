#!/usr/bin/env bash
# Run a per-node queue (lines for pernode1.sh), P at a time. Detached:
#   setsid nohup bash pern_dispatch.sh QUEUE P > QUEUE.log 2>&1 &
# PID in QUEUE.pid, QUEUE.done at the end.
set -u
Q=$1; P=${2:-2}
D=$(cd "$(dirname "$0")" && pwd)
echo $$ > "$Q.pid"
rm -f "$Q.done"
xargs -P "$P" -L 1 bash "$D/pernode1.sh" < "$Q"
date -Is > "$Q.done"
