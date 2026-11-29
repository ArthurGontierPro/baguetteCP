#!/usr/bin/env bash
# run a queue of pair.sh lines P at a time; pidfile and .done next to the queue
Q=$1; P=${2:-4}
echo $$ > "$Q.pid"; rm -f "$Q.done"
xargs -P "$P" -L 1 bash /scratch/arthur/reasons-work/pair.sh < "$Q"
date -Is > "$Q.done"
