#!/usr/bin/env bash
Q=$1; P=${2:-4}
echo $$ > "$Q.pid"; rm -f "$Q.done"
xargs -P "$P" -L 1 bash /scratch/arthur/reasons-work/pernode1.sh < "$Q"
date -Is > "$Q.done"
