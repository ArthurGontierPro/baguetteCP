#!/bin/bash
# D-0334: wait until campaign OLD has no running job of mine, then launch NEW (launch.sh arguments follow).
OLD=$1; shift
while :; do n=0; for p in $(cat "$OLD"/*.jobs.pids); do kill -0 "$p" 2> /dev/null && n=$((n + 1)); done; [ "$n" -eq 0 ] && break; sleep 20; done
bash "$(dirname "$0")/launch.sh" "$@"
