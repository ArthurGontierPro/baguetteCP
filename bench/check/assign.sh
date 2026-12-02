#!/bin/bash
# M11-complexity-T22 (D-0311). Hand the CPUs of pools that have ended their work to the queues that
# still have jobs, one new pool per freed CPU. Launches only; kills nothing.
#   assign.sh
# A CPU is free when the pool WORKER that owns it has exited: its PID, read from the owner's
# pidfile (owner_pid below: the pools started by hand, then pool_auto_<cpu>.pid once this script
# has given the CPU away), is gone. Only CPUs 148..171 are given, and only while fewer than 24
# CPUs of 148..176 have a live owner.
# Queues, in priority order: jobs_pol3, jobs_base3, jobs_base3_makeup, jobs_ho.
set -u
W=/scratch/arthur/check
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$W" || exit 1
alive() { [ -n "$1" ] && [ -d "/proc/$1" ]; }
owner_pid() { # CPU -> the PID that owns it now, or empty
  local c="$1"
  if [ -s "pool_auto_$c.pid" ]; then sed -n 2p "pool_auto_$c.pid"; return; fi
  case "$c" in
    149) sed -n 2p pool_pol3_a.pid ;;
    154) sed -n 2p pool_pol3_c.pid ;;
    163) sed -n 3p pool_pol3_c.pid ;;
    160) sed -n 2p pool_pol3_b.pid ;;
    173) sed -n 3p pool_pol3_b.pid ;;
    164) sed -n 2p pool_ho_a.pid ;;
    166) sed -n 3p pool_ho_a.pid ;;
    167) sed -n 2p pool_base3_a.pid ;;
    161) sed -n 2p pool_base3_c.pid ;;
    168 | 169 | 170 | 171) sed -n "$((c - 166))p" pool_pol2.pid ;;
    175) sed -n 2p pool_elab2.pid ;;
    174) pgrep -u "$USER" -x veripb -a | grep -F 'base/2015_is_jZ9pQqRxJ2.pbp' | cut -d' ' -f1 | head -n 1 ;;
    172 | 176) cat gate_rest.pid ;;
    *) sed -n "$((c - 146))p" pool_w1.pid ;;
  esac
}
busy() { # how many of the CPUs 148..176 have a live owner
  local c n=0
  for c in $(seq 148 176); do alive "$(owner_pid "$c")" && n=$((n + 1)); done
  echo "$n"
}
next_queue() {
  local q n i
  for q in jobs_pol3 jobs_base3 jobs_base3_makeup jobs_ho; do
    [ -s "$q.txt" ] || continue
    n=$(wc -l < "$q.txt")
    i=$(cat "$q.next" 2> /dev/null || echo 1)
    if [ "$i" -le "$n" ]; then echo "$q"; return; fi
  done
}
while :; do
  for c in $(seq 148 171); do
    alive "$(owner_pid "$c")" && continue
    # at most 24 of my jobs at once (the node rule), whatever CPUs they are on
    [ "$(busy)" -lt 24 ] || break
    q=$(next_queue)
    [ -n "$q" ] || exit 0
    POOL_COUNTER="$W/$q.next" setsid nohup "$HERE/pool.sh" "$q.txt" "$W/pool_auto_$c.pid" "$c" > "pool_auto_$c.log" 2>&1 &
    echo "$(date -Is) cpu $c -> $q" >> assign.log
    sleep 3
  done
  sleep 60
done
