#!/bin/bash
# M11-complexity-T22 (D-0311). A job pool pinned to given CPUs, one job per CPU at a time.
#   pool.sh JOBFILE PIDFILE CPU...
# Each line of JOBFILE is a command; it is run as `bash -c "<line>"` with CPU exported as the
# CPU the worker owns (the job pins itself with taskset). One worker per CPU takes lines in order
# through a lock on the job counter. The pool writes its own PID and its workers' PIDs to PIDFILE,
# so cleaning up is `kill $(cat PIDFILE)` and nothing else. Kills nothing itself.
set -u
JOBS="$1"; PIDF="$2"; shift 2
N=$(wc -l < "$JOBS")
CNT="$PIDF.next"
echo 1 > "$CNT"
echo $$ > "$PIDF"
worker() {
  local cpu="$1" i line
  while :; do
    exec 9> "$CNT.lock"
    flock 9
    i=$(cat "$CNT")
    echo $((i + 1)) > "$CNT"
    exec 9>&-
    [ "$i" -gt "$N" ] && break
    line=$(sed -n "${i}p" "$JOBS")
    [ -z "$line" ] && continue
    CPU="$cpu" bash -c "$line"
  done
}
for c in "$@"; do
  worker "$c" &
  echo $! >> "$PIDF"
done
wait
echo "POOL-DONE $(date -Is)" >> "$PIDF.done"
