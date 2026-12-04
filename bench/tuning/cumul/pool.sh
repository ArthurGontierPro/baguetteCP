#!/bin/bash
# M25-gap-T3 (agent-cumul). Run a job list, each job pinned to its own core, detached.
#   pool.sh DIR JOBS BIN CORES        CORES a comma-separated list, one worker per core
# JOBS has one line per run, "NAME ENV FLAGS FZN" (mkjobs.py), copied into DIR. Each worker owns one core for
# the whole campaign and takes the next line under a lock, so two runs never share a core and the arms of
# one instance, adjacent in the list, run at the same time on neighbouring cores. Before each run a worker
# waits while /scratch has under MINFREE GB free (default 2000) or the campaign's proofs pass PROOFCAP GB
# (default 250), and stops at DIR/STOP or DIR/ALARM (a REJECTED proof). The pool is its own session
# (setsid): its PID is in DIR/pool.pid and the PIDs of its workers in DIR/workers.pids. To stop it, touch
# DIR/STOP: the running jobs finish by their own --time-limit. Nothing is ever killed by name.
HERE="$(cd "$(dirname "$0")" && pwd)"
if [ "${1:-}" = "--add" ]; then
  # pool.sh --add DIR CORES: more workers on a campaign that is running (same job list, same counter,
  # same binary). Their pool's PID is appended to DIR/pool.pid.
  C=$2; CORES=$3
  B=$(cut -d' ' -f3 "$C/launch.md5")
  setsid nohup bash "$0" --inside "$C" "$B" "$CORES" add >> "$C/pool.log" 2>&1 < /dev/null &
  echo $! >> "$C/pool.pid"
  exit 0
fi
if [ "${1:-}" != "--inside" ]; then
  C=$1; J=$2; B=$3; CORES=$4
  mkdir -p "$C"
  cp "$J" "$C/jobs"
  uptime > "$C/launch.uptime"; ps -u arthur -o pid,etime,comm,args | cut -c1-160 > "$C/launch.ps"; df -h /scratch > "$C/launch.df"
  md5sum "$B" > "$C/launch.md5"
  setsid nohup bash "$0" --inside "$C" "$B" "$CORES" > "$C/pool.log" 2>&1 < /dev/null &
  echo $! > "$C/pool.pid"
  cat "$C/pool.pid"
  exit 0
fi
C=$2; B=$3; CORES=$4; ADD=${5:-}
export C BIN="$B" PBTOOLS="$HERE/../pb" TL="${TL:-300}" CHECKTL="${CHECKTL:-1800}"
MINFREE=${MINFREE:-2000}; PROOFCAP=${PROOFCAP:-250}
total=$(grep -c . "$C/jobs")
if [ -z "$ADD" ]; then
  echo 0 > "$C/next"
  : > "$C/workers.pids"
fi
proofs() { if [ -d "$C/proofs" ]; then du -s -BG "$C/proofs" 2>/dev/null | cut -f1 | tr -dc 0-9; else echo 0; fi; }
worker() {
  local core=$1 k line
  while :; do
    [ -f "$C/STOP" ] || [ -f "$C/ALARM" ] && break
    while :; do
      free=$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)
      [ "$free" -gt "$MINFREE" ] && [ "$(proofs)" -lt "$PROOFCAP" ] && break
      sleep 20
    done
    k=$(flock "$C/next.lock" bash -c 'k=$(cat "$1"); echo $((k + 1)) > "$1"; echo $((k + 1))' _ "$C/next")
    [ "$k" -le "$total" ] || break
    line=$(sed -n "${k}p" "$C/jobs")
    [ -n "$line" ] || continue
    # shellcheck disable=SC2086
    "$HERE/job.sh" "$core" $line
  done
}
echo "$(date -Is) start: $total jobs, cores $CORES, load $(cut -d' ' -f1-3 /proc/loadavg)"
for core in ${CORES//,/ }; do
  worker "$core" &
  echo $! >> "$C/workers.pids"
done
wait
echo "$(date -Is) end, load $(cut -d' ' -f1-3 /proc/loadavg)"
date -Is > "$C/DONE"
