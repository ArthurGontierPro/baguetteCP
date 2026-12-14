#!/bin/bash
# agent-sparse (D-0392): the scheduler of campaign `sparse`, detached, on fataepyc-07. Reads JOBS (one run per line:
# NAME ENV FLAGS FZN, job.sh's arguments) and starts each run whose NAME.done is absent, while
#   - at most MAXJ runs of this campaign hold their lock (C/out/NAME.lock),
#   - at most 88 of arthur's main and veripb processes run on the node (every session's; the node cap is 92),
#   - the node's other users use less than 4 cores (OTHERCPU 400: another experiment has priority),
#   - the proofs held in C/proofs total less than CAPGB GB (default 300; D-0394, so that the proofs held at once stay
#     well under a terabyte: a run already started keeps writing, a new one waits),
#   - and neither C/ALARM (a rejected proof, written by job.sh) nor C/STOP exists.
# Each run's job PID goes to C/out/NAME.pid (cleanup by that file only); this script's to C/sched.pid.
#   C=<dir under /scratch/arthur/sparse> BIN=<binary> TOOLS=<dir of job.sh, stamp.py> [TL=300] [CAPGB=300] sched.sh JOBS MAXJ
set -u
JOBS="$1"; MAXJ="$2"
export C BIN TOOLS TL="${TL:-300}"
mkdir -p "$C/out"; echo $$ > "$C/sched.pid"
md5sum "$BIN" > "$C/binary.md5"; { date -Is; uptime; } > "$C/start.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|veripb)'; }
mine() { find "$C/out" -maxdepth 1 -name '*.lock' -type d | wc -l; }
held() { local h; h=$(du -s --block-size=1G "$C/proofs" 2>/dev/null | cut -f1); echo "${h:-0}"; }
other() { ps -eo user:32,pcpu --no-headers | awk '$1 != "arthur" && $1 != "root" {s += $2} END {print int(s)}'; }
while read -r N E F Z; do
  [ -n "$N" ] || continue
  [ -f "$C/out/$N.done" ] && continue
  while [ "$(busy)" -ge 88 ] || [ "$(mine)" -ge "$MAXJ" ] || [ "$(other)" -ge 400 ] || [ "$(held)" -ge "${CAPGB:-300}" ] || [ -e "$C/ALARM" ] || [ -e "$C/STOP" ]; do
    [ -e "$C/ALARM" ] && { echo "ALARM: stopped $(date -Is)" >> "$C/sched.log"; wait; exit 1; }
    [ -e "$C/STOP" ] && { echo "STOP: stopped $(date -Is)" >> "$C/sched.log"; wait; exit 1; }
    sleep 15
  done
  bash "$TOOLS/job.sh" "$N" "$E" "$F" "$Z" &
  echo $! > "$C/out/$N.pid"
  sleep 1
done < "$JOBS"
wait
{ date -Is; uptime; } > "$C/end.txt"
