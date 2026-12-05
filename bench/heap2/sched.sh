#!/bin/bash
# M21-memory-T6 (D-0334): bench/gc/sched.sh with MEMPER, the GiB a run may take (default 16), in the memory check.
# M21-memory-T5 (D-0326), after D-0315's bench/tuning/pb/sched.sh. sched.sh JOBS: each line "NAME ENV FLAGS FZN"
# through job.sh, in file order. Re-checked every 10 s before each launch:
#   - at most MAXP of mine running (the PIDs of my job.sh in JOBS.pids, checked by kill -0);
#   - arthur's main* + veripb processes on the node under NODECAP, mine included;
#   - the memory limits of my runs (16 GiB of address space each) under a quarter of the node's available memory;
#   - /scratch has at least MINFREE GB free, and the campaign's proofs on disk are under PROOFCAP GB;
#   - no $C/STOP file (running jobs then finish by their own --time-limit).
# MAXP is re-read from $C/MAXP when that file exists, so that two campaigns can share one budget.
JOBS=$1; MAXP=${MAXP:-12}; NODECAP=${NODECAP:-84}; MINFREE=${MINFREE:-2000}; PROOFCAP=${PROOFCAP:-200}
proofs() { if [ -d "$C/proofs" ]; then du -s -BG "$C/proofs" 2> /dev/null | cut -f1 | tr -dc 0-9; else echo 0; fi; }
: > "$JOBS.pids"
running() { local n=0; for p in $(cat "$JOBS.pids"); do kill -0 "$p" 2> /dev/null && n=$((n + 1)); done; echo $n; }
node() { ps -u arthur -o comm= | grep -cE '^(main|veripb)'; }
avail() { free -g | awk '/^Mem:/ {print $7}'; }
echo "first launch $(date -Is) node=$(node) avail=$(avail)" > "$JOBS.started"
while read -r line; do
  [ -z "$line" ] && continue
  while :; do
    if [ -f "$C/STOP" ]; then echo "stopped $(date -Is)" > "$JOBS.stopped"; wait; exit 0; fi
    [ -s "$C/MAXP" ] && MAXP=$(tr -dc 0-9 < "$C/MAXP")
    mine=$(running)
    n=$(node)
    free=$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)
    if [ "$mine" -lt "$MAXP" ] && [ "$n" -lt "$NODECAP" ] && [ $(((mine + 1) * ${MEMPER:-16} * 4)) -lt "$(avail)" ] \
      && [ "$free" -gt "$MINFREE" ] && [ "$(proofs)" -lt "$PROOFCAP" ]; then break; fi
    sleep 10
  done
  echo "$(date -Is) node=$n mine=$mine $line" | cut -d" " -f1-4 >> "$JOBS.launchlog"
  # shellcheck disable=SC2086
  ALWAYS_MD5=$ALWAYS_MD5 PROBE=$PROBE ADDR_KB=$ADDR_KB MEMMAX=$MEMMAX HEAPMB=$HEAPMB "$TOOLS/job.sh" $line &
  echo $! >> "$JOBS.pids"
  sleep 0.3
done < "$JOBS"
wait
echo ALLDONE > "$JOBS.done"
