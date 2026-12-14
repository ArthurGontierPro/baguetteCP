#!/bin/bash
# agent-checkcost (D-0387), on fataepyc-04, detached. Solver-only probes of the trace-line pool's
# policies: each instance of LIST under each configuration of CONFIGS (a file, one line "NAME ENV..."),
# the series' flags and limits, no 1 200 s kill (equal nodes), BAGUETTE_DIAG=1 for the pool's counters;
# keeps the counters, the proof's size and `f` line, /usr/bin/time's wall, user and peak RSS, and deletes
# the proof. At most 84 of arthur's solver and checker processes on the node, MAXJOBS of this script.
#   probe2.sh BIN LIST FZNDIR CONFIGS OUT MAXJOBS
# Pidfiles OUT/<id>.<name>.pid (timeout PIDs), the launcher's OUT/probe2.pid; cleanup by those only.
set -u
BIN="$1"; LIST="$2"; FZN="$3"; CONF="$4"; OUT="$5"; MAXJ="$6"
mkdir -p "$OUT"; echo $$ > "$OUT/probe2.pid"
md5sum "$BIN" > "$OUT/binary.md5"; cp "$CONF" "$OUT/configs.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|m0|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.pid; do [ -e "$f" ] || continue; case "$f" in */probe2.pid) continue ;; esac; [ -e "${f%.pid}.done" ] && continue; n=$((n + 1)); done; echo $n; }
while read -r name envs; do
  [ -n "$name" ] || continue
  while read -r i; do
    [ -n "$i" ] || continue
    L="$OUT/$i.$name"
    [ -e "$L.pid" ] && continue
    while [ "$(busy)" -ge 84 ] || [ "$(mine)" -ge "$MAXJ" ]; do sleep 15; done
    (
      ( ulimit -v 16777216
        # shellcheck disable=SC2086
        exec env BAGUETTE_DIAG=1 $envs timeout -k 30 7200 systemd-run --user --scope -q -p MemoryMax=32G \
          /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
          "$BIN" --stats --max-heap-mb 8192 --proof "$L" "$FZN/$i.fzn" ) > "$L.out" 2> "$L.err2" &
      echo $! > "$L.pid"
      wait $!
      rc=$?
      grep -o 'trace reuse.*' "$L.err2" > "$L.pool"
      grep -E '^stats: (nodes|conflicts) ' "$L.err2" > "$L.counts"
      head -2 "$L.pbp" | tail -1 > "$L.fline" 2> /dev/null
      stat -c %s "$L.pbp" > "$L.size" 2> /dev/null
      find "$OUT" -maxdepth 1 \( -name "$i.$name.pbp" -o -name "$i.$name.opb" -o -name "$i.$name.err2" \) -delete
      echo "rc=$rc" > "$L.done"
    ) &
    sleep 1
  done < "$LIST"
done < "$CONF"
wait
