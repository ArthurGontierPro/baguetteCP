#!/bin/bash
# agent-checkcost (D-0386), run on fataepyc-04, detached. Runs each instance of LIST again exactly as
# regen.sh did, with BAGUETTE_PROOF_ORIGINS=<id>.origins (the writer's measurement switch: every id
# with the origin of the line that wrote it) and no 1 200 s limit (the search does not read the clock,
# so it ends where regen's run ended), then compares the proof with regen's byte for byte and keeps
# only the origins file when they are equal.
#   originrun.sh BIN LIST REGENDIR OUTDIR MAXMINE
# None launched while arthur runs 90 or more solver and checker processes on the node.
set -u
BIN="$1"; LIST="$2"; REG="$3"; OUT="$4"; MAXMINE="$5"
mkdir -p "$OUT"
echo $$ > "$OUT/originrun.pid"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main\.exe|m0\.exe|veripb|veripb-prof)$'; }
mine() { local n=0 f; for f in "$OUT"/*.pid; do [ -e "$f" ] || continue; case "$f" in */originrun.pid) continue ;; esac; [ -e "${f%.pid}.done" ] && continue; n=$((n + 1)); done; echo $n; }
while read -r i; do
  [ -n "$i" ] || continue
  L="$OUT/$i"
  [ -e "$L.pid" ] && continue
  while [ "$(busy)" -ge 90 ] || [ "$(mine)" -ge "$MAXMINE" ]; do sleep 20; done
  (
    ( ulimit -v 16777216
      BAGUETTE_PROOF_ORIGINS="$L.origins" exec timeout -k 30 7200 systemd-run --user --scope -q -p MemoryMax=32G \
        /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.time" \
        "$BIN" --stats --max-heap-mb 8192 --proof "$L" "$REG/$i.fzn" ) > "$L.out" 2> "$L.err" &
    echo $! > "$L.pid"
    wait $!
    rc=$?
    if cmp -s "$L.pbp" "$REG/$i.pbp" && cmp -s "$L.opb" "$REG/$i.opb"; then same=1; else same=0; fi
    echo "rc=$rc same=$same" > "$L.done"
    [ "$same" = 1 ] && rm -f "$L.pbp" "$L.opb"
  ) &
  sleep 2
done < "$LIST"
wait
