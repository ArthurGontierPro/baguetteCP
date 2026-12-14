#!/bin/bash
# agent-checkcost (D-0386), run on fataepyc-04, detached. One arm of proofs at EQUAL NODES: each instance
# of LIST solved again by BIN with the environment ENV (a quoted list of VAR=value), the series'
# flags and limits (16 GiB, MemoryMax=32G, `--stats --max-heap-mb 8192 --proof`) but no 1 200 s kill
# (the search does not read the clock, so the run ends at the node where regen.sh's ended; the stdout is
# compared with regen's), then checked by the REAL VeriPB 3.0.2 (~/.cargo/bin/veripb) under CAP seconds
# and MemoryMax=64G. With CHECK_OLD=1 the regen proof of the same instance is checked by the real
# veripb at the same time, so the two checks share the node's load.
#   pair.sh BIN LIST REGENDIR OUTDIR CAP MAXRUNS "ENV" [CHECK_OLD]
# None launched while arthur runs 90 or more solver and checker processes on the node; at most MAXRUNS
# instances of this script at once. Pidfiles: OUTDIR/<id>.{solve,new,old}.pid (timeout PIDs).
set -u
BIN="$1"; LIST="$2"; REG="$3"; OUT="$4"; CAP="$5"; MAXRUNS="$6"; ENVS="$7"; CHECK_OLD="${8:-0}"
VP=$HOME/.cargo/bin/veripb
mkdir -p "$OUT"
echo $$ > "$OUT/pair.pid"
md5sum "$BIN" "$VP" > "$OUT/binaries.md5"
echo "$ENVS" > "$OUT/env.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|m0|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.solve.pid; do [ -e "$f" ] || continue; [ -e "${f%.solve.pid}.end" ] && continue; n=$((n + 1)); done; echo $n; }
check() { # check PROOFPREFIX TAG
  local L="$1" T="$2" t0
  t0="$(date +%s.%N)"
  ( exec timeout -k 30 "$CAP" systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
      /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$OUT/$(basename "$L").$T.vtime" "$VP" "$L.opb" "$L.pbp" ) \
    > "$OUT/$(basename "$L").$T.vp" 2>&1 &
  echo $! > "$OUT/$(basename "$L").$T.pid"
  wait $!
  echo "rc=$? wall=$(echo "$(date +%s.%N) - $t0" | bc) load=$(cut -d' ' -f1 /proc/loadavg)" > "$OUT/$(basename "$L").$T.vdone"
}
while read -r i; do
  [ -n "$i" ] || continue
  L="$OUT/$i"
  [ -e "$L.solve.pid" ] && continue
  while [ "$(busy)" -ge 88 ] || [ "$(mine)" -ge "$MAXRUNS" ]; do sleep 20; done
  (
    t0="$(date +%s.%N)"
    ( ulimit -v 16777216
      # shellcheck disable=SC2086
      exec env $ENVS timeout -k 30 10800 systemd-run --user --scope -q -p MemoryMax=32G \
        /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.time" \
        "$BIN" --stats --max-heap-mb 8192 --proof "$L" "$REG/$i.fzn" ) > "$L.out" 2> "$L.err" &
    echo $! > "$L.solve.pid"
    wait $!
    rc=$?
    echo "rc=$rc wall=$(echo "$(date +%s.%N) - $t0" | bc)" > "$L.solved"
    if cmp -s "$L.out" "$REG/$i.out"; then echo same > "$L.stdout"; else echo differs > "$L.stdout"; fi
    if [ "$CHECK_OLD" = 1 ]; then check "$REG/$i" old & fi
    check "$L" new
    wait
    touch "$L.end"
  ) &
  sleep 2
done < "$LIST"
wait
