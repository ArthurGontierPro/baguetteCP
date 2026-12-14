#!/bin/bash
# agent-isfam (D-0390), on fataepyc-07, detached. For each instance: one solve with BIN under "ENV"
# (the series' flags, no time limit, 16 GiB of address space, MemoryMax=32G), the proof kept; the
# rewritten copy with the settled follow-ups hinted (hint_settled.py, a MEASUREMENT of that proof shape);
# then four checks at once, each under MemoryMax=64G and CAP seconds: the binary of record
# (~/.cargo/bin/veripb 3.0.2) on the proof (off) and on the hinted copy (offh), and the measurement
# build with the hash map in the general PB watcher (FIXBIN, never a checker of record) on both
# (fix, fixh). Proofs deleted once checked.
#   checkexp.sh BIN "ENV" FIXBIN LIST FZNDIR OUT CAP MAXINST
# Pidfiles: OUT/<id>.solve.pid, OUT/<id>.<arm>.cpid (timeout PIDs), OUT/checkexp.pid.
set -u
BIN="$1"; ENVS="$2"; FIX="$3"; LIST="$4"; FZN="$5"; OUT="$6"; CAP="$7"; MAXI="$8"
VP=$HOME/.cargo/bin/veripb
HS=/cluster/arthur/baguette-results/isfam/scripts/hint_settled.py
mkdir -p "$OUT"; echo $$ > "$OUT/checkexp.pid"
md5sum "$BIN" "$VP" "$FIX" > "$OUT/binaries.md5"; echo "$ENVS" > "$OUT/env.txt"
{ date -Is; uptime; } > "$OUT/start.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.solve.pid; do [ -e "$f" ] || continue; [ -e "${f%.solve.pid}.end" ] && continue; n=$((n + 1)); done; echo $n; }
check() { # check ARM CHECKER PBP
  local L="$OUT/$i.$1" t0
  t0="$(date +%s.%N)"
  ( exec timeout -k 30 "$CAP" systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
      /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.vtime" "$2" "$OUT/$i.opb" "$3" ) > "$L.vp" 2>&1 &
  echo $! > "$L.cpid"; wait $!
  echo "rc=$? wall=$(echo "$(date +%s.%N) - $t0" | bc) load=$(cut -d' ' -f1 /proc/loadavg)" > "$L.vdone"
}
while read -r i; do
  [ -n "$i" ] || continue
  [ -e "$OUT/$i.solve.pid" ] && continue
  while [ "$(busy)" -ge 84 ] || [ "$(mine)" -ge "$MAXI" ]; do sleep 20; done
  (
    L="$OUT/$i"
    ( ulimit -v 16777216
      # shellcheck disable=SC2086
      exec env $ENVS timeout -k 30 14400 systemd-run --user --scope -q -p MemoryMax=32G \
        /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
        "$BIN" --stats --max-heap-mb 8192 --proof "$L" "$FZN/$i.baguette.fzn" ) > "$L.out" 2> "$L.err" &
    echo $! > "$L.solve.pid"; wait $!; echo "rc=$?" > "$L.solved"
    stat -c %s "$L.pbp" > "$L.size" 2> /dev/null
    python3 "$HS" "$L.pbp" "$L.h.pbp" 2> "$L.hint"
    check off "$VP" "$L.pbp" & check offh "$VP" "$L.h.pbp" &
    check fix "$FIX" "$L.pbp" & check fixh "$FIX" "$L.h.pbp" & wait
    find "$OUT" -maxdepth 1 \( -name "$i.pbp" -o -name "$i.h.pbp" -o -name "$i.opb" \) -delete
    touch "$L.end"
  ) &
  sleep 2
done < "$LIST"
wait
{ date -Is; uptime; } > "$OUT/end.txt"
