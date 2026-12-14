#!/bin/bash
# agent-checkcost (D-0387), on fataepyc-04, detached. dec2.sh with several arms: each instance solved by
# BIN under every configuration of CONFIGS (one line "NAME ENV...", `off` the switch off) at the same
# time, at equal nodes, then every arm's proof checked by VeriPB 3.0.2 at the same time (MemoryMax=64G,
# CAP seconds). A PILOT for choosing among policies, not a decisive run. Proofs deleted once checked.
#   pilot.sh BIN LIST FZNDIR CONFIGS OUT CAP MAXINST
# Pidfiles OUT/<id>.<name>.pid (solves) and .cpid (checks), timeout PIDs; OUT/pilot.pid the launcher.
set -u
BIN="$1"; LIST="$2"; FZN="$3"; CONF="$4"; OUT="$5"; CAP="$6"; MAXI="$7"
VP=$HOME/.cargo/bin/veripb
mkdir -p "$OUT"; echo $$ > "$OUT/pilot.pid"; md5sum "$BIN" "$VP" > "$OUT/binaries.md5"; cp "$CONF" "$OUT/configs.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|m0|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.started; do [ -e "$f" ] || continue; [ -e "${f%.started}.end" ] && continue; n=$((n + 1)); done; echo $n; }
solve() { # solve NAME ENV
  local L="$OUT/$i.$1"
  ( ulimit -v 16777216
    # shellcheck disable=SC2086
    exec env BAGUETTE_DIAG=1 $2 timeout -k 30 10800 systemd-run --user --scope -q -p MemoryMax=32G \
      /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
      "$BIN" --stats --max-heap-mb 8192 --proof "$L" "$FZN/$i.fzn" ) > "$L.out" 2> "$L.err" &
  echo $! > "$L.pid"; wait $!; echo "rc=$?" > "$L.solved"
  grep -o 'trace reuse.*' "$L.err" > "$L.pool"
}
check() { # check NAME
  local L="$OUT/$i.$1" t0
  t0="$(date +%s.%N)"
  ( exec timeout -k 30 "$CAP" systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
      /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.vtime" "$VP" "$L.opb" "$L.pbp" ) > "$L.vp" 2>&1 &
  echo $! > "$L.cpid"; wait $!
  echo "rc=$? wall=$(echo "$(date +%s.%N) - $t0" | bc) load=$(cut -d' ' -f1 /proc/loadavg)" > "$L.vdone"
  stat -c %s "$L.pbp" > "$L.size" 2> /dev/null
  find "$OUT" -maxdepth 1 \( -name "$i.$1.pbp" -o -name "$i.$1.opb" \) -delete
}
while read -r i; do
  [ -n "$i" ] || continue
  [ -e "$OUT/$i.started" ] && continue
  while [ "$(busy)" -ge 84 ] || [ "$(mine)" -ge "$MAXI" ]; do sleep 20; done
  touch "$OUT/$i.started"
  (
    while read -r name envs; do [ -n "$name" ] && solve "$name" "$envs" & done < "$CONF"; wait
    while read -r name envs; do [ -n "$name" ] && check "$name" & done < "$CONF"; wait
    touch "$OUT/$i.end"
  ) &
  sleep 2
done < "$LIST"
wait
