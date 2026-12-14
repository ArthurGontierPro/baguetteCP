#!/bin/bash
# agent-sparse (D-0392), detached, on fataepyc-07. Two arms of one instance at the same time, at EQUAL
# FLAGS and NO time limit (the search does not read the clock; the run ends where the search ends), the
# series' flags (--stats --max-heap-mb 8192, 16 GiB of address space, MemoryMax=32G), with proof
# (MODE=proof) or without (MODE=noproof). With proof, the two proofs are then checked at the same time by
# the binary of record (~/.cargo/bin/veripb 3.0.2) under MemoryMax=64G and CAP seconds, and deleted once
# judged (KEEP=1 keeps them). After isfam/checkpair.sh and solvepair.sh (D-0390).
#   pair.sh "A|BIN|ENV" "B|BIN|ENV" LIST FZNDIR OUT CAP MAXINST [MODE]
# Pidfiles: OUT/<id>.<arm>.pid (each solve's timeout), OUT/<id>.<arm>.cpid (each check), OUT/pair.pid.
set -u
IFS='|' read -r AN ABIN AENV <<< "$1"
IFS='|' read -r BN BBIN BENV <<< "$2"
LIST="$3"; FZN="$4"; OUT="$5"; CAP="$6"; MAXI="$7"; MODE="${8:-proof}"
VP=$HOME/.cargo/bin/veripb
mkdir -p "$OUT"; echo $$ > "$OUT/pair.pid"
md5sum "$ABIN" "$BBIN" "$VP" > "$OUT/binaries.md5"
printf '%s: %s\n%s: %s\nmode: %s\ncap: %s\n' "$AN" "$AENV" "$BN" "$BENV" "$MODE" "$CAP" > "$OUT/env.txt"
{ date -Is; uptime; } > "$OUT/start.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.started; do [ -e "$f" ] || continue; [ -e "${f%.started}.end" ] && continue; n=$((n + 1)); done; echo $n; }
solve() { # solve ARM BIN ENV
  local L="$OUT/$i.$1" P
  if [ "$MODE" = proof ]; then P="--proof $L"; else P="--no-proof"; fi
  ( ulimit -v 16777216
    # shellcheck disable=SC2086
    exec env $3 timeout -k 30 14400 systemd-run --user --scope -q -p MemoryMax=32G \
      /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
      "$2" --stats --max-heap-mb 8192 $P "$FZN/$i.baguette.fzn" ) > "$L.out" 2> "$L.err" &
  echo $! > "$L.pid"; wait $!; echo "rc=$?" > "$L.solved"
  stat -c %s "$L.pbp" > "$L.size" 2> /dev/null
}
check() { # check ARM
  local L="$OUT/$i.$1" t0
  t0="$(date +%s.%N)"
  ( exec timeout -k 30 "$CAP" systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
      /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.vtime" "$VP" "$L.opb" "$L.pbp" ) > "$L.vp" 2>&1 &
  echo $! > "$L.cpid"; wait $!
  echo "rc=$? wall=$(echo "$(date +%s.%N) - $t0" | bc) load=$(cut -d' ' -f1 /proc/loadavg)" > "$L.vdone"
}
while read -r i; do
  [ -n "$i" ] || continue
  [ -e "$OUT/$i.started" ] && continue
  while [ "$(busy)" -ge 84 ] || [ "$(mine)" -ge "$MAXI" ]; do sleep 20; done
  touch "$OUT/$i.started"
  (
    solve "$AN" "$ABIN" "$AENV" & solve "$BN" "$BBIN" "$BENV" & wait
    if [ "$MODE" = proof ]; then
      check "$AN" & check "$BN" & wait
      [ "${KEEP:-0}" = 1 ] || find "$OUT" -maxdepth 1 \( -name "$i.*.pbp" -o -name "$i.*.opb" \) -delete
    fi
    touch "$OUT/$i.end"
  ) &
  sleep 2
done < "$LIST"
wait
{ date -Is; uptime; } > "$OUT/end.txt"
