#!/bin/bash
# agent-isfam (D-0390 section 6d), on fataepyc-07, detached. Each instance in one slot: solved once per
# arm, old then new, one at a time, under `perf stat -e instructions:u` (the user-space instruction
# count, which the node's load does not move: the scaling lane's measure), with the series' flags and
# no time limit (16 GiB of address space, MemoryMax=32G); stdout, counters, .opb and .pbp compared;
# with CHECK=<file>, the new arm's proof of each listed instance checked by the binary of record
# (~/.cargo/bin/veripb 3.0.2) under MemoryMax=64G and 3 660 s; proofs deleted.
#   solveinstr.sh OLDBIN "OLDENV" NEWBIN "NEWENV" LIST FZNDIR OUT MAXINST
set -u
OLD="$1"; OENV="$2"; NEW="$3"; NENV="$4"; LIST="$5"; FZN="$6"; OUT="$7"; MAXI="$8"
mkdir -p "$OUT"; echo $$ > "$OUT/solveinstr.pid"
md5sum "$OLD" "$NEW" > "$OUT/binaries.md5"; printf 'old: %s\nnew: %s\n' "$OENV" "$NENV" > "$OUT/env.txt"
{ date -Is; uptime; } > "$OUT/start.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.slot; do [ -e "$f" ] || continue; [ -e "${f%.slot}.end" ] && continue; n=$((n + 1)); done; echo $n; }
solve() { # solve ARM BIN ENV
  local L="$OUT/$i.$1"
  ( ulimit -v 16777216
    # shellcheck disable=SC2086
    exec env $3 timeout -k 30 14400 systemd-run --user --scope -q -p MemoryMax=32G \
      /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
      perf stat -x, -e instructions:u -o "$L.perf" \
      "$2" --stats --max-heap-mb 8192 --proof "$L" "$FZN/$i.baguette.fzn" ) > "$L.out" 2> "$L.err" &
  echo $! > "$L.pid"; wait $!; echo "rc=$?" > "$L.solved"
  grep -E '^stats: (nodes|conflicts|propagations) ' "$L.err" > "$L.cnt"
}
while read -r i; do
  [ -n "$i" ] || continue
  [ -e "$OUT/$i.slot" ] && continue
  while [ "$(busy)" -ge 84 ] || [ "$(mine)" -ge "$MAXI" ]; do sleep 10; done
  touch "$OUT/$i.slot"
  (
    solve old "$OLD" "$OENV"
    solve new "$NEW" "$NENV"
    { A="$OUT/$i.old"; B="$OUT/$i.new"; r=""
      cmp -s "$A.out" "$B.out" || r="$r stdout"; cmp -s "$A.cnt" "$B.cnt" || r="$r counters"
      cmp -s "$A.opb" "$B.opb" || r="$r opb"; cmp -s "$A.pbp" "$B.pbp" || r="$r pbp"
      echo "${r:-same}"; } > "$OUT/$i.cmp"
    if [ -n "${CHECK:-}" ] && grep -q -x -F "$i" "$CHECK"; then
      L="$OUT/$i.new"; t0="$(date +%s.%N)"
      ( exec timeout -k 30 3660 systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
          /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.vtime" "$HOME/.cargo/bin/veripb" "$L.opb" "$L.pbp" ) > "$L.vp" 2>&1 &
      echo $! > "$L.cpid"; wait $!
      echo "rc=$? wall=$(echo "$(date +%s.%N) - $t0" | bc) load=$(cut -d' ' -f1 /proc/loadavg)" > "$L.vdone"
    fi
    find "$OUT" -maxdepth 1 \( -name "$i.old.pbp" -o -name "$i.new.pbp" -o -name "$i.old.opb" -o -name "$i.new.opb" \) -delete
    touch "$OUT/$i.end"
  ) &
  sleep 1
done < "$LIST"
wait
{ date -Is; uptime; } > "$OUT/end.txt"
