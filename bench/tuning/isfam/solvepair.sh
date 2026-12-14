#!/bin/bash
# agent-isfam (D-0390), on fataepyc-07, detached. Solves each instance with two binaries at the
# same time, at EQUAL NODES (no time limit: the search does not read the clock), with the
# series' flags (--stats --max-heap-mb 8192 --proof, 16 GiB of address space, MemoryMax=32G),
# then compares stdout, the counters and the proof bytes, and deletes the proofs unless KEEP=1.
# With CHECK=<file>, the new arm's proof of every instance listed in that file is checked by the binary
# of record (~/.cargo/bin/veripb 3.0.2) under MemoryMax=64G and 3 660 s before the proofs are deleted.
#   solvepair.sh OLDBIN "OLDENV" NEWBIN "NEWENV" LIST FZNDIR OUT MAXINST
# Pidfiles: OUT/<id>.{old,new}.pid (the timeout of each solve), OUT/solvepair.pid (this script).
set -u
OLD="$1"; OENV="$2"; NEW="$3"; NENV="$4"; LIST="$5"; FZN="$6"; OUT="$7"; MAXI="$8"
mkdir -p "$OUT"; echo $$ > "$OUT/solvepair.pid"
md5sum "$OLD" "$NEW" > "$OUT/binaries.md5"; printf 'old: %s\nnew: %s\n' "$OENV" "$NENV" > "$OUT/env.txt"
{ date -Is; uptime; } > "$OUT/start.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.old.pid; do [ -e "$f" ] || continue; [ -e "${f%.old.pid}.end" ] && continue; n=$((n + 1)); done; echo $n; }
solve() { # solve ARM BIN ENV
  local L="$OUT/$i.$1"
  ( ulimit -v 16777216
    # shellcheck disable=SC2086
    exec env $3 timeout -k 30 14400 systemd-run --user --scope -q -p MemoryMax=32G \
      /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
      "$2" --stats --max-heap-mb 8192 --proof "$L" "$FZN/$i.baguette.fzn" ) > "$L.out" 2> "$L.err" &
  echo $! > "$L.pid"; wait $!; echo "rc=$?" > "$L.solved"
}
while read -r i; do
  [ -n "$i" ] || continue
  [ -e "$OUT/$i.old.pid" ] && continue
  while [ "$(busy)" -ge 84 ] || [ "$(mine)" -ge "$MAXI" ]; do sleep 10; done
  (
    solve old "$OLD" "$OENV" & solve new "$NEW" "$NENV" & wait
    { cmp -s "$OUT/$i.old.out" "$OUT/$i.new.out" && echo "stdout same" || echo "stdout DIFFERS"
      grep -E '^stats: (nodes|conflicts|propagations) ' "$OUT/$i.old.err" > "$OUT/$i.old.cnt"
      grep -E '^stats: (nodes|conflicts|propagations) ' "$OUT/$i.new.err" > "$OUT/$i.new.cnt"
      cmp -s "$OUT/$i.old.cnt" "$OUT/$i.new.cnt" && echo "counters same" || echo "counters DIFFER"
      cmp -s "$OUT/$i.old.opb" "$OUT/$i.new.opb" && echo "opb same" || echo "opb DIFFERS"
      cmp -s "$OUT/$i.old.pbp" "$OUT/$i.new.pbp" && echo "pbp same" || echo "pbp DIFFERS"
      echo "pbp_bytes old $(stat -c %s "$OUT/$i.old.pbp" 2>/dev/null) new $(stat -c %s "$OUT/$i.new.pbp" 2>/dev/null)"
      echo "old $(cat "$OUT/$i.old.time" | tail -1)"; echo "new $(cat "$OUT/$i.new.time" | tail -1)"
    } > "$OUT/$i.cmp"
    if [ -n "${CHECK:-}" ] && grep -q -x -F "$i" "$CHECK"; then
      L="$OUT/$i.new"; t0="$(date +%s.%N)"
      ( exec timeout -k 30 3660 systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
          /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.vtime" "$HOME/.cargo/bin/veripb" "$L.opb" "$L.pbp" ) > "$L.vp" 2>&1 &
      echo $! > "$L.cpid"; wait $!
      echo "rc=$? wall=$(echo "$(date +%s.%N) - $t0" | bc) load=$(cut -d' ' -f1 /proc/loadavg)" > "$L.vdone"
    fi
    [ "${KEEP:-0}" = 1 ] || find "$OUT" -maxdepth 1 \( -name "$i.old.pbp" -o -name "$i.new.pbp" -o -name "$i.old.opb" -o -name "$i.new.opb" \) -delete
    touch "$OUT/$i.end"
  ) &
  sleep 1
done < "$LIST"
wait
{ date -Is; uptime; } > "$OUT/end.txt"
