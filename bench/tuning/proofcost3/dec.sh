#!/bin/bash
# agent-proofcost3 (D-0393), copied from agent-checkcost's dec2.sh (D-0387), on fataepyc-04, detached. The decisive runs of a proof-side change at EQUAL
# NODES, both arms of an instance together: OLDBIN (environment unchanged) and NEWBIN under "ENV" solve it
# at the same time (the series' flags and limits, no 1 200 s kill: the search does not read the clock),
# their stdouts are compared, then both proofs are checked by the binary of record (~/.cargo/bin/veripb
# 3.0.2) at the same time, each under MemoryMax=64G and CAP seconds. Proofs deleted once checked.
#   dec2.sh OLDBIN NEWBIN LIST FZNDIR OUT CAP MAXINST "ENV"
# At most MAXINST instances at once, none launched while arthur runs 84 or more solver and checker
# processes. Pidfiles OUT/<id>.{old,new}.pid (solves) and OUT/<id>.{old,new}.cpid (checks), timeout PIDs.
set -u
OLD="$1"; NEW="$2"; LIST="$3"; FZN="$4"; OUT="$5"; CAP="$6"; MAXI="$7"; ENVS="$8"
VP=$HOME/.cargo/bin/veripb
mkdir -p "$OUT"; echo $$ > "$OUT/dec2.pid"
md5sum "$OLD" "$NEW" "$VP" > "$OUT/binaries.md5"; echo "$ENVS" > "$OUT/env.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|m0|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.old.pid; do [ -e "$f" ] || continue; [ -e "${f%.old.pid}.end" ] && continue; n=$((n + 1)); done; echo $n; }
solve() { # solve ARM BIN ENV
  local L="$OUT/$i.$1"
  ( ulimit -v 16777216
    # shellcheck disable=SC2086
    exec env $3 timeout -k 30 10800 systemd-run --user --scope -q -p MemoryMax=32G \
      /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
      "$2" --stats --max-heap-mb 8192 --proof "$L" "$FZN/$i.fzn" ) > "$L.out" 2> "$L.err" &
  echo $! > "$L.pid"; wait $!; echo "rc=$?" > "$L.solved"
}
check() { # check ARM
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
  [ -e "$OUT/$i.old.pid" ] && continue
  while [ "$(busy)" -ge "${BUSYMAX:-84}" ] || [ "$(mine)" -ge "$MAXI" ]; do sleep 20; done
  (
    solve old "$OLD" "" & solve new "$NEW" "$ENVS" & wait
    if cmp -s "$OUT/$i.old.out" "$OUT/$i.new.out"; then echo same > "$OUT/$i.stdout"; else echo differs > "$OUT/$i.stdout"; fi
    check old & check new & wait
    touch "$OUT/$i.end"
  ) &
  sleep 2
done < "$LIST"
wait
