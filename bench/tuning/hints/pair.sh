#!/bin/bash
# agent-hints (D-0397), on fataepyc-07, detached. D-0393's dec.sh with an optional node budget: per line
# "ID [N]" of LIST, OLDBIN (environment unchanged) and NEWBIN under "ENV" solve the instance at the same
# time (the series' flags and limits: --stats --max-heap-mb 8192 --proof, 16 GiB of address space,
# MemoryMax=32G; BAGUETTE_NODE_LIMIT=N when N is given, else the whole search, which does not read the
# clock), their stdouts are compared, then both proofs are checked by the checker of record
# (~/.cargo/bin/veripb 3.0.2) at the same time, each under MemoryMax=64G and CAP seconds. Proofs
# deleted once checked.
#   pair.sh OLDBIN NEWBIN LIST FZNDIR OUT CAP MAXINST "ENV"
# At most MAXINST instances at once, none launched while arthur runs BUSYMAX (84) or more solver and
# checker processes, nor while /scratch has less than 400 GB free. Pidfiles OUT/<id>.{old,new}.pid
# (solves) and OUT/<id>.{old,new}.cpid (checks), the timeout's PID; the driver's in OUT/pair.pid.
set -u
OLD="$1"; NEW="$2"; LIST="$3"; FZN="$4"; OUT="$5"; CAP="$6"; MAXI="$7"; ENVS="$8"
VP=$HOME/.cargo/bin/veripb
# PROF=1: the measurement build of D-0386 (veripb-prof) instead, with its per-rule records
# (<id>.<arm>.prof.lines, microseconds) -- never for a decisive run
[ "${PROF:-0}" = 1 ] && VP=/scratch/arthur/hints/bin/veripb-prof
mkdir -p "$OUT"; echo $$ > "$OUT/pair.pid"
md5sum "$OLD" "$NEW" "$VP" > "$OUT/binaries.md5"; echo "$ENVS" > "$OUT/env.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|m0|mo|h[0-9]|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.old.pid; do [ -e "$f" ] || continue; [ -e "${f%.old.pid}.end" ] && continue; n=$((n + 1)); done; echo $n; }
freegb() { df -BG --output=avail /scratch | tail -1 | tr -dc 0-9; }
# the proofs this directory holds now, in GB (the node rule: under 300 GB at once)
heldgb() { find "$OUT" -maxdepth 1 -name '*.pbp' -printf '%s\n' | awk '{s+=$1} END {printf "%d", s/1e9}'; }
solve() { # solve ARM BIN ENV
  local L="$OUT/$i.$1"
  ( ulimit -v 16777216
    # shellcheck disable=SC2086
    exec env $NODEENV $3 timeout -k 30 14400 systemd-run --user --scope -q -p MemoryMax=32G \
      /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
      "$2" --stats --max-heap-mb 8192 --proof "$L" "$FZN/$i.fzn" ) > "$L.out" 2> "$L.err" &
  echo $! > "$L.pid"; wait $!; echo "rc=$?" > "$L.solved"
}
check() { # check ARM
  local L="$OUT/$i.$1" t0
  t0="$(date +%s.%N)"
  ( export VERIPB_PROF_OUT="$L.prof.txt" VERIPB_PROF_LINES="$L.prof.lines"
    exec timeout -k 30 "$CAP" systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
      /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.vtime" "$VP" "$L.opb" "$L.pbp" ) > "$L.vp" 2>&1 &
  echo $! > "$L.cpid"; wait $!
  echo "rc=$? wall=$(echo "$(date +%s.%N) - $t0" | bc) load=$(cut -d' ' -f1 /proc/loadavg)" > "$L.vdone"
  stat -c %s "$L.pbp" > "$L.size" 2> /dev/null
  find "$OUT" -maxdepth 1 \( -name "$i.$1.pbp" -o -name "$i.$1.opb" \) -delete
}
while read -r i n; do
  [ -n "$i" ] || continue
  [ -e "$OUT/$i.old.pid" ] && continue
  while [ "$(busy)" -ge "${BUSYMAX:-84}" ] || [ "$(mine)" -ge "$MAXI" ] || [ "$(freegb)" -lt 400 ] \
    || [ "$(heldgb)" -ge "${HELDMAX:-200}" ]; do sleep 20; done
  if [ -n "${n:-}" ]; then NODEENV="BAGUETTE_NODE_LIMIT=$n"; else NODEENV=""; fi
  (
    solve old "$OLD" "" & solve new "$NEW" "$ENVS" & wait
    if cmp -s "$OUT/$i.old.out" "$OUT/$i.new.out"; then echo same > "$OUT/$i.stdout"; else echo differs > "$OUT/$i.stdout"; fi
    check old & check new & wait
    touch "$OUT/$i.end"
  ) &
  sleep 2
done < "$LIST"
wait
echo done > "$OUT/pair.done"
