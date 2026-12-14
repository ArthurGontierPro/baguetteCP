#!/bin/bash
# agent-checkcost (D-0386), run on fataepyc-04, detached. The solver's cost of a proof-side change at EQUAL
# NODES: each instance of LIST solved by OLDBIN (environment unchanged) and by NEWBIN under "ENV" at the
# same time, the series' flags and limits but no 1 200 s kill; wall, user and system seconds and peak RSS
# by /usr/bin/time, the stdout of the two compared, the proofs deleted once measured.
#   solvepair.sh OLDBIN NEWBIN LIST FZNDIR OUTDIR MAXPAIRS "ENV"
# FZNDIR holds <id>.fzn. Pidfiles OUTDIR/<id>.{old,new}.pid; at most MAXPAIRS pairs at once, none
# launched while arthur runs 88 or more solver and checker processes on the node.
set -u
OLD="$1"; NEW="$2"; LIST="$3"; FZN="$4"; OUT="$5"; MAXP="$6"; ENVS="$7"
mkdir -p "$OUT"
echo $$ > "$OUT/solvepair.pid"
md5sum "$OLD" "$NEW" > "$OUT/binaries.md5"
echo "$ENVS" > "$OUT/env.txt"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|m0|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.old.pid; do [ -e "$f" ] || continue; [ -e "${f%.old.pid}.end" ] && continue; n=$((n + 1)); done; echo $n; }
one() { # one ARM BIN ENV
  local L="$OUT/$i.$1"
  ( ulimit -v 16777216
    # shellcheck disable=SC2086
    exec env $3 timeout -k 30 10800 systemd-run --user --scope -q -p MemoryMax=32G \
      /usr/bin/time -f 'rss_kb=%M wall=%e user=%U sys=%S' -o "$L.time" \
      "$2" --stats --max-heap-mb 8192 --proof "$L" "$FZN/$i.fzn" ) > "$L.out" 2> "$L.err" &
  echo $! > "$L.pid"
  wait $!
  echo "rc=$?" > "$L.done"
}
while read -r i; do
  [ -n "$i" ] || continue
  [ -e "$OUT/$i.old.pid" ] && continue
  while [ "$(busy)" -ge 86 ] || [ "$(mine)" -ge "$MAXP" ]; do sleep 20; done
  (
    one old "$OLD" "" &
    one new "$NEW" "$ENVS" &
    wait
    if cmp -s "$OUT/$i.old.out" "$OUT/$i.new.out"; then echo same > "$OUT/$i.stdout"; else echo differs > "$OUT/$i.stdout"; fi
    stat -c %s "$OUT/$i.old.pbp" "$OUT/$i.new.pbp" > "$OUT/$i.sizes" 2> /dev/null
    rm -f "$OUT/$i.old.pbp" "$OUT/$i.new.pbp" "$OUT/$i.old.opb" "$OUT/$i.new.opb"
    touch "$OUT/$i.end"
  ) &
  sleep 2
done < "$LIST"
wait
