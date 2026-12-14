#!/bin/bash
# agent-checkcost (D-0386), on fataepyc-04: a flat `perf` profile (self time per function, 60 s at
# 499 Hz) of one running veripb-prof check of profcheck*.sh, found from its pidfile.
#   perfsnap.sh DIR ID [SECONDS]
set -u
DIR="$1"; i="$2"; S="${3:-60}"
top="$(cat "$DIR/$i.prof.pid")"
pid=""
for p in $(pgrep -u arthur -x veripb-prof); do
  q=$p
  while [ "$q" -gt 1 ]; do
    [ "$q" = "$top" ] && { pid=$p; break 2; }
    q="$(ps -o ppid= -p "$q" | tr -d ' ')"
    [ -n "$q" ] || break
  done
done
[ -n "$pid" ] || { echo "no veripb-prof under $top"; exit 1; }
perf record -q -F 499 -p "$pid" -o "$DIR/$i.perf.data" -- sleep "$S" 2> /dev/null
perf report -q --stdio --no-children -i "$DIR/$i.perf.data" --sort symbol 2> /dev/null \
  | grep -v '^$' | head -25 | cut -c1-150 > "$DIR/$i.perf.txt"
rm -f "$DIR/$i.perf.data"
cat "$DIR/$i.perf.txt"
