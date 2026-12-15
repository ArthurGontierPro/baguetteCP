#!/bin/bash
# agent-sparse (D-0394): one measurement run of the heap-diagnostic build (heapdiag.patch) on fataepyc-07, its PID in
# OUT/NAME.pid. Prints the heapdiag lines at exit.
#   hd_run.sh BIN OUT NAME FZN "ENV" FLAGS...
set -u
BIN="$1"; OUT="$2"; N="$3"; F="$4"; E="$5"; shift 5
mkdir -p "$OUT"
( ulimit -v 33554432
  # shellcheck disable=SC2086
  exec env BAGUETTE_HEAPDIAG=1 $E timeout -k 30 3600 systemd-run --user --scope -q -p MemoryMax=32G \
    /usr/bin/time -f 'rss_kb=%M wall=%e' "$BIN" --stats "$@" "$F" ) > "$OUT/$N.out" 2> "$OUT/$N.err" &
echo $! > "$OUT/$N.pid"; wait $!; echo "rc=$?" >> "$OUT/$N.err"
