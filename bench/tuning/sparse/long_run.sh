#!/bin/bash
# agent-sparse (D-0394): one run with the series' flags and a longer time limit, its PID in OUT/NAME.pid.
#   long_run.sh BIN OUT NAME FZN "ENV" TL FLAGS...
set -u
BIN="$1"; OUT="$2"; N="$3"; F="$4"; E="$5"; TL="$6"; shift 6
mkdir -p "$OUT"
( ulimit -v 16777216
  # shellcheck disable=SC2086
  exec env $E timeout -k 30 $((TL + 600)) systemd-run --user --scope -q -p MemoryMax=32G \
    /usr/bin/time -f 'rss_kb=%M wall=%e' "$BIN" --stats --max-heap-mb 8192 --time-limit "$TL" "$@" "$F" ) \
  > "$OUT/$N.out" 2> "$OUT/$N.err" &
echo $! > "$OUT/$N.pid"; wait $!; echo "rc=$?" >> "$OUT/$N.err"
