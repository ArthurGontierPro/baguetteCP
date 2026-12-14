#!/bin/bash
# agent-checkcost (D-0386): the unit and model suites with BAGUETTE_TRACE_REUSE=on, in a clone, to see what a
# default change would break. runtest_on.sh CLONE OUT
set -u
C="$1"; OUT="$2"
export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
eval "$(opam env --switch=baguette)"
cd "$C" || exit 1
mkdir -p "$OUT"; echo $$ > "$OUT/runtest_on.pid"
( ulimit -v 4000000; export BAGUETTE_TRACE_REUSE=on; /usr/bin/time -f 'peak_rss_kb=%M wall=%e' -o "$OUT/runtest_on.time" timeout 1800 dune runtest --root . --force -j 8 ) > "$OUT/runtest_on.log" 2>&1
echo "runtest_on rc=$? ok=$(grep -c -E '^ok ' "$OUT/runtest_on.log") $(cat "$OUT/runtest_on.time")" >> "$OUT/summary.txt"
echo done >> "$OUT/summary.txt"
