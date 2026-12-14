#!/bin/bash
# agent-checkcost (D-0386): how many repeats the trace-line pool still catches at smaller caps (solver only,
# BAGUETTE_DIAG=1's pool counters, the proof's size; the proofs deleted). capprobe.sh LIST FZNDIR OUT "CAPS"
set -u
LIST="$1"; FZN="$2"; OUT="$3"; CAPS="$4"
BIN=/scratch/arthur/checkcost/bin/main-reuse-fix.exe
mkdir -p "$OUT"; echo $$ > "$OUT/capprobe.pid"
while read -r i; do
  [ -n "$i" ] || continue
  for c in $CAPS; do
    ( L="$OUT/$i.c$c"
      ( ulimit -v 16777216; export BAGUETTE_DIAG=1 BAGUETTE_TRACE_REUSE=$c
        exec timeout -k 30 7200 systemd-run --user --scope -q -p MemoryMax=32G /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
          "$BIN" --stats --max-heap-mb 8192 --proof "$L" "$FZN/$i.fzn" ) > /dev/null 2> "$L.err"
      stat -c %s "$L.pbp" > "$L.size"; rm -f "$L.pbp" "$L.opb" ) &
  done
done < "$LIST"
wait
