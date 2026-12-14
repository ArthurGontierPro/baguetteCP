#!/bin/bash
# agent-checkcost (D-0386), on fataepyc-04: the measurement build with VeriPB's general PB watcher keeping its
# watched-but-not-contributing literals in a hash map instead of a vector searched linearly
# (veripb-fixwatch, a MEASUREMENT of what that search costs; never a checker of record), on the regen proofs,
# CAP seconds each, at once. fixwatch.sh LIST REGENDIR OUTDIR CAP
set -u
LIST="$1"; REG="$2"; OUT="$3"; CAP="$4"
mkdir -p "$OUT"; echo $$ > "$OUT/fixwatch.pid"
md5sum /scratch/arthur/checkcost/bin/veripb-fixwatch > "$OUT/binary.md5"
while read -r i; do
  [ -n "$i" ] || continue
  ( VERIPB_PROF_OUT="$OUT/$i.prof.txt" VERIPB_PROF_LINES="$OUT/$i.prof.lines" exec timeout -k 30 "$CAP" \
      systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
      /scratch/arthur/checkcost/bin/veripb-fixwatch "$REG/$i.opb" "$REG/$i.pbp" ) > "$OUT/$i.vp" 2>&1 &
  echo $! > "$OUT/$i.pid"
  touch "$OUT/$i.prof.bin"
done < "$LIST"
wait
