#!/bin/bash
# M21-memory-T5 (D-0326), after D-0308's fetch_fzn.sh: copy the flattened models of a list (bench/gc/*.lst) from the
# series D-0310 on fataepyc-04 (read only there; mznlib has not changed since its commit 0dec27a) into DEST, or link
# them from the tuning set's flattened files when they are there.
#   fetch_fzn.sh LIST DEST [LOCAL_FZN_DIR]
LIST=$1; DEST=$2; LOC=${3:-/scratch/arthur/lnstune/fzn}
mkdir -p "$DEST"
grep -v '^#' "$LIST" | cut -f1 | while read -r i; do
  [ -n "$i" ] || continue
  [ -s "$DEST/$i.baguette.fzn" ] && continue
  if [ -s "$LOC/$i.baguette.fzn" ]; then cp "$LOC/$i.baguette.fzn" "$DEST/"; continue; fi
  y=${i%%_*}
  scp -q -o BatchMode=yes "fataepyc-04:/scratch/arthur/series-20261202/flat/$y/work/$i.baguette.fzn" "$DEST/" < /dev/null
done
grep -v '^#' "$LIST" | cut -f1 | while read -r i; do [ -s "$DEST/$i.baguette.fzn" ] || echo "MISSING $i"; done
du -sh "$DEST"
