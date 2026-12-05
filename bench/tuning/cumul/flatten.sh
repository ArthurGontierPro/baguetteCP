#!/bin/bash
# M25-gap-T3 (D-0321, agent-cumul): the flattened files of a list of Challenge ids, for baguette.
#   flatten.sh IDS OUT        IDS one id per line, OUT a directory under /scratch/arthur/cumul
# An id already flattened by an earlier campaign on this node (bench/gap, the held-out set, the tuning set)
# is linked. The others are flattened with this checkout's mznlib through tools/baguette.msc, as
# bench/gap/flatten.sh does, 600 s and 16 GiB each, 8 at a time, then prepared by tools/compare/compare.py
# (the objective becomes an output variable). Failures go to OUT/flatten_fail.tsv. The PID of this script
# is written to OUT/flatten.pid.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
IDS="$1"; OUT="$2"
CORPUS=/scratch/arthur/mznc
MZNBIN=/scratch/arthur/mzn/MiniZincIDE-2.10.1-x86_64-linux-gnu/bin
mkdir -p "$OUT"
echo $$ > "$OUT/flatten.pid"
one() {
  local id="$1" dst="$OUT/$1.fzn" src model data line
  [ -s "$dst" ] && return 0
  for src in "/scratch/arthur/gap/fzn/bag/$id.fzn" "/scratch/arthur/compare2/fzn/$id.baguette.fzn" \
             "/scratch/arthur/lnstune/fzn/$id.baguette.fzn"; do
    if [ -s "$src" ]; then ln -sf "$src" "$dst"; return 0; fi
  done
  line="$(grep -h -P "^\Q$id\E\t" "$ROOT"/bench/challenge/*.lst | head -1)"
  model="$(printf '%s' "$line" | cut -f2)"; data="$(printf '%s' "$line" | cut -f3)"
  [ -n "$model" ] || { printf '%s\tno list row\n' "$id" >> "$OUT/flatten_fail.tsv"; return 0; }
  [ "$data" = "<none>" ] && data=""
  if (ulimit -v 16777216; MZN_SOLVER_PATH="$ROOT/tools" timeout -k 10 600 "$MZNBIN/minizinc" -c \
        --no-output-ozn --solver org.baguette.baguette "$CORPUS/$model" ${data:+"$CORPUS/$data"} \
        -o "$dst.part" > "$dst.err" 2>&1) && [ -s "$dst.part" ]; then
    mv -f "$dst.part" "$dst"
    python3 "$ROOT/tools/compare/compare.py" prep "$dst" > "${dst%.fzn}.sense" 2>> "$dst.err" && rm -f "$dst.err"
    return 0
  fi
  rm -f "$dst.part"
  printf '%s\t%s\n' "$id" "$(tail -c 200 "$dst.err" | tr '\n\t' '  ')" >> "$OUT/flatten_fail.tsv"
}
export -f one
export OUT ROOT CORPUS MZNBIN
grep -v '^#' "$IDS" | cut -f1 | grep -v '^$' | xargs -P 8 -I{} bash -c 'one "$1"' _ {}
date -Is > "$OUT/FLATTEN_DONE"
