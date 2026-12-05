#!/bin/bash
# bench/holes/flatten.sh ID MODEL DATA : flatten one Challenge instance for baguette into
# $HOLES_FZN/ID.fzn (paths relative to the corpus), with this checkout's mznlib
# (M25-gap-T4, D-0325). Skips a file that exists. Nothing is deleted.
set -u
id="$1"; model="$2"; data="${3:-}"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
MZNBIN="${MZNBIN:-/scratch/arthur/mzn/MiniZincIDE-2.10.1-x86_64-linux-gnu/bin}"
CORPUS="${GAP_CORPUS:-/scratch/arthur/mznc}"
OUT="${HOLES_FZN:-/scratch/arthur/holes/fzn}"
mkdir -p "$OUT"
out="$OUT/$id.fzn"
[ -s "$out" ] && exit 0
MZN_SOLVER_PATH="$ROOT/tools" timeout 600 "$MZNBIN/minizinc" -c --no-output-ozn --solver baguette \
  "$CORPUS/$model" ${data:+"$CORPUS/$data"} -o "$out" 2> "$out.err" || echo "flatten failed: $id"
