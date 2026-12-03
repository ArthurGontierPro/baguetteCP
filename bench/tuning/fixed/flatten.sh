#!/bin/bash
# M19-config-T14 (D-0309): flatten the ids of a list with THIS worktree's mznlib into $O (default
# /scratch/arthur/fixed/fzn), 8 at once, 600 s each. After D-0307's tune/flatten.sh.
#   flatten.sh LIST
W=$(cd "$(dirname "$0")/../../.." && pwd)
O=${O:-/scratch/arthur/fixed/fzn}
MZN=/scratch/arthur/mzn/MiniZincIDE-2.10.1-x86_64-linux-gnu/bin/minizinc
mkdir -p "$O"
git -C "$W" rev-parse HEAD > "$O/flatten.commit"
one() {
  id=$1
  [ -s "$O/$id.baguette.fzn" ] && return 0
  y=${id:0:4}
  row=$(grep -P "^$id\t" "$W/bench/challenge/$y.lst")
  m=$(echo "$row" | cut -f2); d=$(echo "$row" | cut -f3)
  if [ -n "$d" ] && [ "$d" != "-" ] && [ "$d" != "<none>" ]; then
    timeout 600 "$MZN" -c --solver "$W/tools/baguette.msc" "/scratch/arthur/mznc/$m" "/scratch/arthur/mznc/$d" -o "$O/$id.baguette.fzn" > "$O/$id.flat.err" 2>&1
  else
    timeout 600 "$MZN" -c --solver "$W/tools/baguette.msc" "/scratch/arthur/mznc/$m" -o "$O/$id.baguette.fzn" > "$O/$id.flat.err" 2>&1
  fi
  echo "$id $?" >> "$O/flatten.rc"
}
export -f one; export O W MZN
grep -v '^#' "$1" | xargs -P 8 -n 1 bash -c 'one "$0"'
echo DONE > "$O/flatten.done"
