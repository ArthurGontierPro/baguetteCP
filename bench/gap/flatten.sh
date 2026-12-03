#!/bin/bash
# bench/gap/flatten.sh -- flatten the workload for baguette, Chuffed and Gecode (M25-gap-T1, D-0316).
#
#   flatten.sh [LIST ...]          default: core.lst and guard.lst
#
# Writes GAP_FZN/{bag,chu,gec}/<id>.fzn, each solver with its OWN library (baguette with this
# checkout's mznlib through tools/baguette.msc), and beside each a `<id>.sense` file holding
# `sense<TAB>objective name` (tools/compare/compare.py prep, which also makes the objective an
# output variable so that every solver prints it). A file that exists is kept: delete it, or the
# whole of GAP_FZN/bag after a change of mznlib, to flatten again. Failures are listed in
# GAP_FZN/flatten_fail.tsv. 8 flattens at a time, 600 s and 16 GiB each. The pre-2.0 language
# shim mznlib/compat_mzn1.mzn is given to Chuffed and Gecode as compare_run.sh does.
#
# The codes set (codes.lst) is not flattened here. Its six FlatZinc files are D-0137's, kept in
# GAP_KEEP/codes/.
set -u
. "$(dirname "$0")/common.sh"
[ $# -gt 0 ] || set -- "$GAP_HERE/core.lst" "$GAP_HERE/guard.lst"
mkdir -p "$GAP_FZN/bag" "$GAP_FZN/chu" "$GAP_FZN/gec"
echo $$ > "$GAP_FZN/flatten.pid"
one() {
  local lib="$1" id="$2" model="$3" data="$4" sid dst compat=""
  case "$lib" in
    bag) sid="org.baguette.baguette" ;;
    chu) sid="org.chuffed.chuffed"; compat="$GAP_ROOT/mznlib/compat_mzn1.mzn" ;;
    gec) sid="org.gecode.gecode"; compat="$GAP_ROOT/mznlib/compat_mzn1.mzn" ;;
  esac
  dst="$GAP_FZN/$lib/$id.fzn"
  [ -s "$dst" ] && [ -s "${dst%.fzn}.sense" ] && return 0
  [ "$data" = "<none>" ] && data=""
  rm -f "$dst.part"
  if (ulimit -v "$GAP_VMEM_KB"; MZN_SOLVER_PATH="$GAP_ROOT/tools" timeout -k 10 600 "$MZNBIN/minizinc" -c \
        --no-output-ozn --solver "$sid" "$GAP_CORPUS/$model" ${compat:+"$compat"} \
        ${data:+"$GAP_CORPUS/$data"} -o "$dst.part" > "$dst.err" 2>&1) && [ -s "$dst.part" ]; then
    mv -f "$dst.part" "$dst"
    if python3 "$GAP_ROOT/tools/compare/compare.py" prep "$dst" > "${dst%.fzn}.sense" 2>> "$dst.err"; then
      rm -f "$dst.err"
      return 0
    fi
  fi
  rm -f "$dst.part" "$dst" "${dst%.fzn}.sense"
  printf '%s\t%s\t%s\n' "$id" "$lib" "$(tail -c 200 "$dst.err" | tr '\n\t' '  ')" >> "$GAP_FZN/flatten_fail.tsv"
}
export -f one
export GAP_FZN GAP_ROOT GAP_CORPUS MZNBIN GAP_VMEM_KB
rm -f "$GAP_FZN/flatten_fail.tsv"
for l in "$@"; do grep -v '^#' "$l" | cut -f1,6,7; done | sort -u | while IFS=$'\t' read -r id model data; do
  for lib in bag chu gec; do printf '%s\t%s\t%s\t%s\n' "$lib" "$id" "$model" "$data"; done
done | xargs -P 8 -d '\n' -n 1 bash -c 'IFS=$'"'"'\t'"'"' read -r a b c d <<< "$1"; one "$a" "$b" "$c" "$d"' _
echo "flatten: $(ls "$GAP_FZN"/bag/*.fzn 2>/dev/null | wc -l) bag, $(ls "$GAP_FZN"/chu/*.fzn 2>/dev/null | wc -l) chu, $(ls "$GAP_FZN"/gec/*.fzn 2>/dev/null | wc -l) gec, $(cat "$GAP_FZN/flatten_fail.tsv" 2>/dev/null | wc -l) failures"
date -Is > "$GAP_FZN/DONE"
