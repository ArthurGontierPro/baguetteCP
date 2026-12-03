#!/bin/bash
# M11-complexity-T22 (D-0311). One instance's PREFIX under four renderings, all checked by the same
# veripb 3.0.2 on the same CPU:
#   plain        the first N lines as baguette wrote them (prefix.sh)
#   elab         veripb's own elaboration of that prefix: every rup with its hints
#   cone         the elaboration with the rup lines nothing cites replaced by trivial lines
#   cone_nohint  the same without hints
#   generic      the prefix with the hints hint_add.py finds by its generic rule (no solver knowledge)
# Row: name, lines, bytes, seconds of plain, generic, elab, cone, cone_nohint, then the elaboration's
# hints per rup, % of them model rows, % of rup lines deleted uncited, then generic's % of lines
# hinted and hints per hinted line, the elaborated size, the verdicts.
# elab_exp.sh NAME TAG N  ->  one row appended to $W/elab.tsv, the stats in $W/elab/NAME.stats
set -u
W=/scratch/arthur/check
HERE="$(cd "$(dirname "$0")" && pwd)"
name="$1"; tag="$2"; n="$3"
V="$HOME/.cargo/bin/veripb"
D="$W/elab"; mkdir -p "$D"
P="$D/$name"
opb="$W/run/$tag/$name.opb"
"$HERE/prefix.sh" "$W/run/$tag/$name.pbp" "$n" > "$P.pbp"
t() { # label, proof, extra args: prints seconds and verdict
  local s e v
  s=$(date +%s.%N)
  v=$(timeout 7200 systemd-run --user --scope -q -p MemoryMax=64G taskset -c "${CPU:-176}" "$V" "${@:2}" 2>&1 | grep -a -m1 '^s \|rror')
  e=$(date +%s.%N)
  printf '%s\t%.1f\t%s\n' "$1" "$(echo "$e - $s" | bc)" "$v" >> "$P.times"
}
: > "$P.times"
t plain "$opb" "$P.pbp"
# the generic hints of hint_add.py (skipped when the .opb is over 600 MB: the index is in Python)
if [ "$(stat -c%s "$opb")" -lt 600000000 ]; then
  taskset -c "${CPU:-176}" python3 "$HERE/hint_add.py" "$opb" "$P.pbp" "$P.generic.pbp" > /dev/null 2> "$P.hint.err"
  [ -s "$P.generic.pbp" ] && t generic "$opb" "$P.generic.pbp"
fi
t elaborate -e "$P.elab.pbp" "$opb" "$P.pbp"
t elab "$opb" "$P.elab.pbp"
python3 "$HERE/elab_trim.py" "$P.pbp" "$P.elab.pbp" "$P" > /dev/null 2> "$P.trim.err"
if [ -s "$P.cone.pbp" ]; then
  t cone "$opb" "$P.cone.pbp"
  t cone_nohint "$opb" "$P.cone_nohint.pbp"
fi
{
  printf '%s\t%s\t%s' "$name" "$n" "$(stat -c%s "$P.pbp")"
  for k in plain generic elab cone cone_nohint; do
    printf '\t%s' "$(awk -F'\t' -v k=$k '$1==k{print $2; f=1} END{if(!f) print "-"}' "$P.times")"
  done
  for k in hints_per_rup hints_core_pct rup_deleted_uncited_pct; do
    printf '\t%s' "$(awk -v k=$k '$1==k{print $2; f=1} END{if(!f) print "-"}' "$P.stats" 2> /dev/null)"
  done
  for k in hinted_pct hints_per_hinted; do
    printf '\t%s' "$(awk -v k=$k '$1==k{print $2; f=1} END{if(!f) print "-"}' "$P.generic.pbp.stats" 2> /dev/null)"
  done
  printf '\t%s\t%s\n' "$(stat -c%s "$P.elab.pbp" 2> /dev/null)" "$(awk -F'\t' '{printf "%s ", $3}' "$P.times")"
} >> "$W/elab.tsv"
rm -f "$P.pbp" "$P.elab.pbp" "$P.cone.pbp" "$P.cone_nohint.pbp" "$P.generic.pbp"
