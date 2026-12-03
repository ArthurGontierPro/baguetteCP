#!/bin/bash
# M11-complexity-T22 (D-0311). The proof up to its N-th solution line, checked as written and with
# boundary-only solution lines (soli_trim.py). Prints the two times and verdicts.
#   soli_exp.sh NAME TAG N  ->  $W/soli/NAME.txt
set -u
W=/scratch/arthur/check
HERE="$(cd "$(dirname "$0")" && pwd)"
name="$1"; tag="$2"; n="$3"
D="$W/soli"; mkdir -p "$D"
P="$D/$name"
opb="$W/run/$tag/$name.opb"
python3 "$HERE/soli_trim.py" "$W/run/$tag/$name.pbp" "$P.full.pbp" "$n" keep > "$P.txt"
python3 "$HERE/soli_trim.py" "$W/run/$tag/$name.pbp" "$P.trim.pbp" "$n" >> "$P.txt"
for k in full trim; do
  s=$(date +%s.%N)
  v=$(timeout 7200 systemd-run --user --scope -q -p MemoryMax=64G taskset -c "${CPU:-176}" \
    "$W/bin/instr2/veripb" --stats "$opb" "$P.$k.pbp" 2>&1 | grep -a '^s \|rror\|^D0311' | tail -n 2 | tr '\n' ' ')
  e=$(date +%s.%N)
  printf '%s\t%s bytes\t%.1f s\t%s\n' "$k" "$(stat -c%s "$P.$k.pbp")" "$(echo "$e - $s" | bc)" "$v" >> "$P.txt"
done
rm -f "$P.full.pbp" "$P.trim.pbp"
