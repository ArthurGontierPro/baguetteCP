#!/bin/bash
# M11-complexity-T22 (D-0311). Time every rup line of a proof prefix with the instrumented checker
# and say which lines carry the time (dur_lines.py).
#   dur_exp.sh NAME TAG N  ->  $W/dur/TAG.NAME.txt
set -u
W=/scratch/arthur/check
HERE="$(cd "$(dirname "$0")" && pwd)"
name="$1"; tag="$2"; n="$3"
D="$W/dur"; mkdir -p "$D"
P="$D/$tag.$name"
"$HERE/prefix.sh" "$W/run/$tag/$name.pbp" "$n" > "$P.pbp"
D0311_DUR="$P.dur" timeout 7200 systemd-run --user --scope -q -p MemoryMax=64G taskset -c "${CPU:-176}" \
  "$W/bin/instr3/veripb" --stats "$W/run/$tag/$name.opb" "$P.pbp" > "$P.vout" 2>&1
python3 "$HERE/dur_lines.py" "$P.pbp" "$P.dur" 12 > "$P.txt" 2>&1
grep -a '^D0311' "$P.vout" | tail -1 >> "$P.txt"
rm -f "$P.pbp" "$P.dur"
