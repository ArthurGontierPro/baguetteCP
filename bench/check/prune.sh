#!/bin/bash
# M11-complexity-T22 (D-0311). Free the disk: for every counted proof of TAG (a .kinds exists) that
# is not named in KEEP.lst, cut the solution-only proof of a SAT answer (sat_short.sh, into
# NAME.short.pbp with the .opb kept beside it) and delete the .pbp, and the .opb when no short
# proof was cut. Deletes only files under /scratch/arthur/check/run/TAG.
#   prune.sh TAG KEEP.lst
set -u
W=/scratch/arthur/check
HERE="$(cd "$(dirname "$0")" && pwd)"
tag="$1"; keep="$(readlink -f "$2")"
# Without a readable keep list every proof would go (it happened once, with a relative path).
[ -r "$keep" ] || { echo "prune.sh: cannot read the keep list $2" >&2; exit 1; }
cd "$W/run/$tag" || exit 1
for k in *.kinds; do
  n="${k%.kinds}"
  [ -f "$n.pbp" ] || continue
  if tail -c 200 "$n.pbp" | grep -q '^conclusion SAT ;$'; then
    [ -f "$n.short.pbp" ] || "$HERE/sat_short.sh" "$n.pbp" > "$n.short.pbp"
    grep -qxF "$n" "$keep" || rm -f "$n.pbp"
  else
    grep -qxF "$n" "$keep" || rm -f "$n.pbp" "$n.opb"
  fi
done
du -sh . | cut -f1
