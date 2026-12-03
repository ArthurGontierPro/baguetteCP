#!/bin/bash
# M11-complexity-T22 (D-0311). One held-out instance under one arm, the tuning set's protocol:
# 300 s of solving with proof, then veripb (3 600 s, 64 GB) when the answer is COMPLETE (optimum
# proved, UNSAT, or a solution of a satisfaction model). An incomplete run's proof is deleted
# unchecked: the arms are compared on complete answers, whose search is the same in every arm.
#   ho.sh NAME ARM BIN [VAR=VALUE ...]     output in $W/run/ho_ARM/
set -u
W=/scratch/arthur/check
HERE="$(cd "$(dirname "$0")" && pwd)"
name="$1"; arm="$2"; bin="$3"; shift 3
tag="ho_$arm"
"$HERE/gen.sh" "$name" "$tag" "$bin" SOLVE_TIMEOUT=300 "$@"
L="$W/run/$tag/$name"
[ -f "$L.gen" ] || exit 0
rc=$(sed -n 's/^rc=//p' "$L.gen")
if [ "$rc" = 0 ] && grep -q -e '^==========' -e '^=====UNSATISFIABLE' -e '^----------' "$L.out"; then
  "$HERE/chk.sh" "$name" "$tag" 3600
else
  rm -f "$L.pbp" "$L.opb"
  echo "rc=not-complete" > "$L.chk"
fi
