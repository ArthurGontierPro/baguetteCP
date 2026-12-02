#!/bin/bash
# M11-complexity-T22 (D-0311). The proof of NAME (tag SRC, regenerated here when it is gone) checked
# against its model with the big-M rows over a whole ladder rewritten as clauses (opb_clausify.py).
# The same proof, the same ids, another model file: what the checker would cost under that encoding.
#   clausify_exp.sh NAME SRC LIMIT   ->  $W/run/cl/NAME.chk and NAME.clausify
set -u
W=/scratch/arthur/check
HERE="$(cd "$(dirname "$0")" && pwd)"
name="$1"; src="$2"; limit="${3:-3600}"
S="$W/run/$src/$name"; D="$W/run/cl"; mkdir -p "$D"
if [ ! -s "$S.pbp" ] || [ ! -s "$S.opb" ]; then
  "$HERE/gen.sh" "$name" "$src" "$W/bin/main-8ec382be.exe"
fi
python3 "$HERE/opb_clausify.py" "$S.opb" "$S.pbp" "$D/$name.opb" > "$D/$name.clausify" 2>&1
ln -f "$S.pbp" "$D/$name.pbp"
cp "$S.gen" "$D/$name.gen"
"$HERE/chk.sh" "$name" cl "$limit" keep
rm -f "$D/$name.opb" "$D/$name.pbp"
