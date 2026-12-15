#!/bin/bash
# agent-hints (D-0397): OLDBIN and NEWBIN (environment ENV for the new one) on every test model with the
# proof, stdout, exit code, .opb and .pbp compared byte for byte; FLAGS extra flags for both.
#   models_id.sh OLDBIN NEWBIN OUTDIR "ENV" "FLAGS"
OLD="$1"; NEW="$2"; OUT="$3"; ENVS="$4"; FLAGS="$5"
mkdir -p "$OUT"; same=0; diff=0; list=""
for f in "$(dirname "$0")"/../../../test/models/*.fzn; do
  b=$(basename "$f" .fzn)
  ( ulimit -v 4000000; timeout 120 "$OLD" $FLAGS --proof "$OUT/o" "$f" > "$OUT/o.out" 2>/dev/null; echo "rc=$?" >> "$OUT/o.out" )
  ( ulimit -v 4000000; env $ENVS timeout 120 "$NEW" $FLAGS --proof "$OUT/n" "$f" > "$OUT/n.out" 2>/dev/null; echo "rc=$?" >> "$OUT/n.out" )
  if cmp -s "$OUT/o.out" "$OUT/n.out" && cmp -s "$OUT/o.pbp" "$OUT/n.pbp" && cmp -s "$OUT/o.opb" "$OUT/n.opb"; then
    same=$((same + 1)); else diff=$((diff + 1)); list="$list $b"; fi
done
echo "same=$same differ=$diff:$list"
