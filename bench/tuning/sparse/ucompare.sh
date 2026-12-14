#!/bin/bash
# agent-sparse (D-0392), criterion (U): for each instance of a pair.sh directory run with KEEP=1, whether the two
# arms wrote the same stdout, the same node and conflict counts, and the same .opb and .pbp bytes, and both checks'
# verdicts; then the proofs are deleted. One line per instance, and a last line with the counts.
#   ucompare.sh DIR IDS
set -u
D="$1"; IDS="$2"; n=0; same=0
while read -r i; do
  [ -n "$i" ] || continue
  [ -e "$D/$i.end" ] || { echo "$i NOT FINISHED"; continue; }
  n=$((n + 1))
  so=$(cmp -s "$D/$i.off.out" "$D/$i.on.out" && echo same || echo DIFFERS)
  co=$(diff -q <(grep -E '^stats: (nodes|conflicts) ' "$D/$i.off.err") <(grep -E '^stats: (nodes|conflicts) ' "$D/$i.on.err") > /dev/null && echo same || echo DIFFER)
  ob=$(cmp -s "$D/$i.off.opb" "$D/$i.on.opb" && echo same || echo DIFFERS)
  pb=$(cmp -s "$D/$i.off.pbp" "$D/$i.on.pbp" && echo same || echo DIFFERS)
  el=$(grep -E '^stats: elscale' "$D/$i.on.err" | awk '{print $3}')
  v1=$(grep -m1 '^s ' "$D/$i.off.vp" | cut -c1-40); v2=$(grep -m1 '^s ' "$D/$i.on.vp" | cut -c1-40)
  nodes=$(grep -E '^stats: nodes ' "$D/$i.off.err" | awk '{print $3}')
  echo "$i nodes=$nodes stdout=$so counters=$co opb=$ob pbp=$pb elscale=$el off=[$v1] on=[$v2]"
  [ "$so$co$ob$pb" = "samesamesamesame" ] && [ "$el" = 0 ] && same=$((same + 1))
  find "$D" -maxdepth 1 \( -name "$i.*.pbp" -o -name "$i.*.opb" \) -delete
done < "$IDS"
echo "identical: $same of $n"
