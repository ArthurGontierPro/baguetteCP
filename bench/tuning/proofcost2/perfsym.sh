#!/bin/bash
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). perfsym.sh DIR: for every DIR/*.perf, DIR/*.sym = "samples<TAB>dso<TAB>symbol" (flat, self).
for f in "$1"/*.perf; do
  o=${f%.perf}.sym
  [ -s "$o" ] && continue
  perf report -i "$f" --no-children --sort dso,symbol --stdio -n -t $'\t' 2>/dev/null | grep -v '^#' | grep -v '^$' |
    awk -F'\t' '{gsub(/^ +| +$/,"",$2); gsub(/^ +| +$/,"",$3); gsub(/^ +| +$/,"",$4); print $2"\t"$3"\t"$4}' > "$o"
done
