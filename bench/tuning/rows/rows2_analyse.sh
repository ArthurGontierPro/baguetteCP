#!/bin/bash
# D-0368 (agent-rows2): gather the campaign `rows2` from its two nodes and run its rule.
#   rows2_analyse.sh [RESULTS]       (RESULTS default /cluster/arthur/baguette-results/rows2/camp)
# Copies /scratch/arthur/cdcl/rows2/camp/out from fataepyc-04 and fataepyc-07 into RESULTS/out (the run files, no
# proof), then rows2_rule.py over them with pbcamp's instances and classes, its report to RESULTS/rule.txt.
set -euo pipefail
R=${1:-/cluster/arthur/baguette-results/rows2/camp}
T=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$R/out"
for n in fataepyc-04 fataepyc-07; do
  rsync -a --exclude '*.lock' --exclude '*.pbp' --exclude '*.opb' "$n:/scratch/arthur/cdcl/rows2/camp/out/" "$R/out/"
  ssh "$n" "cat /scratch/arthur/cdcl/rows2/camp/launch.md5" > "$R/launch-$n.md5"
done
python3 "$T/rows2_rule.py" /cluster/arthur/baguette-results/rows2/ids "$R/out" /scratch/arthur/cdcl/pbclause/camp/fzn \
  /scratch/arthur/cdcl/pbclause/camp/families.tsv > "$R/rule.txt"
grep -E '^(SUMMARY|ROWS PAY|[a-z]+: THE ROW)' "$R/rule.txt"
