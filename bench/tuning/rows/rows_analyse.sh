#!/bin/bash
# D-0359 (agent-richrows): gather a campaign of bench/tuning/rows from its two nodes and run its rule.
#   rows_analyse.sh CAMP RESULTS [FAMILY ...]      (CAMP: camp for `rows`, ecamp for element's)
# Copies /scratch/arthur/cdcl/richrows/CAMP/out from fataepyc-04 and fataepyc-07 into RESULTS/out (the run files, no
# proof), then rows_rule.py over them with pbcamp's instances and classes, its report to RESULTS/rule.txt.
set -euo pipefail
CAMP=$1; R=$2; shift 2
T=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$R/out"
for n in fataepyc-04 fataepyc-07; do
  rsync -a --exclude '*.lock' --exclude '*.pbp' --exclude '*.opb' "$n:/scratch/arthur/cdcl/richrows/$CAMP/out/" "$R/out/"
  ssh "$n" "cat /scratch/arthur/cdcl/richrows/$CAMP/launch.md5" > "$R/launch-$n.md5"
done
python3 "$T/rows_rule.py" /cluster/arthur/baguette-results/richrows/ids "$R/out" /scratch/arthur/cdcl/pbclause/camp/fzn \
  /scratch/arthur/cdcl/pbclause/camp/families.tsv "$@" > "$R/rule.txt"
grep -E '^(SUMMARY|ROWS PAY|[a-z]+: THE ROW)' "$R/rule.txt"
