#!/bin/bash
# agent-isfam (D-0390), on fataepyc-07, detached: the branch's checks in a clone, one after another so
# that no two -j 16 runs overlap: dune runtest --force plain and under BAGUETTE_DEBUG=1 (ulimit -v
# 4000000, peak RSS), then the differential lane (--tier all, then --debug) and the scaling lane.
#   gate.sh CLONE OUT
set -u
CL="$1"; OUT="$2"
mkdir -p "$OUT"; echo $$ > "$OUT/gate.pid"
S=/cluster/arthur/baguette-results/isfam/scripts
"$S/runtest_on.sh" "$CL" "$OUT/runtest_plain.log" ""
"$S/runtest_on.sh" "$CL" "$OUT/runtest_debug.log" "BAGUETTE_DEBUG=1"
"$S/lanes.sh" "$CL" "$OUT/lanes" ""
echo done > "$OUT/gate.done"
