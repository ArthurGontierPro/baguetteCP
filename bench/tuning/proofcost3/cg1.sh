#!/bin/bash
# agent-proofcost3 (D-0393), after D-0391 and D-0384. cg1.sh BIN OUT ID N MODE: one frame-pointer call-graph profile
# (perf record -g, 499 Hz) at node budget N, the series' flags; the proof files deleted after.
bin=$1; out=$2; id=$3; n=$4; mode=$5; inst=${INST:-/scratch/arthur/proofcost3/inst}
extra=(); pr=(--proof "$out/$id.$mode"); [ "$mode" = noproof ] && { extra=(--no-proof); pr=(); }
lim=(); [ "$n" != 0 ] && lim=(BAGUETTE_NODE_LIMIT=$n)
( ulimit -v 16777216; exec systemd-run --user --scope -q -p MemoryMax=32G env "${lim[@]}" perf record -q -m 16 -g -F 499 -o "$out/$id.$mode.perf" -- \
   "$bin" --stats "${extra[@]}" --max-heap-mb 8192 "${pr[@]}" $inst/$id.fzn ) > "$out/$id.$mode.out" 2> "$out/$id.$mode.err"
rm -f "$out/$id.$mode.pbp" "$out/$id.$mode.opb"
