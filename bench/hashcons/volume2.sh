#!/usr/bin/env bash
# D-0277: the proof volume written and deleted, without double counting the copied first campaign.
W=/scratch/arthur/hashcons-work
a=$(find $W/runs -name '*.proofsize' -exec cat {} + 2> /dev/null | awk '{s+=$1} END {printf "%.0f", s/1e9}')
b=$(find $W/runs_main_vs_new/base -name '*.proofsize' -exec cat {} + 2> /dev/null | awk '{s+=$1} END {printf "%.0f", s/1e9}')
c=$(find $W/pernode -name '*.proofbytes' -exec cat {} + 2> /dev/null | awk '{s+=$1} END {printf "%.0f", s/1e9}')
d=$(grep -o '[0-9.]* GB' $W/volume.txt | awk '{s+=$1} END {printf "%.0f", s}')
echo "runs $a GB, first campaign main side $b GB, per-node $c GB, interrupted $d GB, total $((a + b + c + d)) GB"
df -h /scratch | tail -1 | awk '{print "scratch free", $4}'
