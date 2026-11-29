#!/usr/bin/env bash
# D-0277: the fuzz lane at its default size, -j 8, alone on the node's share, on the final commit.
W=/scratch/arthur/hashcons-work
L=$W/lanes
cd /scratch/arthur/wt-hashcons
eval "$(opam env --switch=baguette)"
echo $$ > $L/fuzz.pid
md5sum _build/default/bin/main.exe > $L/fuzz_dev.md5
s=$(date +%s)
bash scripts/fuzz_lane.sh -j 8 $W/fuzz-out > $L/fuzz.log 2>&1
echo "rc=$? secs=$(( $(date +%s) - s ))" > $L/fuzz.rc
