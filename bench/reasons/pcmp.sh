#!/usr/bin/env bash
# compare pair runs of TAG_A and TAG_B: same signature? peak RSS and wall of each.
# usage: pcmp.sh TAG_A TAG_B
W=/scratch/arthur/reasons-work
for f in $W/pairs/$1/*.sig; do
  b=$(basename $f .sig); g=$W/pairs/$2/$b.sig
  [ -f $g ] || continue
  same=same; cmp -s $f $g || same=DIFF
  ra=$(awk -F': ' '/Maximum resident/ {printf "%d", $2/1024}' $W/pairs/$1/$b.time)
  rb=$(awk -F': ' '/Maximum resident/ {printf "%d", $2/1024}' $W/pairs/$2/$b.time)
  wa=$(awk -F': ' '/Elapsed/ {print $2}' $W/pairs/$1/$b.time)
  wb=$(awk -F': ' '/Elapsed/ {print $2}' $W/pairs/$2/$b.time)
  printf "%-55s %s  rss %6s -> %6s MB  wall %s -> %s  proof %s\n" "$b" "$same" "$ra" "$rb" "$wa" "$wb" "$(cat $W/pairs/$1/$b.proofsize)"
done
