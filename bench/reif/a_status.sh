#!/bin/bash
# D-0314: one line per finished run of campaign A.
W=/scratch/arthur/reif
for f in $W/runA/*/*.gen; do
  [ -f "$f" ] || continue
  a=$(basename "$(dirname "$f")"); n=$(basename "$f" .gen)
  c="${f%.gen}.chk"
  echo "$n $a $(grep -E '^(rc|wall|complete|opb_bytes|pbp_bytes)=' "$f" | tr '\n' ' ') | $( [ -f "$c" ] && grep -E '^(rc|check_wall|verdict)=' "$c" | tr '\n' ' ')"
done | sort | cut -c1-260
echo "done: $(ls $W/runA/*/*.done 2> /dev/null | wc -l) of 72; alarm: $(cat $W/ALARM 2> /dev/null | wc -l); space: $(du -sh $W/runA 2> /dev/null | cut -f1)"
