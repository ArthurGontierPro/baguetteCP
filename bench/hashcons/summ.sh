#!/usr/bin/env bash
# D-0277: one line per run of a run directory: id, rc, end (limit line), nodes, solutions, peak RSS MB, top heap MB, proof size MB
# usage: summ.sh DIR
D=$1
for e in $D/*.err; do
  b=${e%.err}; id=$(basename $b)
  rc=$(cat $b.rc 2> /dev/null)
  lim=$(grep -m1 '^limit:' $e | sed -E 's/.*signal=([^ ]*) phase=([^ ]*).* nodes=([0-9]*).*/\1 \2 nodes=\3/')
  [ -z "$lim" ] && lim=$(grep -E '^%%%mzn-stat: nodes=' $b.out 2> /dev/null | tail -1)
  sols=$(grep -c '^----------' $b.out 2> /dev/null)
  done_=$(grep -c '^==========' $b.out 2> /dev/null)
  rss=$(awk -F': ' '/Maximum resident/ {printf "%d", $2/1024}' $b.time 2> /dev/null)
  top=$(awk '/^top_heap_words:/ {printf "%d", $2*8/1048576}' $e)
  wall=$(awk -F': ' '/Elapsed \(wall/ {print $2}' $b.time 2> /dev/null)
  ps=$(awk '{printf "%d", $1/1e6}' $b.proofsize 2> /dev/null)
  echo -e "$id\t$rc\t$lim\tsols=$sols\topt=$done_\trss=$rss\ttop=$top\twall=$wall\tproofMB=$ps"
done
