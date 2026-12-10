#!/bin/bash
# D-0342 (agent-pbwake2): pbwake_ab.sh's runs read back. pbwake_ab_read.sh OUT BASEARM ARM ...
# Per instance: the exit, nodes and conflicts, the instructions and cycles (G), each arm's over BASEARM's, and
# whether its stdout, its --stats counters (the timing lines dropped) and its proof (when there is one) are BASEARM's.
OUT=$1; B=$2; shift 2
cnt() { grep -v -E '^stats: (time|init|solve|wall|cpu|heap|rss|peak|gc)|seconds|secs| ms |MB|GB|%%%mzn-stat: (solveTime|initTime|time)' "$1" 2>/dev/null | sed -E 's/cpu=[0-9.]+s wall=[0-9.]+s//' | md5sum | cut -c1-8; }
ins() { awk -F, '/instructions/{printf "%.2f", $1/1e9}' "$1" 2>/dev/null; }
cyc() { awk -F, '/cycles/{printf "%.2f", $1/1e9}' "$1" 2>/dev/null; }
for e in $OUT/*.$B.exit; do
  i=$(basename $e .$B.exit)
  nb=$(grep -m1 '^stats: nodes ' $OUT/$i.$B.err | awk '{print $3}')
  cb=$(grep -m1 '^stats: conflicts ' $OUT/$i.$B.err | awk '{print $3}')
  ib=$(ins $OUT/$i.$B.perf); yb=$(cyc $OUT/$i.$B.perf)
  line="$i exit=$(cat $e) nodes=$nb conflicts=$cb $B=${ib}G/${yb:-?}Gc"
  for a in "$@"; do
    [ -f $OUT/$i.$a.exit ] || { line="$line $a=missing"; continue; }
    ia=$(ins $OUT/$i.$a.perf); ya=$(cyc $OUT/$i.$a.perf)
    r=$(awk -v a=$ia -v b=$ib 'BEGIN{ if (b > 0) printf "%.3f", a/b; else print "-" }')
    rc=$(awk -v a=$ya -v b=$yb 'BEGIN{ if (b > 0) printf "%.3f", a/b; else print "-" }')
    so=$(cmp -s $OUT/$i.$B.out $OUT/$i.$a.out && echo same || echo DIFF)
    st=$([ "$(cnt $OUT/$i.$B.err)" = "$(cnt $OUT/$i.$a.err)" ] && echo same || echo DIFF)
    pf=-; [ -f $OUT/$i.$B.pbpmd5 ] && pf=$(cmp -s $OUT/$i.$B.pbpmd5 $OUT/$i.$a.pbpmd5 && cmp -s $OUT/$i.$B.opbmd5 $OUT/$i.$a.opbmd5 && echo same || echo DIFF)
    line="$line | $a=${ia}G x$r cyc x$rc exit=$(cat $OUT/$i.$a.exit) stdout=$so stats=$st proof=$pf"
  done
  echo "$line"
done
