#!/bin/bash
# D-0344 (agent-pbcost2): reads pbcost2_ab.sh's OUT: per instance and arm, the instructions (G), the conflicts, the
# instructions a conflict (M), the ratio to the FIRST arm given (ARMS="A B ..."), and whether stdout, the counters
# (the --stats lines but the timing ones) and the proof's md5 are the first arm's.   ARMS="A B" pbcost2_ab_read.sh OUT
OUT=$1
for i in $(ls $OUT/*.exit | xargs -n1 basename | sed 's/\.[^.]*\.exit$//' | sort -u); do
  first=""
  for n in $ARMS; do
    [ -f $OUT/$i.$n.exit ] || { echo "$i $n (running)"; continue; }
    ins=$(grep -m1 instructions $OUT/$i.$n.perf | cut -d, -f1)
    cf=$(grep -o 'conflicts=[0-9]*' $OUT/$i.$n.err | head -1 | cut -d= -f2)
    [ -z "$first" ] && first=$n
    cnt() { grep '^stats:\|^cdcl-stats' $1 | grep -v 'time\|cpu=\|wall=\|MB\|seconds\|/s ' ; }
    same=$(cmp -s $OUT/$i.$first.out $OUT/$i.$n.out && echo out= || echo OUT-DIFF)
    [ "$(cnt $OUT/$i.$first.err)" = "$(cnt $OUT/$i.$n.err)" ] && same="$same counters=" || same="$same COUNTERS-DIFF"
    if [ -f $OUT/$i.$n.pbpmd5 ]; then cmp -s $OUT/$i.$first.pbpmd5 $OUT/$i.$n.pbpmd5 && same="$same proof=" || same="$same PROOF-DIFF"; fi
    base=$(grep -m1 instructions $OUT/$i.$first.perf | cut -d, -f1)
    awk -v i=$i -v n=$n -v ins=$ins -v cf=$cf -v base=$base -v s="$same" -v x="$(cat $OUT/$i.$n.exit)" 'BEGIN{printf "%-40s %-4s %8.1fG cf=%-6s %7.2fM/cf ratio=%.3f exit=%s %s\n", i, n, ins/1e9, cf, (cf>0?ins/cf/1e6:0), ins/base, x, s}'
  done
done
