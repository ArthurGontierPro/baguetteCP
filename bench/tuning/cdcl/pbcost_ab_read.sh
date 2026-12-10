#!/bin/bash
# D-0338 (agent-pbcost): reads pbcost_ab.sh's OUT: per instance and binary, the instructions (G), the conflicts, the
# instructions per conflict (M), the ratio to the first binary, and whether stdout and the search counters are the
# same as the first binary's.
OUT=$1
for f in $OUT/*.perf; do b=$(basename $f .perf); echo "${b%.*} ${b##*.}"; done | sort -k1,1 -s | awk '{print $1}' | uniq | while read i; do
  first=""
  for f in $(ls $OUT/$i.*.perf); do
    n=$(basename $f .perf); n=${n##*.}
    ins=$(grep -m1 instructions $f | cut -d, -f1)
    cf=$(grep -o 'conflicts=[0-9]*' $OUT/$i.$n.err | head -1 | cut -d= -f2)
    nd=$(grep -o 'nodes=[0-9]*' $OUT/$i.$n.err | head -1 | cut -d= -f2)
    if [ -z "$first" ]; then first=$n; fi
    same=$(cmp -s $OUT/$i.$first.out $OUT/$i.$n.out && echo out= || echo OUT-DIFF)
    [ "$(grep -o 'conflicts=[0-9]*\|nodes=[0-9]*' $OUT/$i.$first.err | head -2)" = "$(grep -o 'conflicts=[0-9]*\|nodes=[0-9]*' $OUT/$i.$n.err | head -2)" ] && same="$same search=" || same="$same SEARCH-DIFF"
    base=$(grep -m1 instructions $OUT/$i.$first.perf | cut -d, -f1)
    awk -v i=$i -v n=$n -v ins=$ins -v cf=$cf -v nd=$nd -v base=$base -v s="$same" 'BEGIN{printf "%-48s %-6s %8.1fG nodes=%s conflicts=%s %8.2fM/conflict ratio=%.3f %s\n", i, n, ins/1e9, nd, cf, (cf>0?ins/cf/1e6:0), ins/base, s}'
  done
done
