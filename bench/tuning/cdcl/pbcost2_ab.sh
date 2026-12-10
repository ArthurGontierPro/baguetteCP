#!/bin/bash
# D-0344 (agent-pbcost2): arms that must make the SAME search (two binaries, or two settings of one), at a FIXED NODE
# BUDGET, compared on instructions (perf stat) and checked byte for byte: stdout, the --stats counters, and with MODE
# P the proof's md5 (the proof deleted after).   pbcost2_ab.sh OUT MODE ARM:BIN:ENV ... -- FZN:NODES ...
# ENV comma-separated, "-" for none. Every run detached through pbcost2_one.sh (its own scope, MemoryMax=32G, its
# own PID in OUT/<inst>.<arm>.pid); this script returns at once. Read with pbcost2_ab_read.sh OUT.
set -euo pipefail
OUT=$1; MODE=$2; shift 2
ARMS=(); while [ "$1" != "--" ]; do ARMS+=("$1"); shift; done; shift
D=$(cd $(dirname $0) && pwd); mkdir -p $OUT
for spec in "$@"; do
  Z=${spec%:*}; N=${spec##*:}; i=$(basename $Z .fzn); i=${i%.baguette}
  for a in "${ARMS[@]}"; do
    n=${a%%:*}; r=${a#*:}; b=${r%%:*}; e=${r#*:}; [ "$e" = "-" ] && e=""
    o=$OUT/$i.$n
    if [ "$MODE" = P ]; then PF="--proof $o"; else PF="--no-proof"; fi
    setsid nohup $D/pbcost2_one.sh $o 32G "${e}${e:+,}BAGUETTE_NODE_LIMIT=$N" \
      bash -c "perf stat -e instructions:u -x, -o $o.perf $b $PF --stats --max-heap-mb 8192 $Z; x=\$?;
        if [ -f $o.pbp ]; then md5sum < $o.pbp | cut -c1-32 > $o.pbpmd5; rm -f $o.pbp $o.opb $o.*.rows; fi; exit \$x" \
      > /dev/null 2>&1 < /dev/null &
  done
done
exit 0
