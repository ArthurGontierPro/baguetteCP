#!/bin/bash
# D-0338 (agent-pbcost): the same search under two or more binaries, compared on instructions. Without proof, at a
# fixed node budget (BAGUETTE_NODE_LIMIT), each run in its own scope (MemoryMax=32G) under perf stat:
#   pbcost_ab.sh OUT ENV NAME=BIN ... -- FZN:NODES ...        (ENV comma-separated, "-" for none)
# Writes OUT/<inst>.<NAME>.{out,err,perf}; the PIDs of the detached runs go to OUT/pids. Stopping:
# kill $(cat OUT/pids), nothing else. Read with pbcost_ab_read.sh OUT.
set -euo pipefail
OUT=$1; E=$2; shift 2
[ "$E" = "-" ] && E=""
BINS=(); while [ "$1" != "--" ]; do BINS+=("$1"); shift; done; shift
mkdir -p $OUT
for spec in "$@"; do
  Z=${spec%:*}; N=${spec##*:}; i=$(basename $Z .baguette.fzn)
  for b in "${BINS[@]}"; do
    n=${b%%=*}; B=${b#*=}
    setsid nohup env ${E//,/ } BAGUETTE_NODE_LIMIT=$N systemd-run --user --scope -q -p MemoryMax=32G \
      perf stat -e instructions:u -x, -o $OUT/$i.$n.perf \
      $B --no-proof --stats --max-heap-mb 8192 --time-limit 1200 $Z > $OUT/$i.$n.out 2> $OUT/$i.$n.err < /dev/null &
    echo $! >> $OUT/pids
  done
done
