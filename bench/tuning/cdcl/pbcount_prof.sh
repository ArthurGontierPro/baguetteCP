#!/bin/bash
# D-0353 (agent-pbcount): pbcost2_prof.sh with PERF_PAGES (4 by default: 22 runs at once stay under the node's mlock limit). D-0344: flat perf profiles SAMPLED ON INSTRUCTIONS at a FIXED NODE BUDGET (BAGUETTE_NODE_LIMIT),
# so a category's share times the run's instructions over its conflicts is that category's instructions a conflict.
#   pbcost2_prof.sh OUT BIN MODE ARM:ENV ... -- FZN:NODES ...
# MODE is N (--no-proof) or P (--proof OUT/<inst>.<arm>, kept for the checker-time measurement). ENV comma-separated,
# "-" for none. Each run detached in its own scope (MemoryMax=32G), --stats; its leader's PID goes to
# OUT/<inst>.<arm>.pid. Stopping: kill $(cat OUT/*.pid), nothing else. Read with pbcost2_read.sh OUT.
set -euo pipefail
OUT=$1; BIN=$2; MODE=$3; shift 3
ARMS=(); while [ "$1" != "--" ]; do ARMS+=("$1"); shift; done; shift
mkdir -p $OUT
for spec in "$@"; do
  Z=${spec%:*}; N=${spec##*:}; i=$(basename $Z .fzn); i=${i%.baguette}
  for a in "${ARMS[@]}"; do
    n=${a%%:*}; e=${a#*:}; [ "$e" = "-" ] && e=""
    o=$OUT/$i.$n
    if [ "$MODE" = P ]; then PF="--proof $o"; else PF="--no-proof"; fi
    setsid nohup bash -c "env ${e//,/ } BAGUETTE_NODE_LIMIT=$N systemd-run --user --scope -q -p MemoryMax=32G \
      perf record -e instructions:u -F 999 -m ${PERF_PAGES:-4} -o $o.data -- $BIN $PF --stats --max-heap-mb 8192 --time-limit 1800 $Z \
      > $o.out 2> $o.err; echo \$? > $o.exit" < /dev/null > /dev/null 2>&1 &
    echo $! > $o.pid
  done
done
