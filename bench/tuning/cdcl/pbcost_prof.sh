#!/bin/bash
# D-0338 (agent-pbcost): flat perf profiles of the single PB analysis (P arms) against the loop with clauses (L),
# without proof. pbcost_prof.sh OUT BIN TL ARM:ENV ... -- FZN ...   (ENV comma-separated, "-" for none)
# Each run detached in its own scope (MemoryMax=32G), perf record -F 499, --time-limit TL; its leader's PID goes to
# OUT/<inst>.<arm>.pid. Stopping: kill $(cat OUT/*.pid), nothing else.
set -euo pipefail
OUT=$1; BIN=$2; TL=$3; shift 3
ARMS=(); while [ "$1" != "--" ]; do ARMS+=("$1"); shift; done; shift
mkdir -p $OUT
for Z in "$@"; do
  i=$(basename $Z .baguette.fzn)
  for a in "${ARMS[@]}"; do
    n=${a%%:*}; e=${a#*:}; [ "$e" = "-" ] && e=""
    setsid nohup env ${e//,/ } systemd-run --user --scope -q -p MemoryMax=32G \
      perf record -F 499 -m 16 -o $OUT/$i.$n.data -- $BIN --no-proof --stats --max-heap-mb 8192 --time-limit $TL $Z \
      > $OUT/$i.$n.out 2> $OUT/$i.$n.err < /dev/null &
    echo $! > $OUT/$i.$n.pid
  done
done
