#!/bin/bash
# D-0342 (agent-pbwake2): flat perf profiles (perf record -F 499), after D-0338's pbcost_prof.sh, with a node budget.
#   pbwake_prof.sh OUT LIMIT ARM:BIN:ENV ... -- FZN ...
# LIMIT is "t<S>" (--time-limit S) or "n<N>" (BAGUETTE_NODE_LIMIT=N); --no-proof --stats; ENV comma-separated, "-"
# for none. Each run detached in its own scope (MemoryMax=32G); its leader's PID goes to OUT/<inst>.<arm>.pid, its
# exit status to OUT/<inst>.<arm>.exit, its flat report to OUT/<inst>.<arm>.rep. Stopping: kill $(cat OUT/*.pid).
set -euo pipefail
OUT=$1; LIM=$2; shift 2
ARMS=(); while [ "$1" != "--" ]; do ARMS+=("$1"); shift; done; shift
mkdir -p $OUT
case "$LIM" in t*) L="--time-limit ${LIM#t}"; NL="" ;; n*) L=""; NL="BAGUETTE_NODE_LIMIT=${LIM#n}" ;; *) exit 2 ;; esac
for Z in "$@"; do
  i=$(basename $Z .fzn); i=${i%.baguette}
  for a in "${ARMS[@]}"; do
    n=${a%%:*}; r=${a#*:}; b=${r%%:*}; e=${r#*:}; [ "$e" = "-" ] && e=""
    o=$OUT/$i.$n
    setsid nohup bash -c "env ${e//,/ } $NL systemd-run --user --scope -q -p MemoryMax=32G \
      perf record -F 499 -m 16 -o $o.data -- $b --no-proof --stats $L $Z > $o.out 2> $o.err; echo \$? > $o.exit;
      perf report -i $o.data --no-children --sort symbol --stdio > $o.rep 2> /dev/null" < /dev/null > /dev/null 2>&1 &
    echo $! > $o.pid
  done
done
