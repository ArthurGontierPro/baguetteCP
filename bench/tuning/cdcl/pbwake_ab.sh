#!/bin/bash
# D-0342 (agent-pbwake2): runs at a FIXED NODE BUDGET (BAGUETTE_NODE_LIMIT), to compare arms that must make the same
# search (BAGUETTE_PB_WAKE=watch and keyed) byte for byte, and their instructions (perf stat).
#   pbwake_ab.sh OUT NODES MODE ARM:BIN:ENV ... -- FZN ...
# MODE is N (--no-proof) or P (--proof OUT/<inst>.<arm>, the proof's md5 kept and the files deleted). ENV
# comma-separated, "-" for none. Each run detached in its own scope (MemoryMax=32G), --stats, timeout 3600; its
# leader's PID goes to OUT/<inst>.<arm>.pid. Stopping: kill $(cat OUT/*.pid), nothing else.
set -euo pipefail
OUT=$1; NODES=$2; MODE=$3; shift 3
ARMS=(); while [ "$1" != "--" ]; do ARMS+=("$1"); shift; done; shift
mkdir -p $OUT
for Z in "$@"; do
  i=$(basename $Z .fzn); i=${i%.baguette}
  for a in "${ARMS[@]}"; do
    n=${a%%:*}; r=${a#*:}; b=${r%%:*}; e=${r#*:}; [ "$e" = "-" ] && e=""
    o=$OUT/$i.$n
    if [ "$MODE" = P ]; then PF="--proof $o"; else PF="--no-proof"; fi
    setsid nohup bash -c "env ${e//,/ } BAGUETTE_NODE_LIMIT=$NODES systemd-run --user --scope -q -p MemoryMax=32G \
      perf stat -e instructions:u,cycles:u -x, -o $o.perf timeout 3600 $b $PF --stats $Z > $o.out 2> $o.err; echo \$? > $o.exit;
      if [ -f $o.pbp ]; then md5sum < $o.pbp | cut -c1-32 > $o.pbpmd5; md5sum < $o.opb | cut -c1-32 > $o.opbmd5; rm -f $o.pbp $o.opb $o.*.rows; fi" \
      < /dev/null > /dev/null 2>&1 &
    echo $! > $o.pid
  done
done
