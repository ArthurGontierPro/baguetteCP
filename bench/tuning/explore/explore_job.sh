#!/bin/bash
# D-0398 (agent-explore): one run of the exploration's measurements, without proof.
#   explore_job.sh OUTDIR NAME BIN NODES TLIM FZN [VAR=VALUE ...]
# perf stat's instructions:u in NAME.perf. NODES 0 = no node budget (BAGUETTE_NODE_LIMIT unset). BAGUETTE_DIAG=1 and BAGUETTE_CDCL_STATS=1 always: both only
# count (D-0377 section 3 measured the diag runs' conflicts equal to the plain runs'), so the search is the default's
# or the arm's. Each run in its own scope (MemoryMax=32G); this script's PID in NAME.pid, its exit in NAME.exit.
OUT=$1; N=$2; BIN=$3; NODES=$4; TLIM=$5; Z=$6; shift 6
o=$OUT/$N
echo $$ > "$o.pid"
NL=(); [ "$NODES" != 0 ] && NL=(BAGUETTE_NODE_LIMIT="$NODES")
env "$@" "${NL[@]}" BAGUETTE_DIAG=1 BAGUETTE_CDCL_STATS=1 TMPDIR=/scratch/arthur/explore/tmp \
  systemd-run --user --scope -q -p MemoryMax=32G \
  /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
  perf stat -e instructions:u -x, -o "$o.perf" \
  "$BIN" --no-proof --stats --max-heap-mb 8192 --time-limit "$TLIM" "$Z" > "$o.out" 2> "$o.err"
echo $? > "$o.exit"
touch "$o.done"
