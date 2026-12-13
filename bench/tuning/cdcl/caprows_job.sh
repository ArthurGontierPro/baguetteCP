#!/bin/bash
# D-0377 (agent-caprows): one phase-1 run at a fixed node budget.
#   caprows_job.sh OUTDIR NAME BIN KIND MODE NODES FZN ENV...
# KIND stat: perf stat instructions:u and cycles:u, /usr/bin/time's wall and peak RSS, --stats, no BAGUETTE_DIAG; with
#   MODE P the proof is written to the node's local /scratch/arthur/caprows/proof, its sizes kept (NAME.sizes) and
#   then deleted (price only, not checked). OUTDIR may be on /cluster; the proof never is.
# KIND diag: BAGUETTE_DIAG=1 and no proof, its diag lines kept (the search at a node budget is the same with and
#   without proof, and the diag only counts, so the counters stand for the stat run; NAME.err keeps every line).
# ENV are VAR=VALUE settings on top of the default. Each run in its own scope, MemoryMax=32G; its PID in NAME.pid.
OUT=$1; N=$2; BIN=$3; KIND=$4; MODE=$5; NODES=$6; Z=$7; shift 7
o=$OUT/$N
echo $$ > "$o.pid"
if [ "$KIND" = stat ]; then
  PD=/scratch/arthur/caprows/proof; mkdir -p "$PD"; p=$PD/$N
  PF="--no-proof"; [ "$MODE" = P ] && PF="--proof $p"
  env "$@" BAGUETTE_NODE_LIMIT="$NODES" systemd-run --user --scope -q -p MemoryMax=32G \
    /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
    perf stat -e instructions:u,cycles:u -x, -o "$o.perf" \
    "$BIN" $PF --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
  if [ "$MODE" = P ]; then
    echo "$(stat -c %s "$p.pbp" 2>/dev/null) $(stat -c %s "$p.opb" 2>/dev/null)" > "$o.sizes"
    rm -f "$p.pbp" "$p.opb"
  fi
else
  env "$@" BAGUETTE_DIAG=1 BAGUETTE_NODE_LIMIT="$NODES" systemd-run --user --scope -q -p MemoryMax=32G \
    /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
    "$BIN" --no-proof --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
fi
touch "$o.done"
