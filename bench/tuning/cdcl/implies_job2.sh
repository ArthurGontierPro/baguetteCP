#!/bin/bash
# D-0380 (agent-implies): one run at a fixed node budget, caprows_job.sh's (D-0377) with its own proof directory.
# implies_job2.sh: the same with the proof directory in IMPLIES_PD (default the one above), so that two campaigns whose
# runs share a name do not delete each other's proofs (c2 and c3 did on one instance, D-0380 section 7).
#   implies_job.sh OUTDIR NAME BIN KIND MODE NODES FZN ENV...
# KIND stat: perf stat instructions:u and cycles:u, /usr/bin/time's wall and peak RSS, --stats, no BAGUETTE_DIAG; with
#   MODE P the proof is written to the node's local /scratch/arthur/implies/proof, its sizes kept (NAME.sizes) and
#   then deleted (price only), unless CHECK=1 is among ENV: then veripb judges it first (NAME.verdict).
# KIND diag: BAGUETTE_DIAG=1 BAGUETTE_PB_VS_CLAUSE=1 (D-0341, D-0380: no decision changed) and no proof, its diag lines kept in NAME.err (the search at a node budget is the same
#   with and without proof and with or without the diag, which only counts).
# ENV are VAR=VALUE settings on top of the default. Each run in its own scope, MemoryMax=32G; its PID in NAME.pid.
OUT=$1; N=$2; BIN=$3; KIND=$4; MODE=$5; NODES=$6; Z=$7; shift 7
o=$OUT/$N
echo $$ > "$o.pid"
CHECK=0; ENVS=()
for a in "$@"; do if [ "$a" = CHECK=1 ]; then CHECK=1; else ENVS+=("$a"); fi; done
if [ "$KIND" = stat ]; then
  PD=${IMPLIES_PD:-/scratch/arthur/implies/proof}; mkdir -p "$PD"; p=$PD/$N
  PF="--no-proof"; [ "$MODE" = P ] && PF="--proof $p"
  env "${ENVS[@]}" BAGUETTE_NODE_LIMIT="$NODES" systemd-run --user --scope -q -p MemoryMax=32G \
    /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
    perf stat -e instructions:u,cycles:u -x, -o "$o.perf" \
    "$BIN" $PF --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
  if [ "$MODE" = P ]; then
    echo "$(stat -c %s "$p.pbp" 2>/dev/null) $(stat -c %s "$p.opb" 2>/dev/null)" > "$o.sizes"
    if [ "$CHECK" = 1 ]; then
      systemd-run --user --scope -q -p MemoryMax=64G timeout 3600 ~/.cargo/bin/veripb "$p.opb" "$p.pbp" \
        > "$o.veripb" 2>&1
      echo $? > "$o.verdict"
    fi
    rm -f "$p.pbp" "$p.opb"
  fi
else
  env "${ENVS[@]}" BAGUETTE_DIAG=1 BAGUETTE_PB_VS_CLAUSE=1 BAGUETTE_NODE_LIMIT="$NODES" systemd-run --user --scope -q -p MemoryMax=32G \
    /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
    "$BIN" --no-proof --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
fi
touch "$o.done"
