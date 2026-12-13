#!/bin/bash
# D-0382 (agent-longprop): one run at a fixed node budget.
#   lp_job.sh OUTDIR NAME BIN KIND MODE NODES FZN ENV...
# KIND stat: perf stat instructions:u,cycles:u, /usr/bin/time's wall and peak RSS, --stats; MODE P writes the proof to
#   this node's /scratch/arthur/longprop/proof/<run>, keeps its size (NAME.sizes) and deletes it (price only).
# KIND diag: BAGUETTE_DIAG=1 BAGUETTE_PB_WAKE_DIAG=1 BAGUETTE_PB_LEN_DIAG=1, no proof (the counters only).
# KIND prof: perf record cycles:u at 999 Hz, no proof; the flat report (perf report -n --sort symbol) in NAME.n, the data
#   on the node's /scratch, deleted after the report.
# Each run in its own scope (MemoryMax=32G); its PID in NAME.pid.
OUT=$1; N=$2; BIN=$3; KIND=$4; MODE=$5; NODES=$6; Z=$7; shift 7
o=$OUT/$N
echo $$ > "$o.pid"
PD=/scratch/arthur/longprop/proof/$(basename "$OUT"); mkdir -p "$PD"; p=$PD/$N
RUN="systemd-run --user --scope -q -p MemoryMax=32G"
if [ "$KIND" = stat ]; then
  PF="--no-proof"; [ "$MODE" = P ] && PF="--proof $p"
  env "$@" BAGUETTE_NODE_LIMIT="$NODES" $RUN /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
    perf stat -e instructions:u,cycles:u -x, -o "$o.perf" \
    "$BIN" $PF --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
  if [ "$MODE" = P ]; then
    echo "$(stat -c %s "$p.pbp" 2>/dev/null) $(stat -c %s "$p.opb" 2>/dev/null)" > "$o.sizes"
    rm -f "$p.pbp" "$p.opb"
  fi
elif [ "$KIND" = check ]; then
  # the proof at the budget judged by veripb to the conclusion the node limit leaves, then deleted (kept if REJECTED)
  env "$@" BAGUETTE_NODE_LIMIT="$NODES" $RUN /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
    "$BIN" --proof "$p" --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
  echo "$(stat -c %s "$p.pbp" 2>/dev/null) $(stat -c %s "$p.opb" 2>/dev/null)" > "$o.sizes"
  systemd-run --user --scope -q -p MemoryMax=64G /usr/bin/time -f 'VTIME %e %M' -o "$o.vtime" \
    timeout 3600 /users/grad/arthur/.cargo/bin/veripb "$p.opb" "$p.pbp" > "$o.veripb" 2>&1; echo "exit $?" >> "$o.veripb"
  if grep -q -E 'Checking error|Verification error' "$o.veripb"; then echo "$N REJECTED" >> "$OUT/ALARM"
  else rm -f "$p.pbp" "$p.opb"; fi
elif [ "$KIND" = diag ]; then
  env "$@" BAGUETTE_DIAG=1 BAGUETTE_PB_WAKE_DIAG=1 BAGUETTE_PB_LEN_DIAG=1 BAGUETTE_NODE_LIMIT="$NODES" $RUN \
    /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
    "$BIN" --no-proof --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
else
  env "$@" BAGUETTE_NODE_LIMIT="$NODES" $RUN perf record -q -m 4 -e cycles:u -F 999 -o "$p.data" \
    "$BIN" --no-proof --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
  perf report -i "$p.data" --no-children -n --sort symbol --stdio 2>/dev/null | grep -v '^#' | grep -v '^$' | head -400 > "$o.n"
  rm -f "$p.data"
fi
touch "$o.done"
