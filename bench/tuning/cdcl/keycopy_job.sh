#!/bin/bash
# D-0383 (agent-keycopy): one run at a fixed node budget, after D-0382's lp_job.sh and D-0375's stat_one.sh.
#   kc_job.sh OUTDIR NAME BIN KIND MODE NODES FZN ENV...
# KIND stat: perf stat instructions:u,cycles:u,cache-misses:u (and L1-dcache-load-misses:u), --stats; MODE P writes the
#   proof to this node's /scratch/arthur/keycopy/proof/<outdir>/NAME, keeps the md5 of .pbp and .opb (NAME.md5), deletes it.
# KIND diag: BAGUETTE_KEYCOPY_DIAG=1 BAGUETTE_DIAG=1 BAGUETTE_PB_LEN_DIAG=1, no proof (counters only).
# KIND prof: perf record cycles:u at 999 Hz, no proof (MODE P: with proof, the proof deleted); the flat report in NAME.n
#   and, for the symbols named in KC_ANN (space-separated), perf annotate in NAME.ann.<sym>; data deleted.
# Each run in its own scope (MemoryMax=32G); its PID in NAME.pid.
OUT=$1; N=$2; BIN=$3; KIND=$4; MODE=$5; NODES=$6; Z=$7; shift 7
o=$OUT/$N
echo $$ > "$o.pid"
PD=/scratch/arthur/keycopy/proof/$(basename "$OUT"); mkdir -p "$PD"; p=$PD/$N
RUN="systemd-run --user --scope -q -p MemoryMax=32G"
PF="--no-proof"; [ "$MODE" = P ] && PF="--proof $p"
if [ "$KIND" = stat ]; then
  env "$@" BAGUETTE_NODE_LIMIT="$NODES" $RUN /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
    perf stat -e instructions:u,cycles:u,cache-misses:u -x, -o "$o.perf" \
    "$BIN" $PF --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
  if [ "$MODE" = P ]; then
    { md5sum < "$p.pbp" | cut -c1-32; md5sum < "$p.opb" | cut -c1-32; } > "$o.md5" 2>/dev/null
    echo "$(stat -c %s "$p.pbp" 2>/dev/null) $(stat -c %s "$p.opb" 2>/dev/null)" > "$o.sizes"
    rm -f "$p.pbp" "$p.opb"
  fi
elif [ "$KIND" = diag ]; then
  env "$@" BAGUETTE_KEYCOPY_DIAG=1 BAGUETTE_DIAG=1 BAGUETTE_PB_LEN_DIAG=1 BAGUETTE_NODE_LIMIT="$NODES" $RUN \
    /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
    "$BIN" --no-proof --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
else
  env "$@" BAGUETTE_NODE_LIMIT="$NODES" $RUN perf record -q -m 4 -e cycles:u -F 999 -o "$p.data" \
    "$BIN" $PF --stats --max-heap-mb 8192 --time-limit 3000 "$Z" > "$o.out" 2> "$o.err"
  echo $? > "$o.exit"
  rm -f "$p.pbp" "$p.opb"
  perf report -i "$p.data" --no-children -n --sort symbol --stdio 2>/dev/null | grep -v '^#' | grep -v '^$' | head -400 > "$o.n"
  for s in $KC_ANN; do
    perf annotate -i "$p.data" --stdio -s "$s" 2>/dev/null | grep -v '^\s*0.00 *:' | head -400 > "$o.ann.$s"
  done
  rm -f "$p.data"
fi
touch "$o.done"
