#!/bin/bash
# D-0398: one run WITH proof and its check by veripb 3.0.2 (scripts/checker.sh's binary, ~/.cargo/bin/veripb).
#   explore_proof.sh OUTDIR NAME BIN NODES TLIM FZN [VAR=VALUE ...]
# The proof goes to /scratch/arthur/explore/proof (node-local), is judged, then deleted; the verdict in NAME.verdict.
OUT=$1; N=$2; BIN=$3; NODES=$4; TLIM=$5; Z=$6; shift 6
o=$OUT/$N; PD=/scratch/arthur/explore/proof; mkdir -p "$PD"; p=$PD/$N
echo $$ > "$o.pid"
NL=(); [ "$NODES" != 0 ] && NL=(BAGUETTE_NODE_LIMIT="$NODES")
env "$@" "${NL[@]}" BAGUETTE_CDCL_STATS=1 TMPDIR=/scratch/arthur/explore/tmp systemd-run --user --scope -q -p MemoryMax=32G \
  "$BIN" --proof "$p" --stats --max-heap-mb 8192 --time-limit "$TLIM" "$Z" > "$o.out" 2> "$o.err"
echo $? > "$o.exit"
systemd-run --user --scope -q -p MemoryMax=64G timeout 3600 "$HOME/.cargo/bin/veripb" "$p.opb" "$p.pbp" > "$o.veripb" 2>&1
v=$?
if [ $v -eq 0 ]; then echo VERIFIED > "$o.verdict"; else echo "REJECTED $v" > "$o.verdict"; fi
[ $v -eq 0 ] && rm -f "$p.opb" "$p.pbp"
touch "$o.done"
