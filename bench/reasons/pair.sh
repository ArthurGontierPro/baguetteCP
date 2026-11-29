#!/usr/bin/env bash
# D-0275: one instance at a node budget with BIN, proof on (MODE=proof) or off (MODE=noproof):
# sha256 of stdout/.opb/.pbp, the --stats counters, peak RSS, wall. No heap budget, MemoryMax=64G.
# usage: pair.sh ID TAG NODES MODE [SEARCH]     SEARCH free (default) | fixed
set -u
ID=$1; TAG=$2; N=$3; MODE=$4; SEARCH=${5:-free}
W=/scratch/arthur/reasons-work
FZN=$(ls $W/fzn07/flat/*/work/$ID.baguette.fzn 2> /dev/null | head -1)
[ -n "$FZN" ] || FZN=$ID
B=$(basename $FZN .fzn)
O=$W/pairs/$TAG; mkdir -p $O
OUT=$O/$B.$N.$MODE.$SEARCH
fl=(); [ $SEARCH = fixed ] && fl=(--fixed-search)
pr=(--proof $OUT); [ $MODE = noproof ] && pr=(--no-proof)
echo $$ > $OUT.pid
BAGUETTE_NODE_LIMIT=$N systemd-run --user --scope -q -p MemoryMax=64G \
  /usr/bin/time -v -o $OUT.time timeout -s TERM 3000 \
  $W/bin/main-$TAG.exe --stats "${fl[@]}" "${pr[@]}" $FZN > $OUT.out 2> $OUT.err
echo "rc=$?" > $OUT.rc
{
  sha256sum < $OUT.out | cut -c1-16
  for x in opb pbp; do [ -f $OUT.$x ] && sha256sum < $OUT.$x | cut -c1-16; done
  grep '^stats:' $OUT.err | grep -v -i 'time\|secs\|seconds\| ms \|rss\|heap\|MB in all' | awk '{print $2, $3}'
} > $OUT.sig
ls -l $OUT.opb $OUT.pbp 2> /dev/null | awk '{s+=$5} END {print s+0}' > $OUT.proofsize
rm -f $OUT.opb $OUT.pbp $OUT.opb.rows $OUT.pid
date -Is > $OUT.done
