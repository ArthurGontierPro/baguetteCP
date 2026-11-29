#!/usr/bin/env bash
# D-0277 (agent-hashcons): one run of one instance in the series' setting (D-0227, D-0265, D-0275):
# 16 GiB address space, --max-heap-mb 8192, MemoryMax=32G, --stats -f, --time-limit TL (300).
# usage: run1.sh ID ARM TAG [NODES]
#   ARM B (proof) | D (--no-proof) | BF / DF (the same under --fixed-search)
#       | PB (probe binary bin/probe-TAG.exe, proof, no heap budget, MemoryMax=64G, probe at node NODES)
#       | NB (proof, no heap budget, MemoryMax=64G, node limit NODES: peak RSS / GC at equal nodes)
#   EXTRA_ENV: extra environment (space separated VAR=VAL), AS_KB: address space override
set -u
ID=$1; ARM=$2; TAG=$3; NODES=${4:-50}
W=/scratch/arthur/hashcons-work
TL=${TL:-300}
case $ARM in P*|N*) TL=${PTL:-1800} ;; esac
FZN=$(ls /scratch/arthur/reasons-work/fzn07/flat/*/work/$ID.baguette.fzn /scratch/arthur/series-20261123/flat/*/work/$ID.baguette.fzn 2> /dev/null | head -1)
O=$W/runs/$TAG/$ARM; mkdir -p $O
OUT=$O/$ID
[ -n "$FZN" ] || { echo "no fzn" > $OUT.rc; exit 2; }
echo $$ > $OUT.pid
heap="--max-heap-mb 8192"; mem=32G; as=${AS_KB:-16777216}; bin=$W/bin/main-$TAG.exe
env=(OCAMLRUNPARAM=${ORP:-v=0x400})
[ -n "${EXTRA_ENV:-}" ] && env+=($EXTRA_ENV)
case $ARM in
  B) flags=(--proof $OUT) ;;
  D) flags=(--no-proof) ;;
  BF) flags=(--fixed-search --proof $OUT) ;;
  DF) flags=(--fixed-search --no-proof) ;;
  PB) flags=(--proof $OUT); heap="--max-heap-mb 65536"; mem=64G; as=unlimited; bin=$W/bin/probe-$TAG.exe
      env+=(BAGUETTE_MEMPROBE=$OUT.probe.tsv BAGUETTE_NODE_LIMIT=$((NODES + 1)) BAGUETTE_MEMPROBE_AT_NODE=$NODES BAGUETTE_MEMPROBE_NO_HEAP=1) ;;
  BX) flags=(--proof $OUT); heap="--max-heap-mb 65536"; mem=64G; as=unlimited ;;
  NB) flags=(--proof $OUT); heap=""; mem=64G; as=unlimited
      env+=(BAGUETTE_NODE_LIMIT=$NODES) ;;
  *) echo "bad arm $ARM"; exit 2 ;;
esac
(
  ulimit -v $as
  env "${env[@]}" systemd-run --user --scope -q -p MemoryMax=$mem \
    /usr/bin/time -v -o $OUT.time timeout -s TERM $((TL + 60)) \
    $bin --stats -f $heap --time-limit $TL "${flags[@]}" $FZN > $OUT.out 2> $OUT.err
  echo "rc=$?" > $OUT.rc
)
if [ -f $OUT.opb ] || [ -f $OUT.pbp ]; then
  if [ -n "${KEEP_PBP:-}" ]; then md5sum $OUT.pbp | cut -d' ' -f1 > $OUT.pbpmd5; fi
  ls -l $OUT.opb $OUT.pbp 2> /dev/null | awk '{s+=$5} END {print s}' > $OUT.proofsize
  rm -f $OUT.opb $OUT.pbp $OUT.opb.rows
fi
rm -f $OUT.pid
