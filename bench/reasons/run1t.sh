#!/usr/bin/env bash
# M21-memory-T3 (D-0275): one run of one instance in the series' setting (D-0227, D-0265, D-0273):
# 16 GiB address space, --max-heap-mb 8192, MemoryMax=32G, --stats -f, --time-limit TL (300).
# usage: run1.sh ID ARM TAG
#   ARM B (proof) | D (--no-proof) | PB / PD (probe binary bin/probe-TAG.exe, no heap budget,
#       MemoryMax=64G, NODES node limit, BAGUETTE_MEMPROBE written next to the output)
set -u
ID=$1; ARM=$2; TAG=$3; [ -n "${4:-}" ] && NODES=$4
W=/scratch/arthur/reasons-work
TL=${TL:-300}
case $ARM in P*) TL=${PTL:-1800} ;; esac
FZN=$(ls $W/fzn07/flat/*/work/$ID.baguette.fzn /scratch/arthur/series-20261123/flat/*/work/$ID.baguette.fzn 2> /dev/null | head -1)
O=$W/runs/$TAG/$ARM; mkdir -p $O
OUT=$O/$ID
[ -n "$FZN" ] || { echo "no fzn" > $OUT.rc; exit 2; }
echo $$ > $OUT.pid
heap="--max-heap-mb 8192"; mem=32G; as=16777216; env=(); bin=$W/bin/main-$TAG.exe; lim=()
case $ARM in
  B) flags=(--proof $OUT) ;;
  D) flags=(--no-proof) ;;
  PB) flags=(--proof $OUT); heap="--max-heap-mb 65536"; mem=64G; as=unlimited; bin=$W/bin/probe-$TAG.exe
      env=(BAGUETTE_MEMPROBE=$OUT.probe.tsv); env+=(BAGUETTE_NODE_LIMIT=$((${NODES:-50}+1)) BAGUETTE_MEMPROBE_AT_NODE=${NODES:-50} BAGUETTE_MEMPROBE_NO_HEAP=1) ;;
  PD) flags=(--no-proof); heap="--max-heap-mb 65536"; mem=64G; as=unlimited; bin=$W/bin/probe-$TAG.exe
      env=(BAGUETTE_MEMPROBE=$OUT.probe.tsv); env+=(BAGUETTE_NODE_LIMIT=$((${NODES:-50}+1)) BAGUETTE_MEMPROBE_AT_NODE=${NODES:-50} BAGUETTE_MEMPROBE_NO_HEAP=1) ;;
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
  ls -l $OUT.opb $OUT.pbp 2> /dev/null | awk '{s+=$5} END {print s}' > $OUT.proofsize
  rm -f $OUT.opb $OUT.pbp $OUT.opb.rows
fi
rm -f $OUT.pid
