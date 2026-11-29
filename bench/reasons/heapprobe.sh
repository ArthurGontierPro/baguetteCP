#!/usr/bin/env bash
# D-0275: probe at the heap crossings (1, 2, 4 GiB ...), stop after STOP_GIB, proof on, no budget.
# usage: heapprobe.sh ID TAG STOP_GIB
set -u
ID=$1; TAG=$2; G=$3
W=/scratch/arthur/reasons-work
FZN=$(ls $W/fzn07/flat/*/work/$ID.baguette.fzn 2> /dev/null | head -1)
O=$W/runs/$TAG/PH; mkdir -p $O
OUT=$O/$ID
echo $$ > $OUT.pid
BAGUETTE_MEMPROBE=$OUT.probe.tsv BAGUETTE_MEMPROBE_STOP_GIB=$G BAGUETTE_MEMPROBE_IN_ALARM=1 \
  systemd-run --user --scope -q -p MemoryMax=64G \
  /usr/bin/time -v -o $OUT.time timeout -s TERM 1800 \
  $W/bin/probe-$TAG.exe --stats -f --max-heap-mb 65536 --time-limit 1700 --proof $OUT $FZN > $OUT.out 2> $OUT.err
echo "rc=$?" > $OUT.rc
if [ -f $OUT.opb ] || [ -f $OUT.pbp ]; then
  ls -l $OUT.opb $OUT.pbp 2> /dev/null | awk '{s+=$5} END {print s}' > $OUT.proofsize
  rm -f $OUT.opb $OUT.pbp $OUT.opb.rows
fi
rm -f $OUT.pid
date -Is > $OUT.done
