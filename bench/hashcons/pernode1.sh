#!/usr/bin/env bash
# D-0277: one perf-stat run at a node budget (method of D-0236/D-0243/D-0273/D-0275).
# usage: pernode1.sh TAG INST MODE SEARCH N     MODE pf|np; SEARCH free|fixed
set -u
TAG=$1; INST=$2; MODE=$3; SEARCH=$4; N=$5
W=/scratch/arthur/hashcons-work
S=/scratch/arthur/series-20261123/flat
case $INST in
  handball12) F=/cluster/arthur/baguette-results/alldiff/fzn/2014_elitserien_handball12.fzn ;;
  costas13) F=/cluster/arthur/baguette-results/alldiff/fzn/costas13.b.fzn ;;
  blackhole9) F=$S/2011/work/2011_black-hole_9.baguette.fzn ;;
  cw0504) F=$S/2017/work/2017_crosswords_grid-05.04_dict-80.baguette.fzn ;;
  cw0502) F=$S/2017/work/2017_crosswords_grid-05.02_dict-55.baguette.fzn ;;
  nmseq395) F=/scratch/arthur/reasons-work/fzn07/flat/2013/work/2013_nmseq_395.baguette.fzn ;;
  d29) F=/scratch/arthur/reasons-work/fzn07/flat/2020/work/2020_whirlpool_d29.baguette.fzn ;;
  d12) F=/scratch/arthur/reasons-work/fzn07/flat/2020/work/2020_whirlpool_d12.baguette.fzn ;;
esac
O=$W/pernode; mkdir -p $O
P=$O/$TAG.$INST.$MODE.$SEARCH.$N
flags=(--no-proof); [ $MODE = pf ] && flags=(--proof $P)
[ $SEARCH = fixed ] && flags+=(--fixed-search)
(
  ulimit -v 33554432
  BAGUETTE_NODE_LIMIT=$N systemd-run --user --scope -q -p MemoryMax=32G \
    /usr/bin/time -v -o $P.time perf stat -x, -e instructions:u -o $P.perf \
    timeout --foreground 1800 $W/bin/main-$TAG.exe --stats "${flags[@]}" $F > $P.out 2> $P.err
  echo "rc=$?" > $P.rc
)
if [ -f $P.pbp ]; then
  ls -l $P.opb $P.pbp | awk '{s+=$5} END {print s}' > $P.proofbytes
  md5sum $P.opb $P.pbp | awk '{print $1}' > $P.md5
  rm -f $P.opb $P.pbp
fi
md5sum $P.out | awk '{print $1}' >> $P.md5
