#!/usr/bin/env bash
# D-0275: one perf-stat run at a node budget (method of D-0236/D-0243/D-0273).
# usage: pernode1.sh TAG INST MODE SEARCH N     MODE pf|np; SEARCH free|fixed
set -u
TAG=$1; INST=$2; MODE=$3; SEARCH=$4; N=$5
W=/scratch/arthur/reasons-work
C=/scratch/arthur/wt-reasons/bench/diff/corpus
case $INST in
  handball12) F=/cluster/arthur/baguette-results/alldiff/fzn/2014_elitserien_handball12.fzn ;;
  costas13) F=/cluster/arthur/baguette-results/alldiff/fzn/costas13.b.fzn ;;
  chessboard4) F=$C/2023_chessboard_chessboard4.fzn.gz ;;
  rcpsp11) F=$C/2013_rcpsp_11.fzn.gz ;;
esac
O=$W/pernode; mkdir -p $O
P=$O/$TAG.$INST.$MODE.$SEARCH.$N
src=$F
case $F in *.gz) src=$O/$INST.fzn; [ -f $src ] || zcat $F > $src ;; esac
flags=(--no-proof); [ $MODE = pf ] && flags=(--proof $P)
[ $SEARCH = fixed ] && flags+=(--fixed-search)
(
  ulimit -v 16000000
  BAGUETTE_NODE_LIMIT=$N systemd-run --user --scope -q -p MemoryMax=32G \
    perf stat -x, -e instructions:u -o $P.perf \
    timeout --foreground 1200 $W/bin/main-$TAG.exe --stats "${flags[@]}" $src > $P.out 2> $P.err
  echo "rc=$?" > $P.rc
)
if [ -f $P.pbp ]; then
  ls -l $P.opb $P.pbp | awk '{s+=$5} END {print s}' > $P.proofbytes
  md5sum $P.opb $P.pbp | awk '{print $1}' > $P.md5
  rm -f $P.opb $P.pbp
fi
md5sum $P.out | awk '{print $1}' >> $P.md5
