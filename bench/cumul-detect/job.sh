#!/bin/bash
# M25-gap-T3 continued (D-0340). One run of the detection campaign:
#   job.sh PHASE INSTANCE.fzn
# PHASE is one of
#   check        BAGUETTE_CUMULATIVE_DETECT=check (both detections on every pass, compared;
#                a difference fails with "tree <> scan" on stderr), no proof, TL seconds;
#   id-scan      the scan with --proof at BAGUETTE_NODE_LIMIT=$IDNODES: stdout and proof
#   id-tree      the tree, same; the two are compared byte for byte by analyse.sh;
#   t-scan       the scan, no proof, BAGUETTE_NODE_LIMIT=$TNODES, BAGUETTE_DIAG=1, under
#   t-tree       perf stat (instructions): the searches are the same, so the difference
#                in instructions is the detection's;
#   r-D-K        repetition K of BAGUETTE_CUMULATIVE_DETECT=D (scan, tree, auto), no proof,
#                BAGUETTE_NODE_LIMIT=$TNODES, perf stat cycles, instructions and task-clock:
#                the whole run's time, for timing.py.
# C (the campaign directory, under /scratch/arthur/), BIN, TL (default 120), IDNODES
# (default 2000), TNODES (default 20000) come from the environment. Own scope MemoryMax=32G.
set -u
P=$1; Z=$2
case "$C" in /scratch/arthur/?*) ;; *) echo "job.sh: C=$C is not under /scratch/arthur" >&2; exit 2 ;; esac
TL=${TL:-120}; IDNODES=${IDNODES:-2000}; TNODES=${TNODES:-20000}
N=$(basename "$Z" .baguette.fzn)
o=$C/out/$P/$N
mkdir -p $C/out/$P $C/proofs
[ -f $o.exit ] && exit 0
E=(); PF=(--no-proof)
case $P in
  check) E=(BAGUETTE_CUMULATIVE_DETECT=check) ;;
  id-scan) E=(BAGUETTE_CUMULATIVE_DETECT=scan BAGUETTE_NODE_LIMIT=$IDNODES); PF=(--proof $C/proofs/$N.scan) ;;
  id-tree) E=(BAGUETTE_CUMULATIVE_DETECT=tree BAGUETTE_NODE_LIMIT=$IDNODES); PF=(--proof $C/proofs/$N.tree) ;;
  t-scan) E=(BAGUETTE_CUMULATIVE_DETECT=scan BAGUETTE_NODE_LIMIT=$TNODES BAGUETTE_DIAG=1) ;;
  t-tree) E=(BAGUETTE_CUMULATIVE_DETECT=tree BAGUETTE_NODE_LIMIT=$TNODES BAGUETTE_DIAG=1) ;;
  r-*-*) D=${P#r-}; D=${D%-*}; E=(BAGUETTE_CUMULATIVE_DETECT=$D BAGUETTE_NODE_LIMIT=$TNODES BAGUETTE_DIAG=1) ;;
  *) echo "job.sh: phase $P" >&2; exit 2 ;;
esac
env "${E[@]}" systemd-run --user --scope -q -p MemoryMax=32G \
  perf stat -e instructions:u,cycles:u,task-clock -x, -o $o.perf \
  /usr/bin/time -f 'TIME %e %M' -o $o.time \
  timeout -k 30 $((TL + 60)) $BIN "${PF[@]}" --stats --max-heap-mb 8192 --time-limit $TL $Z \
  > $o.stdout 2> $o.stderr
echo $? > $o.exit
if [[ $P == id-* ]]; then
  for f in $C/proofs/$N.${P#id-}.pbp $C/proofs/$N.${P#id-}.opb; do
    [ -f $f ] && md5sum < $f | cut -d' ' -f1 > $o.$(basename ${f##*.}).md5 && stat -c %s $f > $o.$(basename ${f##*.}).size
    rm -f $f
  done
fi
