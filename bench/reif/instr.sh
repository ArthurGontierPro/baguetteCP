#!/bin/bash
# D-0314 (agent-reif): instructions and wall time of one instance at a node budget under bigm and under
# clauses, with proof (the proof is written to /scratch and deleted). A count of instructions does not depend
# on the node's load, which a wall time on a shared node does.
#   instr.sh NAME NODES     -> /scratch/arthur/reif/instr/NAME.txt
B=/scratch/arthur/reif/bin/main.exe
D=/scratch/arthur/reif/instr; mkdir -p $D
F=/scratch/arthur/check/fzn/$1.baguette.fzn
[ -f "$F" ] || F=/scratch/arthur/compare2/fzn/$1.baguette.fzn
: > $D/$1.txt
for s in bigm clauses; do
  p=$D/$1.$s
  env BAGUETTE_NODE_LIMIT=$2 BAGUETTE_REIF_ROWS=$s BAGUETTE_REIF_REASON=bound \
    perf stat -e instructions:u -x, -o $p.perf /usr/bin/time -f '%e %M' -o $p.time \
    taskset -c ${CPU:-108} timeout 900 $B --stats --max-heap-mb 8192 --proof $p $F > $p.out 2> $p.err
  echo "$1 $s nodes=$(grep -a -E '^stats: nodes ' $p.err | awk '{print $3}') conflicts=$(grep -a -E '^stats: conflicts ' $p.err | awk '{print $3}') instructions=$(cut -d, -f1 $p.perf | grep -E '^[0-9]+$' | head -1) wall_rss=$(cat $p.time | tr '\n' ' ') opb=$(stat -c%s $p.opb) pbp=$(stat -c%s $p.pbp)" >> $D/$1.txt
  rm -f $p.opb $p.pbp
done
cat $D/$1.txt
