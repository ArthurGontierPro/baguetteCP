#!/bin/bash
# smoke.sh NAME NODES : one instance of /scratch/arthur/check/fzn at a node budget under the three settings,
# the counters, the sizes and veripb's verdict (300 s at most). Output in /scratch/arthur/reif/smoke.
B=/scratch/arthur/reif/bin/main.exe
D=/scratch/arthur/reif/smoke; mkdir -p $D
F=/scratch/arthur/check/fzn/$1.baguette.fzn
[ -f "$F" ] || F=/scratch/arthur/compare2/fzn/$1.baguette.fzn
for s in bigm:bound clauses:bound clauses:rung; do
  p=$D/$1.${s/:/-}
  /usr/bin/time -f '%e s %M KB' -o $p.time env BAGUETTE_NODE_LIMIT=$2 BAGUETTE_REIF_ROWS=${s%:*} BAGUETTE_REIF_REASON=${s#*:} \
    taskset -c 108 timeout 600 $B --stats --proof $p $F > $p.out 2> $p.err
  rc=$?
  v=$(taskset -c 108 timeout 300 ~/.cargo/bin/veripb $p.opb $p.pbp 2>&1 | grep -a -m1 '^s \|rror' | cut -c1-60)
  echo "$s rc=$rc $(cat $p.time) out=$(md5sum < $p.out | cut -c1-6) opb=$(stat -c%s $p.opb) pbp=$(stat -c%s $p.pbp) $(grep -a -E '^stats: (nodes|conflicts) ' $p.err | awk '{printf "%s=%s ", $2, $3}') | ${v:-no verdict in 300 s}"
  rm -f $p.opb $p.pbp
done
