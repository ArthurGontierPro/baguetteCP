#!/bin/bash
# agent-inverse (D-0396). profcheck.sh ID N OUT: the instance at N nodes in both arms (proof), then each proof's check
# under `perf record -F 499` (user space), and `perf report` of the top symbols to OUT/<arm>.perf.txt. Pidfile OUT/pid.
set -u
id=$1; N=$2; O=$3; mkdir -p "$O"; echo $$ > "$O/pid"
B=/cluster/arthur/baguette-results/inverse/bin/inv-3f403cde.exe
for a in off on; do
  ( ulimit -v 16777216; BAGUETTE_INVERSE_AMO=$a BAGUETTE_NODE_LIMIT=$N $B --stats --max-heap-mb 8192 --proof $O/$a /scratch/arthur/inverse/inst/$id.fzn > $O/$a.out 2> $O/$a.err ) &
done; wait
for a in off on; do
  perf record -q -F 499 -o $O/$a.perf -- ~/.cargo/bin/veripb $O/$a.opb $O/$a.pbp > $O/$a.vp 2>&1 &
done; wait
for a in off on; do perf report -i $O/$a.perf --no-children --stdio 2>/dev/null | grep -v '^#' | grep -v '^$' | head -40 > $O/$a.perf.txt; done
find "$O" -maxdepth 1 \( -name '*.pbp' -o -name '*.opb' -o -name '*.perf' \) -delete
touch $O/DONE
