#!/bin/bash
# agent-inverse (D-0396). reach.sh BIN OUT: each instance of /scratch/arthur/inverse/inst compiled and
# propagated to its first node with BAGUETTE_INVERSE_AMO=on (BAGUETTE_NODE_LIMIT=1, --no-proof, --stats),
# so the `stats: invamo` line says how many of inverse's stage-2 scopes take the per-value lines and how
# many keep the pairwise lemmas. 8 at a time, 300 s each, MemoryMax=32G and a 16 GiB address space.
# One line per instance in OUT/reach.tsv. Pidfile OUT/pid.
set -u
BIN=$1; OUT=$2; mkdir -p "$OUT"; echo $$ > "$OUT/pid"
export BIN OUT
ls /scratch/arthur/inverse/inst/*.fzn | xargs -P 8 -I{} bash -c 'f={}; id=$(basename $f .fzn)
  ( ulimit -v 16777216; exec systemd-run --user --scope -q -p MemoryMax=32G env BAGUETTE_INVERSE_AMO=on BAGUETTE_NODE_LIMIT=1 \
      timeout -k 10 300 $BIN --stats --no-proof --max-heap-mb 8192 $f ) > $OUT/$id.out 2> $OUT/$id.err
  rc=$?; l=$(grep "^stats: invamo" $OUT/$id.err | awk "{print \$3, \$13}")
  printf "%s\t%s\t%s\n" $id $rc "${l:-none}" >> $OUT/reach.tsv'
touch "$OUT/DONE"
