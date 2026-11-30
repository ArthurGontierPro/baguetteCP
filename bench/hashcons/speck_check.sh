#!/usr/bin/env bash
# D-0277: is speck's first solution past node 257 545 on main too? Both binaries, no proof (the
# same search as with it, D-0126), node limit 258 000, stdout compared.
W=/scratch/arthur/hashcons-work
F=/scratch/arthur/series-20261123/flat/2023/work/2023_speck-optimisation_hard_0.baguette.fzn
O=$W/runs/speck; mkdir -p $O
for t in base final; do
  ( ulimit -v 16777216; BAGUETTE_NODE_LIMIT=258000 $W/bin/main-$t.exe --stats -f --no-proof $F > $O/$t.out 2> $O/$t.err ) &
done
wait
md5sum $O/*.out > $O/md5.txt
date -Is > $O/done
