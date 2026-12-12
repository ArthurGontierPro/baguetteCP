#!/bin/bash
# D-0364 (agent-pbwhere): gathers the measurement `pbwhere` (fataepyc-07's and fataepyc-04's out/ over ssh, no proofs)
# into the results directory, out07/ and out04/ per node and out/ their union (rsync), then pbwhere_analyse.py
# (C' and C'' against L on pbcamp's time_bar set, pbcamp's C beside, the trajectories the seeds do not move, the ten
# instances carrying the excess) and pbqr_timedecomp.py's decomposition for each X side (its "node 06" is fataepyc-04
# here, relabelled).   pbwhere_analyse.sh SETDIR FZN_DIR
set -euo pipefail
SETDIR=$1; FZN=$2; T=$(cd "$(dirname "$0")" && pwd); D=/cluster/arthur/baguette-results/pbwhere
P=/cluster/arthur/baguette-results/pbcamp/camp
mkdir -p $D/out07 $D/out04 $D/out
rsync -a --exclude '*.lock' fataepyc-07:/scratch/arthur/cdcl/pbwhere_07/camp/out/ $D/out07/
rsync -a --exclude '*.lock' fataepyc-04:/scratch/arthur/cdcl/pbwhere_04/camp/out/ $D/out04/
rsync -a $D/out07/ $D/out/
rsync -a $D/out04/ $D/out/
# SETDIR may be the results directory itself, which holds these four files
[ "$(cd $SETDIR && pwd)" = "$D" ] || cp $SETDIR/set-N.ids $SETDIR/set-P.ids $SETDIR/pbwhere-07.jobs $SETDIR/pbwhere-04.jobs $D/
ls $D/out/*.done | wc -l
python3 $T/pbwhere_analyse.py $SETDIR $D/out $FZN $P/families.tsv $P/out > $D/where.txt
XARMS="K KS1 KS2 KS3" python3 $T/pbqr_timedecomp.py $SETDIR/set-N.ids $P/families.tsv $D/out $FZN $D/out04 --list 12 \
  | sed 's/node 06/node 04/' > $D/decomp-K.txt
XARMS="KL KLS1 KLS2 KLS3" python3 $T/pbqr_timedecomp.py $SETDIR/set-N.ids $P/families.tsv $D/out $FZN $D/out04 --list 12 \
  | sed 's/node 06/node 04/' > $D/decomp-KL.txt
grep -E 'time_bar' $D/where.txt | head -20
