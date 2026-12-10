#!/bin/bash
# D-0344 (agent-pbcost2): the campaign `pbcost2`'s tables, as pbclause_analyse.sh. The runs of its two halves
# (fataepyc-07's copied back without proofs, fataepyc-06's local) are gathered in CAMP/out, then analyse.py with the
# rule's arms (BASE=L FLOOR=Lb CANDS=P, the codes as the controls) and pbcost_extra.py.
#   pbcost2_analyse.sh CAMP SRC   (CAMP: the gathering directory; SRC: D-0341's camp dir, with all.ids, families.tsv,
#                                  codes.ids and fzn/)
set -euo pipefail
CAMP=$1; SRC=$2; T=$(cd "$(dirname "$0")" && pwd)
mkdir -p $CAMP/out
rsync -a --exclude '*.lock' fataepyc-07:${C07:-/scratch/arthur/cdcl/pbcost2_07/camp}/out/ $CAMP/out/
rsync -a --exclude '*.lock' ${C06:-/scratch/arthur/cdcl/pbcost2/camp}/out/ $CAMP/out/
for f in all.ids families.tsv codes.ids; do cp $SRC/$f $CAMP/; done
ARMS="L Lb P" BASE=L FLOOR=Lb CANDS=P python3 $T/analyse.py $CAMP/all.ids $CAMP/families.tsv $CAMP/out \
  $SRC/fzn --controls $CAMP/codes.ids > $CAMP/analysis.txt
FZN_DIR=$SRC/fzn python3 $T/pbcost_extra.py $CAMP/all.ids $CAMP/codes.ids $CAMP/out > $CAMP/extra.txt
