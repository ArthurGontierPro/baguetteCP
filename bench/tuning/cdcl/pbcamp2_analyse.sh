#!/bin/bash
# D-0365 (agent-pbcamp2): gathers the campaign `pbcamp2` (fataepyc-07's and fataepyc-04's parts over ssh, fataepyc-06's
# local, no proofs) into the results directory, then the decision (pbcamp2_rule.py: pbcamp_rule.py's decision with C' as
# the X side, then the instances the seed does not move), the decomposition of C' against L per draw (pbcost6_decomp.py)
# and analyse.py's single-draw reading. After pbcamp_analyse.sh (D-0356).   pbcamp2_analyse.sh SRC
set -euo pipefail
SRC=$1; T=$(cd "$(dirname "$0")" && pwd); D=/cluster/arthur/baguette-results/pbcamp2/camp
mkdir -p $D/out
rsync -a --exclude '*.lock' fataepyc-07:/scratch/arthur/cdcl/pbcamp2_07/camp/out/ $D/out/
rsync -a --exclude '*.lock' fataepyc-04:/scratch/arthur/cdcl/pbcamp2_04/camp/out/ $D/out/
rsync -a --exclude '*.lock' /scratch/arthur/cdcl/pbcamp2/camp/out/ $D/out/
for f in all.ids heldout.ids codes.ids families.tsv; do cp $SRC/$f $D/; done
cp $T/pbcost6_heldout_outside68.ids $D/outside68.ids
ls $D/out/*.done | wc -l
python3 $T/pbcamp2_rule.py $D/heldout.ids $D/outside68.ids $D/codes.ids $D/families.tsv $D/out $SRC/fzn $D/all.ids > $D/rule.txt
python3 $T/pbcost6_decomp.py $D/all.ids $D/families.tsv $D/out $SRC/fzn K:L,KS1:S1,KS2:S2,KS3:S3 --list > $D/decomp.txt
ARMS="L K" BASE=L CANDS=K python3 $T/analyse.py $D/all.ids $D/families.tsv $D/out $SRC/fzn --controls $D/codes.ids > $D/analysis-single.txt
grep -B2 -A3 'BECOMES THE DEFAULT' $D/rule.txt
