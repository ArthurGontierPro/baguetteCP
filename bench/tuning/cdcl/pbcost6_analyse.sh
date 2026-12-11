#!/bin/bash
# D-0352 (agent-pbcost4): gathers the campaign `pbcost6` (fataepyc-07's part over ssh, fataepyc-06's local, no proofs) into
# the results directory, then the rule on means (pbcost4_rule.py with the Q arms), the decomposition of Q against L per
# draw (pbcost6_decomp.py), analyse.py's single-draw reading and pbcost_extra.py.   pbcost6_analyse.sh SRC
set -euo pipefail
SRC=$1; T=$(cd "$(dirname "$0")" && pwd); D=/cluster/arthur/baguette-results/pbcost6/camp
mkdir -p $D/out
rsync -a --exclude '*.lock' fataepyc-07:/scratch/arthur/cdcl/pbcost6_07/camp/out/ $D/out/
rsync -a --exclude '*.lock' /scratch/arthur/cdcl/pbcost6/camp/out/ $D/out/
for f in all.ids heldout.ids codes.ids families.tsv; do cp $SRC/$f $D/; done
ls $D/out/*.done | wc -l
XARMS="Q QS1 QS2 QS3" python3 $T/pbcost4_rule.py $D/heldout.ids $D/codes.ids $D/families.tsv $D/out $SRC/fzn > $D/rule.txt
python3 $T/pbcost6_decomp.py $D/all.ids $D/families.tsv $D/out $SRC/fzn Q:L,QS1:S1,QS2:S2,QS3:S3 --list > $D/decomp.txt
ARMS="L Q" BASE=L CANDS=Q python3 $T/analyse.py $D/all.ids $D/families.tsv $D/out $SRC/fzn --controls $D/codes.ids > $D/analysis-single.txt
tail -4 $D/rule.txt
