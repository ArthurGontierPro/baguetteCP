#!/bin/bash
# D-0356 (agent-pbcamp): gathers the campaign `pbcamp` (fataepyc-07's part over ssh, fataepyc-06's local, no proofs) into
# the results directory, then the decision (pbcamp_rule.py: pbcost4_rule.py's report on the 400 with the C arms, the 337
# of condition (f), the parity clause), the decomposition of C against L per draw (pbcost6_decomp.py) and analyse.py's
# single-draw reading. After pbcost6_analyse.sh (D-0352).   pbcamp_analyse.sh SRC
set -euo pipefail
SRC=$1; T=$(cd "$(dirname "$0")" && pwd); D=/cluster/arthur/baguette-results/pbcamp/camp
mkdir -p $D/out
rsync -a --exclude '*.lock' fataepyc-07:/scratch/arthur/cdcl/pbcamp_07/camp/out/ $D/out/
rsync -a --exclude '*.lock' /scratch/arthur/cdcl/pbcamp/camp/out/ $D/out/
for f in all.ids heldout.ids codes.ids families.tsv; do cp $SRC/$f $D/; done
cp $T/pbcost6_heldout_outside68.ids $D/outside68.ids
ls $D/out/*.done | wc -l
python3 $T/pbcamp_rule.py $D/heldout.ids $D/outside68.ids $D/codes.ids $D/families.tsv $D/out $SRC/fzn > $D/rule.txt
python3 $T/pbcost6_decomp.py $D/all.ids $D/families.tsv $D/out $SRC/fzn C:L,CS1:S1,CS2:S2,CS3:S3 --list > $D/decomp.txt
ARMS="L C" BASE=L CANDS=C python3 $T/analyse.py $D/all.ids $D/families.tsv $D/out $SRC/fzn --controls $D/codes.ids > $D/analysis-single.txt
tail -4 $D/rule.txt
