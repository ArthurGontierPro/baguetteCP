#!/bin/bash
# D-0385 (agent-amorows): gathers the seeded campaign `amorows` (fataepyc-07's part over ssh, fataepyc-06's local,
# no proofs) into the results directory, then the decision (amorows_rule.py: D-0356 section 3's
# rule with the candidate for C and today's default for L, in the with-proof mode, the only one run, D-0385 section 4)
# and the decomposition against the default per draw (pbcost6_decomp.py), beside. D-0381's minimise_analyse.sh with
# the campaign's directories.
#   amorows_analyse.sh SRC NAME
set -euo pipefail
SRC=$1; shift; T=$(cd "$(dirname "$0")" && pwd); D=/cluster/arthur/baguette-results/amorows/camp
mkdir -p $D/out
rsync -a --exclude '*.lock' fataepyc-07:/scratch/arthur/cdcl/amorows_07/camp/out/ $D/out/
[ -d /scratch/arthur/cdcl/amorows/camp/out ] && rsync -a --exclude '*.lock' /scratch/arthur/cdcl/amorows/camp/out/ $D/out/
for f in all.ids heldout.ids codes.ids families.tsv; do cp $SRC/$f $D/; done
cp $T/../cdcl/pbcost6_heldout_outside68.ids $D/outside68.ids
ls $D/out/*.done | wc -l
for n in "$@"; do
  python3 $T/amorows_rule.py $n $D/heldout.ids $D/outside68.ids $D/codes.ids $D/families.tsv $D/out $SRC/fzn $D/all.ids > $D/rule-$n.txt
  python3 $T/../cdcl/pbcost6_decomp.py $D/all.ids $D/families.tsv $D/out $SRC/fzn $n:L,${n}S1:S1,${n}S2:S2,${n}S3:S3 --list > $D/decomp-$n.txt
  grep -A3 'BECOMES THE DEFAULT' $D/rule-$n.txt
done
# beside, deciding nothing (added after the launch): the rows-changed and rows-same groups, check times and proof sizes
python3 $T/amorows_beside.py $D/out $SRC/fzn $D/heldout.ids $D/codes.ids /cluster/arthur/baguette-results/amorows/ident/camp_sizes.txt > $D/beside.txt
