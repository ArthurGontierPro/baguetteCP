#!/bin/bash
# D-0381 (agent-implies): gathers the seeded campaign `minimise` (fataepyc-07's part over ssh, fataepyc-06's local, no
# proofs) into the results directory, then the decision (minimise_rule.py: D-0356 section 3's rule with the candidate
# for C and the default C' for L, then the instances the seed does not move) and the decomposition against the default
# per draw (pbcost6_decomp.py), beside. relearn_analyse.sh of D-0371 with the campaign's directories.
#   minimise_analyse.sh SRC NAME
set -euo pipefail
SRC=$1; shift; T=$(cd "$(dirname "$0")" && pwd); D=/cluster/arthur/baguette-results/minimise/camp
mkdir -p $D/out
rsync -a --exclude '*.lock' fataepyc-07:/scratch/arthur/cdcl/minimise_07/camp/out/ $D/out/
[ -d /scratch/arthur/cdcl/minimise/camp/out ] && rsync -a --exclude '*.lock' /scratch/arthur/cdcl/minimise/camp/out/ $D/out/
for f in all.ids heldout.ids codes.ids families.tsv; do cp $SRC/$f $D/; done
cp $T/pbcost6_heldout_outside68.ids $D/outside68.ids
ls $D/out/*.done | wc -l
for n in "$@"; do
  python3 $T/minimise_rule.py $n $D/heldout.ids $D/outside68.ids $D/codes.ids $D/families.tsv $D/out $SRC/fzn $D/all.ids > $D/rule-$n.txt
  python3 $T/pbcost6_decomp.py $D/all.ids $D/families.tsv $D/out $SRC/fzn $n:L,${n}S1:S1,${n}S2:S2,${n}S3:S3 --list > $D/decomp-$n.txt
  grep -B2 -A3 'BECOMES THE DEFAULT' $D/rule-$n.txt
done
