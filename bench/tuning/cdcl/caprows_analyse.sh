#!/bin/bash
# D-0377 (agent-caprows): gathers the seeded campaign `caprows` from the nodes (no proofs) into the results directory,
# then for each candidate stage A's decision (caprows_rule.py: the family rule and the gate) and, once stage B has run,
# D-0356 section 3's rule on the 400 (relearn_rule.py, D-0371's, with the candidate for C and the default for L) and
# the decomposition against the default per draw (pbcost6_decomp.py), beside.
#   caprows_analyse.sh SRC "NODE NODE ..." STAGE NAME [NAME]     (STAGE A or B; SRC holds all.ids, heldout.ids,
#   codes.ids, families.tsv and fzn/, /scratch/arthur/cdcl/pbclause/camp on fataepyc-06)
set -euo pipefail
SRC=$1; NODES=$2; STAGE=$3; shift 3; T=$(cd "$(dirname "$0")" && pwd); D=/cluster/arthur/baguette-results/caprows/camp
IDS=/cluster/arthur/baguette-results/rows2/ids
mkdir -p $D/out
for nd in $NODES; do
  if [ "$nd" = "$(hostname -s)" ]; then rsync -a --exclude '*.lock' /scratch/arthur/cdcl/caprows/camp/out/ $D/out/
  else rsync -a --exclude '*.lock' $nd:/scratch/arthur/cdcl/caprows/camp/out/ $D/out/; fi
done
for f in all.ids heldout.ids codes.ids families.tsv; do cp $SRC/$f $D/; done
cp $T/pbcost6_heldout_outside68.ids $D/outside68.ids
ls $D/out | grep -c '\.done$'
for n in "$@"; do
  python3 $T/caprows_rule.py $n $IDS $D/out $SRC/fzn $D/families.tsv > $D/stageA-$n.txt
  tail -1 $D/stageA-$n.txt
  if [ "$STAGE" = B ]; then
    python3 $T/relearn_rule.py $n $D/heldout.ids $D/outside68.ids $D/codes.ids $D/families.tsv $D/out $SRC/fzn $D/all.ids > $D/rule-$n.txt
    python3 $T/pbcost6_decomp.py $D/all.ids $D/families.tsv $D/out $SRC/fzn $n:L,${n}S1:S1,${n}S2:S2,${n}S3:S3 --list > $D/decomp-$n.txt
    grep -B2 -A3 'BECOMES THE DEFAULT' $D/rule-$n.txt || true
  else
    python3 $T/pbcost6_decomp.py $IDS/union.ids $D/families.tsv $D/out $SRC/fzn $n:L,${n}S1:S1,${n}S2:S2,${n}S3:S3 --list > $D/decompA-$n.txt
  fi
done
