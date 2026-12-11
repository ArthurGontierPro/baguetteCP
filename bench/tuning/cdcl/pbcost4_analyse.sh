#!/bin/bash
# D-0348 (agent-pbcost4): the campaign `pbcost4`'s tables. pbcost4_sync.sh gathers the runs, then pbcost4_rule.py (the
# rule on means, the codes), analyse.py with each seeded pair as in D-0346 (BASE=L CANDS=P, the codes as the controls:
# D-0346's single-draw reading), pbcost_extra.py (conflicts and instructions a conflict) and pbcost2_family.py.
#   pbcost4_analyse.sh SRC     (SRC: D-0341's campaign directory, with all.ids, heldout.ids, codes.ids, families.tsv, fzn/)
set -euo pipefail
SRC=$1; T=$(cd "$(dirname "$0")" && pwd); D=/cluster/arthur/baguette-results/pbcost4
bash $T/pbcost4_sync.sh
for f in all.ids heldout.ids codes.ids families.tsv; do cp $SRC/$f $D/; done
python3 $T/pbcost4_rule.py $D/heldout.ids $D/codes.ids $D/families.tsv $D/out $SRC/fzn > $D/rule.txt
ARMS="L P" BASE=L CANDS=P python3 $T/analyse.py $D/all.ids $D/families.tsv $D/out $SRC/fzn --controls $D/codes.ids > $D/analysis-single.txt
FZN_DIR=$SRC/fzn python3 $T/pbcost_extra.py $D/all.ids $D/codes.ids $D/out > $D/extra.txt 2>&1 || true
python3 $T/pbcost2_family.py $D/all.ids $D/families.tsv $D/out > $D/family.txt 2>&1 || true
tail -5 $D/rule.txt
