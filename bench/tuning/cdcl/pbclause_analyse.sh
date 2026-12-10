#!/bin/bash
# D-0341 (agent-pbclause): the campaign `pbclause`'s tables, as pbcost_analyse.sh. Copies the runs back from fataepyc-07 (out/,
# without proofs) and runs analyse.py with the rule's arms (BASE=L FLOOR=Lb CANDS=P, the codes as the controls), then
# pbcost_extra.py (the codes' answers run by run, the learned rows that say more than a clause, the instructions a
# conflict of P against L).
#   pbcost_analyse.sh CAMP     (CAMP: the campaign's directory on 06, with all.ids, families.tsv, codes.ids, fzn/)
set -euo pipefail
CAMP=$1; T=$(cd "$(dirname "$0")" && pwd)
mkdir -p $CAMP/out
rsync -a fataepyc-07:${C07:-/scratch/arthur/cdcl/pbclause07/camp}/out/ $CAMP/out/
ARMS="L Lb P" BASE=L FLOOR=Lb CANDS=P python3 $T/analyse.py $CAMP/all.ids $CAMP/families.tsv $CAMP/out \
  $CAMP/fzn --controls $CAMP/codes.ids > $CAMP/analysis.txt
FZN_DIR=$CAMP/fzn python3 $T/pbcost_extra.py $CAMP/all.ids $CAMP/codes.ids $CAMP/out > $CAMP/extra.txt
