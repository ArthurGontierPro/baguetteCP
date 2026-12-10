#!/bin/bash
# D-0346 (agent-pbcost3): the campaign `pbcost3`'s two job lists, from D-0344's (`pbcost2`, the same split of the 423
# instances between fataepyc-06 and fataepyc-07, the same arms): the campaign directories renamed and the P arm's
# wake set to `count` (BAGUETTE_PB_DENSE is on by default).   pbcost3_jobs.sh SRC06 SRC07 OUTDIR
set -euo pipefail
S6=$1; S7=$2; O=$3
OLD='BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=keyed,BAGUETTE_PB_CLAUSE=rowclause'
NEW='BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_CLAUSE=rowclause'
sed -e "s|$OLD|$NEW|" -e 's|/scratch/arthur/cdcl/pbcost2/camp|/scratch/arthur/cdcl/pbcost3/camp|g' $S6 > $O/pbcost3-06.jobs
sed -e "s|$OLD|$NEW|" -e 's|/scratch/arthur/cdcl/pbcost2_07/camp|/scratch/arthur/cdcl/pbcost3_07/camp|g' $S7 > $O/pbcost3-07.jobs
wc -l $O/pbcost3-06.jobs $O/pbcost3-07.jobs
