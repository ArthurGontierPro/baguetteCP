#!/bin/bash
# D-0367 (agent-pbcamp3): the campaign `pbcamp3`'s job lists, pbcamp2_campjobs.sh (D-0365) with the new directories. The
# 423 instances of D-0348's campaign in md5 order of the id, dealt to fataepyc-07, fataepyc-06 and fataepyc-04 in turn
# (every run of an instance on one node, so that a time ratio compares runs of one machine and one period); arms L,
# S1..S3 (today's default, BAGUETTE_SEED unset, 1, 2, 3) and C' as K, KS1..KS3 (C' = BAGUETTE_PB_ONLY=on
# BAGUETTE_PB_WAKE=count BAGUETTE_PB_CLAUSE=rowclause BAGUETTE_PB_PROPAGATE_MAX=50 BAGUETTE_PB_COUNT_OPEN=on
# BAGUETTE_PB_HYBRID=on BAGUETTE_PB_MAX_TERMS=50, D-0358), both modes.
# The fallback of D-0367 section 2 (fataepyc-06 not free within 90 minutes of the first launch): 06's instances, in
# md5 order, dealt to 04 and 07 in turn, as pbcamp3-06on04.jobs and pbcamp3-06on07.jobs naming those nodes' $C/fzn.
#   pbcamp3_campjobs.sh SRC OUTDIR        (SRC holds all.ids)
set -euo pipefail
SRC=$1; O=$2; T=$(cd "$(dirname "$0")" && pwd)
K='BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_CLAUSE=rowclause,BAGUETTE_PB_PROPAGATE_MAX=50,BAGUETTE_PB_COUNT_OPEN=on,BAGUETTE_PB_HYBRID=on,BAGUETTE_PB_MAX_TERMS=50'
ARMS=("L=-/-" "S1=BAGUETTE_SEED=1/-" "S2=BAGUETTE_SEED=2/-" "S3=BAGUETTE_SEED=3/-"
      "K=$K/-" "KS1=$K,BAGUETTE_SEED=1/-" "KS2=$K,BAGUETTE_SEED=2/-" "KS3=$K,BAGUETTE_SEED=3/-")
python3 - "$SRC/all.ids" "$O" <<'PY'
import hashlib, sys
ids = [l.split("\t")[0].strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
for r, nd in enumerate(("07", "06", "04")):
    open("%s/ids-%s.lst" % (sys.argv[2], nd), "w").write("".join(i + "\n" for k, i in enumerate(ids) if k % 3 == r))
six = [i for k, i in enumerate(ids) if k % 3 == 1]
for r, nd in enumerate(("04", "07")):
    open("%s/ids-06on%s.lst" % (sys.argv[2], nd), "w").write("".join(i + "\n" for k, i in enumerate(six) if k % 2 == r))
PY
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcamp3_07/camp/fzn $O/ids-07.lst NP "${ARMS[@]}" > $O/pbcamp3-07.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcamp3/camp/fzn $O/ids-06.lst NP "${ARMS[@]}" > $O/pbcamp3-06.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcamp3_04/camp/fzn $O/ids-04.lst NP "${ARMS[@]}" > $O/pbcamp3-04.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcamp3_04/camp/fzn $O/ids-06on04.lst NP "${ARMS[@]}" > $O/pbcamp3-06on04.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcamp3_07/camp/fzn $O/ids-06on07.lst NP "${ARMS[@]}" > $O/pbcamp3-06on07.jobs
wc -l $O/ids-*.lst $O/pbcamp3-*.jobs
