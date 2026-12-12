#!/bin/bash
# D-0365 (agent-pbcamp2): the campaign `pbcamp2`'s three job lists, after pbcamp_campjobs.sh (D-0356). The 423 instances
# of D-0348's campaign in md5 order of the id, dealt to fataepyc-07, fataepyc-06 and fataepyc-04 in turn (every run of an
# instance on one node, so that a time ratio compares runs of one machine); arms L, S1..S3 (today's default,
# BAGUETTE_SEED unset, 1, 2, 3) and C' as K, KS1..KS3 (C' = C + BAGUETTE_PB_MAX_TERMS=50, D-0358; C = BAGUETTE_PB_ONLY=on
# BAGUETTE_PB_WAKE=count BAGUETTE_PB_CLAUSE=rowclause BAGUETTE_PB_PROPAGATE_MAX=50 BAGUETTE_PB_COUNT_OPEN=on
# BAGUETTE_PB_HYBRID=on, D-0356), both modes.
#   pbcamp2_campjobs.sh SRC OUTDIR        (SRC holds all.ids; the job lists name the instances under each node's $C/fzn)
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
PY
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcamp2_07/camp/fzn $O/ids-07.lst NP "${ARMS[@]}" > $O/pbcamp2-07.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcamp2/camp/fzn $O/ids-06.lst NP "${ARMS[@]}" > $O/pbcamp2-06.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcamp2_04/camp/fzn $O/ids-04.lst NP "${ARMS[@]}" > $O/pbcamp2-04.jobs
wc -l $O/ids-*.lst $O/pbcamp2-*.jobs
