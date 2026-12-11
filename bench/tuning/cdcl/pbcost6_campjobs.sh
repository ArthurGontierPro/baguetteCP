#!/bin/bash
# D-0352 (agent-pbcost4): the campaign `pbcost6`'s two job lists: the 423 instances of D-0348's campaign in md5 order,
# two to fataepyc-07 for one to fataepyc-06; arms L, S1..S3 (today's default) and Q, QS1..QS3 (P with the cap 50).
#   pbcost6_campjobs.sh SRC OUTDIR
set -euo pipefail
SRC=$1; O=$2; T=$(cd "$(dirname "$0")" && pwd)
Q='BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_CLAUSE=rowclause,BAGUETTE_PB_PROPAGATE_MAX=50'
ARMS=("L=-/-" "S1=BAGUETTE_SEED=1/-" "S2=BAGUETTE_SEED=2/-" "S3=BAGUETTE_SEED=3/-"
      "Q=$Q/-" "QS1=$Q,BAGUETTE_SEED=1/-" "QS2=$Q,BAGUETTE_SEED=2/-" "QS3=$Q,BAGUETTE_SEED=3/-")
python3 - "$SRC/all.ids" "$O" <<'PY'
import hashlib, sys
ids = [l.split("\t")[0].strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
open("%s/ids-07.lst" % sys.argv[2], "w").write("".join(i + "\n" for k, i in enumerate(ids) if k % 3 != 2))
open("%s/ids-06.lst" % sys.argv[2], "w").write("".join(i + "\n" for k, i in enumerate(ids) if k % 3 == 2))
PY
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcost6/camp/fzn $O/ids-06.lst NP "${ARMS[@]}" > $O/pbcost6-06.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcost6_07/camp/fzn $O/ids-07.lst NP "${ARMS[@]}" > $O/pbcost6-07.jobs
wc -l $O/ids-*.lst $O/pbcost6-*.jobs
