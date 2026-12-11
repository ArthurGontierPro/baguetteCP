#!/bin/bash
# D-0352 (agent-pbcost4): the rerun `pbcost6r` of the instances P gains or loses against L in campaign pbcost4, under
# today's L (BAGUETTE_MINIMISE=rec, D-0349): three seeded draws a side (S1..S3 against PS1..PS3), both modes. The ids in
# md5 order dealt two to fataepyc-07 for one to fataepyc-06; mkjobs.py makes each node's list.
#   pbcost6_jobs.sh IDS OUTDIR
set -euo pipefail
IDS=$1; O=$2; T=$(cd "$(dirname "$0")" && pwd)
P='BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_CLAUSE=rowclause'
ARMS=("S1=BAGUETTE_SEED=1/-" "S2=BAGUETTE_SEED=2/-" "S3=BAGUETTE_SEED=3/-"
      "PS1=$P,BAGUETTE_SEED=1/-" "PS2=$P,BAGUETTE_SEED=2/-" "PS3=$P,BAGUETTE_SEED=3/-")
python3 - "$IDS" "$O" <<'PY'
import hashlib, sys
ids = [l.strip() for l in open(sys.argv[1]) if l.strip()]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
open("%s/ids-07.lst" % sys.argv[2], "w").write("".join(i + "\n" for k, i in enumerate(ids) if k % 3 != 2))
open("%s/ids-06.lst" % sys.argv[2], "w").write("".join(i + "\n" for k, i in enumerate(ids) if k % 3 == 2))
PY
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcost6r/camp/fzn $O/ids-06.lst NP "${ARMS[@]}" > $O/pbcost6r-06.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcost6r_07/camp/fzn $O/ids-07.lst NP "${ARMS[@]}" > $O/pbcost6r-07.jobs
wc -l $O/ids-*.lst $O/pbcost6r-*.jobs
