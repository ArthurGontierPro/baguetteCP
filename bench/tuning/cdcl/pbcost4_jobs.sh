#!/bin/bash
# D-0348 (agent-pbcost4): the campaign `pbcost4`'s three job lists. The 423 instances of D-0346's campaign (SRC: the
# 400 held-out, the 22 codes, costas 14), in md5 order of the id, dealt to fataepyc-06, -07 and -04 in turn; mkjobs.py
# makes each node's list (each instance's 16 runs adjacent, the arm order rotated, the mode order alternated), with that
# node's campaign directory as FZN_DIR.   pbcost4_jobs.sh SRC OUTDIR
set -euo pipefail
SRC=$1; O=$2; T=$(cd "$(dirname "$0")" && pwd)
P='BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_CLAUSE=rowclause'
ARMS=("L=-/-" "S1=BAGUETTE_SEED=1/-" "S2=BAGUETTE_SEED=2/-" "S3=BAGUETTE_SEED=3/-"
      "P=$P/-" "PS1=$P,BAGUETTE_SEED=1/-" "PS2=$P,BAGUETTE_SEED=2/-" "PS3=$P,BAGUETTE_SEED=3/-")
python3 - "$SRC/all.ids" "$O" <<'PY'
import hashlib, sys
ids = [l.split("\t")[0].strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
for k, node in enumerate(["06", "07", "04"]):
    open("%s/ids-%s.lst" % (sys.argv[2], node), "w").write("".join(i + "\n" for i in ids[k::3]))
PY
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcost4/camp/fzn $O/ids-06.lst NP "${ARMS[@]}" > $O/pbcost4-06.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcost4_07/camp/fzn $O/ids-07.lst NP "${ARMS[@]}" > $O/pbcost4-07.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcost4_04/camp/fzn $O/ids-04.lst NP "${ARMS[@]}" > $O/pbcost4-04.jobs
wc -l $O/ids-*.lst $O/pbcost4-*.jobs
