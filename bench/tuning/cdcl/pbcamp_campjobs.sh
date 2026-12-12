#!/bin/bash
# D-0356 (agent-pbcamp): the campaign `pbcamp`'s two job lists, after pbcost6_campjobs.sh (D-0352). The 423 instances of
# D-0348's campaign in md5 order of the id, dealt one to fataepyc-07 and one to fataepyc-06 in turn (every run of an
# instance on one node); arms L, S1..S3 (today's default, BAGUETTE_SEED unset, 1, 2, 3) and C, CS1..CS3 (C = Q +
# BAGUETTE_PB_COUNT_OPEN=on + BAGUETTE_PB_HYBRID=on, Q = BAGUETTE_PB_ONLY=on BAGUETTE_PB_WAKE=count
# BAGUETTE_PB_CLAUSE=rowclause BAGUETTE_PB_PROPAGATE_MAX=50), both modes.
#   pbcamp_campjobs.sh SRC OUTDIR        (SRC holds all.ids; the job lists name the instances under each node's $C/fzn)
set -euo pipefail
SRC=$1; O=$2; T=$(cd "$(dirname "$0")" && pwd)
C='BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_CLAUSE=rowclause,BAGUETTE_PB_PROPAGATE_MAX=50,BAGUETTE_PB_COUNT_OPEN=on,BAGUETTE_PB_HYBRID=on'
ARMS=("L=-/-" "S1=BAGUETTE_SEED=1/-" "S2=BAGUETTE_SEED=2/-" "S3=BAGUETTE_SEED=3/-"
      "C=$C/-" "CS1=$C,BAGUETTE_SEED=1/-" "CS2=$C,BAGUETTE_SEED=2/-" "CS3=$C,BAGUETTE_SEED=3/-")
python3 - "$SRC/all.ids" "$O" <<'PY'
import hashlib, sys
ids = [l.split("\t")[0].strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
open("%s/ids-07.lst" % sys.argv[2], "w").write("".join(i + "\n" for k, i in enumerate(ids) if k % 2 == 0))
open("%s/ids-06.lst" % sys.argv[2], "w").write("".join(i + "\n" for k, i in enumerate(ids) if k % 2 == 1))
PY
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcamp/camp/fzn $O/ids-06.lst NP "${ARMS[@]}" > $O/pbcamp-06.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/pbcamp_07/camp/fzn $O/ids-07.lst NP "${ARMS[@]}" > $O/pbcamp-07.jobs
wc -l $O/ids-*.lst $O/pbcamp-*.jobs
