#!/bin/bash
# D-0359 (agent-richrows) step 2: the campaign `rows`'s job lists, one per node, after pbcamp_campjobs.sh (D-0356).
#   rows_campjobs.sh IDS_DIR OUTDIR NODE_A NODE_B [FAMILY ...]
# The instances of the families named (default alldiff gcc cumulative) in md5 order of the id, dealt one to NODE_A and
# one to NODE_B in turn (every run of an instance on one node, so that its time ratios compare runs of one machine);
# rows_jobs.py's arms (the C side, and each family's four arms on the instances that hold it), both modes. The job
# lists name the instances under /scratch/arthur/cdcl/richrows/$CAMP/fzn on each node (pbcost4_launch.sh's $C/fzn),
# CAMP defaulting to camp (the campaign `rows`; the element campaign of step 3 is ecamp).
set -euo pipefail
IDS=$1; O=$2; A=$3; B=$4; shift 4
FAMS=("$@"); [ ${#FAMS[@]} -eq 0 ] && FAMS=(alldiff gcc cumulative)
T=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$O"
python3 "$T/rows_jobs.py" /scratch/arthur/cdcl/richrows/${CAMP:-camp}/fzn "$IDS" "${FAMS[@]}" > "$O/all.jobs"
python3 - "$O" "$A" "$B" <<'PY'
import hashlib, sys
o, a, b = sys.argv[1:4]
lines = open("%s/all.jobs" % o).read().splitlines()
ids = sorted({l.split()[0].rsplit(".", 1)[0] for l in lines}, key=lambda i: hashlib.md5(i.encode()).hexdigest())
node = {i: (a if k % 2 == 0 else b) for k, i in enumerate(ids)}
for n in (a, b):
    open("%s/ids-%s.lst" % (o, n), "w").write("".join(i + "\n" for i in ids if node[i] == n))
    open("%s/rows-%s.jobs" % (o, n), "w").write("".join(l + "\n" for l in lines if node[l.split()[0].rsplit(".", 1)[0]] == n))
PY
wc -l "$O"/ids-*.lst "$O"/rows-*.jobs
