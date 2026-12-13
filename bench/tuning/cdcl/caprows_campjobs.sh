#!/bin/bash
# D-0377 (agent-caprows): the job lists of one stage of the seeded campaign `caprows` (D-0377 section 4).
#   caprows_campjobs.sh STAGE_IDS OUTDIR "NODE NODE ..." NAME=ENV [NAME=ENV]
# The stage's instances in md5 order of the id, dealt to the nodes in turn (every run of an instance on one node, so a
# time ratio compares runs of one machine and one period). The default side is the base's default with no setting,
# named L, S1, S2, S3 (BAGUETTE_SEED unset, 1, 2, 3) so that pbcost4_rule.py reads it as the L side; each candidate
# NAME=ENV adds NAME, NAMES1, NAMES2, NAMES3 (ENV comma-separated, plus the seeds). Both modes, mkjobs.py's order (each
# instance's runs adjacent, the arm order rotated by one per instance, the mode order alternating). The instances sit
# in /scratch/arthur/cdcl/caprows/camp/fzn on every node (/scratch is local to each). Writes OUTDIR/ids-NODE.lst and
# OUTDIR/caprows-NODE.jobs. relearn_campjobs.sh's arms and order, with the node list as an argument.
set -euo pipefail
IDS=$1; O=$2; NODES=$3; shift 3; T=$(cd "$(dirname "$0")" && pwd)
ARMS=("L=-/-" "S1=BAGUETTE_SEED=1/-" "S2=BAGUETTE_SEED=2/-" "S3=BAGUETTE_SEED=3/-")
for c in "$@"; do
  n=${c%%=*}; e=${c#*=}
  ARMS+=("$n=$e/-" "${n}S1=$e,BAGUETTE_SEED=1/-" "${n}S2=$e,BAGUETTE_SEED=2/-" "${n}S3=$e,BAGUETTE_SEED=3/-")
done
python3 - "$IDS" "$O" $NODES <<'PY'
import hashlib, sys
ids = [l.split("\t")[0].strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
nodes = sys.argv[3:]
for r, nd in enumerate(nodes):
    open("%s/ids-%s.lst" % (sys.argv[2], nd), "w").write("".join(i + "\n" for k, i in enumerate(ids) if k % len(nodes) == r))
PY
for nd in $NODES; do
  python3 $T/mkjobs.py /scratch/arthur/cdcl/caprows/camp/fzn $O/ids-$nd.lst NP "${ARMS[@]}" > $O/caprows-$nd.jobs
done
wc -l $O/ids-*.lst $O/caprows-*.jobs
