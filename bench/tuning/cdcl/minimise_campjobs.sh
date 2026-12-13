#!/bin/bash
# D-0381 (agent-implies): the job lists of the seeded campaign `minimise` (relearn_campjobs.sh of D-0371). The 423 instances of D-0348's campaign in md5
# order of the id, dealt to fataepyc-07 and fataepyc-06 in turn (every run of an instance on one node, so that a time
# ratio compares runs of one machine and one period). The default side is today's default `C'` with no setting, named
# L, S1, S2, S3 (BAGUETTE_SEED unset, 1, 2, 3) so that pbcost4_rule.py's L side reads it; each candidate NAME=ENV adds
# NAME, NAMES1, NAMES2, NAMES3 (ENV comma-separated, plus the seeds). Both modes. mkjobs.py's order (each instance's runs
# adjacent, the arm order rotated by one per instance, the mode order alternating).
#   minimise_campjobs.sh SRC OUTDIR NAME=ENV [NAME=ENV]        (SRC holds all.ids)
set -euo pipefail
SRC=$1; O=$2; shift 2; T=$(cd "$(dirname "$0")" && pwd)
ARMS=("L=-/-" "S1=BAGUETTE_SEED=1/-" "S2=BAGUETTE_SEED=2/-" "S3=BAGUETTE_SEED=3/-")
for c in "$@"; do
  n=${c%%=*}; e=${c#*=}
  ARMS+=("$n=$e/-" "${n}S1=$e,BAGUETTE_SEED=1/-" "${n}S2=$e,BAGUETTE_SEED=2/-" "${n}S3=$e,BAGUETTE_SEED=3/-")
done
python3 - "$SRC/all.ids" "$O" <<'PY'
import hashlib, sys
ids = [l.split("\t")[0].strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
for r, nd in enumerate(("07", "06")):
    open("%s/ids-%s.lst" % (sys.argv[2], nd), "w").write("".join(i + "\n" for k, i in enumerate(ids) if k % 2 == r))
PY
python3 $T/mkjobs.py /scratch/arthur/cdcl/minimise_07/camp/fzn $O/ids-07.lst NP "${ARMS[@]}" > $O/minimise-07.jobs
python3 $T/mkjobs.py /scratch/arthur/cdcl/minimise/camp/fzn $O/ids-06.lst NP "${ARMS[@]}" > $O/minimise-06.jobs
wc -l $O/ids-*.lst $O/minimise-*.jobs
