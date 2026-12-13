#!/bin/bash
# D-0385 (agent-amorows): the job lists of the seeded campaign `amorows` (D-0381's minimise_campjobs.sh with the
# record's directories, three nodes and the with-proof mode only). The 423 instances of D-0348's campaign in md5 order
# of the id, dealt to fataepyc-07, fataepyc-06 and fataepyc-04 in turn (every run of an instance on one node, so that a
# time ratio compares runs of one machine and one period). The default side is today's default with no setting, named
# L, S1, S2, S3 (BAGUETTE_SEED unset, 1, 2, 3) so that pbcost4_rule.py's L side reads it; each candidate NAME=ENV adds
# NAME, NAMES1, NAMES2, NAMES3 (ENV comma-separated, plus the seeds). WITH PROOF ONLY (mkjobs.py's mode P): the
# candidate does not move the search without proof (D-0385 section 2). mkjobs.py's order (each instance's runs
# adjacent, the arm order rotated by one per instance).
#   amorows_campjobs.sh SRC OUTDIR NAME=ENV [NAME=ENV]        (SRC holds all.ids)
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
for r, nd in enumerate(("07", "06", "04")):
    open("%s/ids-%s.lst" % (sys.argv[2], nd), "w").write("".join(i + "\n" for k, i in enumerate(ids) if k % 3 == r))
PY
python3 $T/../cdcl/mkjobs.py /scratch/arthur/cdcl/amorows_07/camp/fzn $O/ids-07.lst P "${ARMS[@]}" > $O/amorows-07.jobs
python3 $T/../cdcl/mkjobs.py /scratch/arthur/cdcl/amorows/camp/fzn $O/ids-06.lst P "${ARMS[@]}" > $O/amorows-06.jobs
python3 $T/../cdcl/mkjobs.py /scratch/arthur/cdcl/amorows_04/camp/fzn $O/ids-04.lst P "${ARMS[@]}" > $O/amorows-04.jobs
wc -l $O/ids-*.lst $O/amorows-*.jobs
