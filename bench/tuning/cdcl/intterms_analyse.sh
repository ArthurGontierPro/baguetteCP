#!/bin/bash
# D-0337 section 5 (agent-intterms): the campaign `intterms`'s tables. Copies the runs back from fataepyc-07
# (out/, without proofs) and runs analyse.py twice: the rule (BASE=W FLOOR=Wb CANDS=I) and, for D-0328's question,
# against the loop with clauses (BASE=L FLOOR=L CANDS="I W"; L has no floor arm, so its floor column is empty).
#   intterms_analyse.sh CAMP     (CAMP: the campaign's directory on 06, with all.ids, families.tsv, controls.ids, fzn/)
set -euo pipefail
CAMP=$1; T=$(cd "$(dirname "$0")" && pwd)
mkdir -p $CAMP/out
rsync -a fataepyc-07:/scratch/arthur/cdcl/intterms07/out/ $CAMP/out/
ARMS="W Wb I L" BASE=W FLOOR=Wb CANDS=I python3 $T/analyse.py $CAMP/all.ids $CAMP/families.tsv $CAMP/out \
  $CAMP/fzn --controls $CAMP/controls.ids > $CAMP/analysis-W.txt
ARMS="L I W" BASE=L FLOOR=L CANDS="I W" python3 $T/analyse.py $CAMP/all.ids $CAMP/families.tsv $CAMP/out \
  $CAMP/fzn --controls $CAMP/controls.ids > $CAMP/analysis-L.txt
# the codes and the controls, run by run: status, time, conflicts
for i in $(cat $CAMP/controls.ids) $(grep -E '^(H_|X2_)' $CAMP/all.ids); do
  for m in N P; do
    printf '%s %s' $i $m
    for a in W Wb I L; do
      o=$CAMP/out/$i.$a$m
      printf ' | %s %s %s' $a "$(tail -1 $o.stdout 2>/dev/null | tr -d '=' | cut -c1-12)" \
        "$(sed -n 's/TIME \([0-9.]*\).*/\1/p' $o.time 2>/dev/null)"
      grep -q 'VERIFIED' $o.veripb 2>/dev/null && printf ' v'
    done
    echo
  done
done > $CAMP/codes-controls.txt
