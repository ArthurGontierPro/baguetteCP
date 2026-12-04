#!/usr/bin/env python3
"""D-0314 (agent-reif): keep, of the held-out campaign's jobs, those of the instances whose .opb changes
under BAGUETTE_REIF_ROWS=clauses (the census, census_table.py --list). On the others the two settings write
the same .opb, the same proof and the same counters at 300 nodes, so the arms would be one program run four
times.

    ho_filter.py ALL.jobs AFFECTED.lst > affected.jobs
Also writes camp/heldout_affected.lst, heldout.lst restricted to those instances (for the analysis)."""
import sys
aff = set(l.strip() for l in open(sys.argv[2]) if l.strip())
n = 0
for l in open(sys.argv[1]):
    name = l.split(' ', 1)[0].rsplit('.', 1)[0]
    if name in aff:
        sys.stdout.write(l)
        n += 1
R = '/cluster/arthur/baguette-results/reif/camp/'
with open(R + 'heldout_affected.lst', 'w') as f:
    for l in open(R + 'heldout.lst'):
        if l.startswith('#') or l.split('\t')[0] in aff:
            f.write(l)
sys.stderr.write('%d jobs for %d instances\n' % (n, len(aff)))
