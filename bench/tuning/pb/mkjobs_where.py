#!/usr/bin/env python3
"""M19-config-T18 (D-0315): the job list of the "where does PB conflict analysis pay" campaign.

    mkjobs_where.py FZN_DIR SUFFIX IDS.lst [ARM=ENV ...] > where.jobs

One run per instance and arm, --no-proof, the instance's arms adjacent and their order rotated by one per
instance. An arm is NAME=ENV, ENV comma-separated or "-". The default arms are `on` (the default) and `off`
(BAGUETTE_PB_ANALYSIS=off, clause learning alone). The instance file is FZN_DIR/<id>SUFFIX."""
import sys
d, suffix, lst = sys.argv[1:4]
arms = [a.split("=", 1) for a in sys.argv[4:]] or [["on", "-"], ["off", "BAGUETTE_PB_ANALYSIS=off"]]
ids = [l.split("\t")[0].strip() for l in open(lst) if l.strip() and not l.startswith("#")]
for k, i in enumerate(ids):
    r = k % len(arms)
    for a, env in arms[r:] + arms[:r]:
        print("%s.%sN %s --no-proof %s/%s%s" % (i, a, env, d, i, suffix))
