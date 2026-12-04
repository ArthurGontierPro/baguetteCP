#!/usr/bin/env python3
"""M19-config-T18 (D-0315): the job list of a verdict campaign, after D-0309's mkjobs_heldout.py.

    mkjobs_verdict.py FZN_DIR IDS.lst NAME=ENV [NAME=ENV ...] > verdict.jobs

Every arm runs --no-proof (suffix N) and with proof (suffix P) on every instance FZN_DIR/<id>.baguette.fzn.
An arm is NAME=ENV, ENV comma-separated settings or "-". Each instance's runs are adjacent, the arm order is
rotated by one per instance and the mode order alternates, the instances in md5 order of the id, so that no
arm sits in a better or worse part of the campaign than another."""
import hashlib, sys
d, lst = sys.argv[1:3]
arms = [a.split("=", 1) for a in sys.argv[3:]]
ids = [l.split("\t")[0].strip() for l in open(lst) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
for k, i in enumerate(ids):
    z = "%s/%s.baguette.fzn" % (d, i)
    modes = (("N", "--no-proof"), ("P", "--proof")) if k % 2 == 0 else (("P", "--proof"), ("N", "--no-proof"))
    for mode, flag in modes:
        r = k % len(arms)
        for a, env in arms[r:] + arms[:r]:
            print("%s.%s%s %s %s %s" % (i, a, mode, env, flag, z))
