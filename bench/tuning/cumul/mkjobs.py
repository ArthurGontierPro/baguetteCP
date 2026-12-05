#!/usr/bin/env python3
"""M25-gap-T3 (agent-cumul): the job list of a campaign, after bench/tuning/pb/mkjobs_verdict.py.

    mkjobs.py MODES FZN_DIR IDS.lst NAME=ENV [NAME=ENV ...] > jobs

MODES is N (--no-proof), P (with proof) or NP. Every arm runs in every mode on FZN_DIR/<id>.baguette.fzn. An arm is
NAME=ENV, ENV comma-separated settings or "-". The runs of one instance in one mode are adjacent, the arm
order is rotated by one per instance and the mode order alternates, the instances in md5 order of the id,
so that no arm sits in a better or worse part of the campaign than another."""
import hashlib, sys
modes, d, lst = sys.argv[1:4]
arms = [a.split("=", 1) for a in sys.argv[4:]]
ids = [l.split("\t")[0].strip() for l in open(lst) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
flags = {"N": "--no-proof", "P": "--proof"}
for k, i in enumerate(ids):
    z = "%s/%s.baguette.fzn" % (d, i)
    ms = list(modes) if k % 2 == 0 else list(reversed(modes))
    for m in ms:
        r = k % len(arms)
        for a, env in arms[r:] + arms[:r]:
            print("%s.%s%s %s %s %s" % (i, a, m, env, flags[m], z))
