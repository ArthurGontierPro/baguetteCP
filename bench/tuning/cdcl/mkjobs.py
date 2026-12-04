#!/usr/bin/env python3
"""M19-config-T23 (D-0328): the job list of a campaign, after D-0315's mkjobs_verdict.py.

    mkjobs.py FZN_DIR IDS.lst MODES NAME=ENV/FLAGS [NAME=ENV/FLAGS ...] > campaign.jobs

MODES is N (--no-proof), P (with proof) or NP (both). An arm is NAME=ENV/FLAGS: ENV comma-separated settings or
"-", FLAGS the solver's flags with ';' for spaces or "-" (today's default). Each instance's runs are adjacent,
the arm order is rotated by one per instance and the mode order alternates, the instances in md5 order of the
id, so that no arm sits in a better or worse part of the campaign than another."""
import hashlib, sys
d, lst, modes_arg = sys.argv[1:4]
arms = []
for a in sys.argv[4:]:
    name, rest = a.split("=", 1)
    env, flags = rest.split("/", 1)
    arms.append((name, env or "-", flags or "-"))
ids = [l.split("\t")[0].strip() for l in open(lst) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
allm = [("N", "--no-proof"), ("P", "--proof")]
allm = [m for m in allm if m[0] in modes_arg]
for k, i in enumerate(ids):
    z = "%s/%s.baguette.fzn" % (d, i)
    modes = allm if k % 2 == 0 else allm[::-1]
    for mode, flag in modes:
        r = k % len(arms)
        for a, env, flags in arms[r:] + arms[:r]:
            f = flag if flags == "-" else flags + ";" + flag
            print("%s.%s%s %s %s %s" % (i, a, mode, env, f, z))
