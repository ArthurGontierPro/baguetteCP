#!/usr/bin/env python3
"""D-0323 section 4 and D-0324 (agent-defaults2): the job list of the campaign `dflt2`, after
bench/tuning/cdcl/mkjobs.py, with one arm run only where it can change the program.

    dflt2_mkjobs.py FZN_DIR IDS.lst ONLY_ARM ONLY_IDS.lst NAME=ENV/FLAGS [NAME=ENV/FLAGS ...] > campaign.jobs

Every instance of IDS.lst gets every arm, except ONLY_ARM, which goes to the instances of ONLY_IDS.lst alone (R,
BAGUETTE_REIF_REASON=rung: on an instance whose model the rung form does not change it is the default's program).
Both modes. As mkjobs.py: the instances in md5 order of the id, each instance's runs adjacent, the arm order rotated
by one per instance and the mode order alternating, so that no arm sits in a better or worse part of the campaign."""
import hashlib, sys

d, lst, only_arm, only_lst = sys.argv[1:5]
arms = []
for a in sys.argv[5:]:
    name, rest = a.split("=", 1)
    env, flags = rest.split("/", 1)
    arms.append((name, env or "-", flags or "-"))
read = lambda f: [l.split("\t")[0].strip() for l in open(f) if l.strip() and not l.startswith("#")]
ids = read(lst)
only = set(read(only_lst))
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
allm = [("N", "--no-proof"), ("P", "--proof")]
for k, i in enumerate(ids):
    z = "%s/%s.baguette.fzn" % (d, i)
    mine = [a for a in arms if a[0] != only_arm or i in only]
    modes = allm if k % 2 == 0 else allm[::-1]
    for mode, flag in modes:
        r = k % len(mine)
        for a, env, flags in mine[r:] + mine[:r]:
            f = flag if flags == "-" else flags + ";" + flag
            print("%s.%s%s %s %s %s" % (i, a, mode, env, f, z))
