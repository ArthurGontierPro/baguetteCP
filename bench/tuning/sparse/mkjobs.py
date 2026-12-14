#!/usr/bin/env python3
"""agent-sparse (D-0392): the job list of campaign `sparse`. Eight arms, both modes, per instance:
the off side L, S1, S2, S3 (BAGUETTE_SEED unset, 1, 2, 3) and the on side E, ES1, ES2, ES3 (the same with
BAGUETTE_ELEMENT_SCALE=on). mkjobs.py's order (D-0347): instances in md5 order of the id, each instance's sixteen
runs adjacent, the arm order rotated by one per instance, the mode order alternating.
    mkjobs.py IDS FZNDIR > jobs.txt"""
import hashlib, os, sys

ARMS = [("L", "-"), ("S1", "BAGUETTE_SEED=1"), ("S2", "BAGUETTE_SEED=2"), ("S3", "BAGUETTE_SEED=3"),
        ("E", "BAGUETTE_ELEMENT_SCALE=on"), ("ES1", "BAGUETTE_ELEMENT_SCALE=on,BAGUETTE_SEED=1"),
        ("ES2", "BAGUETTE_ELEMENT_SCALE=on,BAGUETTE_SEED=2"), ("ES3", "BAGUETTE_ELEMENT_SCALE=on,BAGUETTE_SEED=3")]
MODES = [("N", "--no-proof"), ("P", "--proof")]
ids = [l.split()[0] for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
fzn = sys.argv[2]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
for k, i in enumerate(ids):
    arms = ARMS[k % len(ARMS):] + ARMS[:k % len(ARMS)]
    for j, (a, env) in enumerate(arms):
        modes = MODES if (k + j) % 2 == 0 else MODES[::-1]
        for m, flag in modes:
            print("%s.%s%s %s %s %s" % (i, a, m, env, flag, os.path.join(fzn, i + ".baguette.fzn")))
