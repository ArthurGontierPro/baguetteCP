#!/usr/bin/env python3
"""D-0304 (compare5's mkjobs.py, D-0301): mkjobs.py HELDOUT.lst > all.jobs
Three arms: off and offb (BAGUETTE_REIF_ROWS=bigm, the default), slack (BAGUETTE_REIF_ROWS=clauses); each --no-proof and
with proof. Each instance's six runs adjacent,
the arm order rotated by one per instance, the mode order alternated, the instances in md5 order of the id. Files:
D-0267's re-flattened held-out set (mznlib unchanged since d3874fc8)."""
import hashlib, sys
ARMS = [("off", "BAGUETTE_REIF_ROWS=bigm"),
        ("offb", "BAGUETTE_REIF_ROWS=bigm"),
        ("cl", "BAGUETTE_REIF_ROWS=clauses,BAGUETTE_REIF_REASON=bound"),
        ("clr", "BAGUETTE_REIF_ROWS=clauses,BAGUETTE_REIF_REASON=rung")]
ids = [l.split("\t")[0] for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
for k, i in enumerate(ids):
    z = "/scratch/arthur/compare2/fzn/%s.baguette.fzn" % i
    r = k % len(ARMS)
    arms = ARMS[r:] + ARMS[:r]
    for mode, flag in ((("N", "--no-proof"), ("P", "--proof")) if k % 2 == 0 else (("P", "--proof"), ("N", "--no-proof"))):
        for a, env in arms:
            print("%s.%s%s %s %s %s" % (i, a, mode, env, flag, z))
