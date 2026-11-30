#!/usr/bin/env python3
"""D-0283 step 2: the job list. Six arms x two modes per instance, the instance's twelve runs adjacent,
the arm order rotated by one per instance and the mode order alternated (D-0267's interleave).

    python3 -I mkjobs.py instances.lst FZN_DIR > all.jobs
"""
import sys

ARMS = [("off", "BAGUETTE_MINIMISE=off,BAGUETTE_PRIORITY=off,BAGUETTE_PROBE=off"),
        ("offb", "BAGUETTE_MINIMISE=off,BAGUETTE_PRIORITY=off,BAGUETTE_PROBE=off"),
        ("root", "BAGUETTE_MINIMISE=root,BAGUETTE_PRIORITY=off,BAGUETTE_PROBE=off"),
        ("rec", "BAGUETTE_MINIMISE=rec,BAGUETTE_PRIORITY=off,BAGUETTE_PROBE=off"),
        ("cls", "BAGUETTE_MINIMISE=off,BAGUETTE_PRIORITY=classes,BAGUETTE_PROBE=off"),
        ("prb", "BAGUETTE_MINIMISE=off,BAGUETTE_PRIORITY=off,BAGUETTE_PROBE=root")]


def main(argv):
    ids = [l.split("\t")[0] for l in open(argv[1]) if l.strip() and not l.startswith("#")]
    for k, i in enumerate(ids):
        arms = ARMS[k % len(ARMS):] + ARMS[:k % len(ARMS)]
        modes = [("N", "--no-proof"), ("P", "--proof")]
        if k % 2: modes.reverse()
        for a, env in arms:
            for m, flag in modes:
                print("%s.%s%s %s %s %s/%s.baguette.fzn" % (i, a, m, env, flag, argv[2], i))


if __name__ == "__main__":
    main(sys.argv)
