#!/usr/bin/env python3
"""D-0292 (M19-config-T15): the job list. Six arms x two modes per instance, the instance's twelve runs
adjacent, the arm order rotated by one per instance and the mode order alternated (D-0267's interleave).
Every other setting is the default; `c*` arms run the CDCL loop (BAGUETTE_CDCL=1, D-0219).

    python3 -I mkjobs.py instances.lst FZN_DIR [FZN_DIR2] > all.jobs
"""
import os
import sys

ARMS = [("doff", "BAGUETTE_MINIMISE=off"),
        ("doffb", "BAGUETTE_MINIMISE=off"),
        ("drec", "BAGUETTE_MINIMISE=rec"),
        ("coff", "BAGUETTE_MINIMISE=off,BAGUETTE_CDCL=1"),
        ("coffb", "BAGUETTE_MINIMISE=off,BAGUETTE_CDCL=1"),
        ("crec", "BAGUETTE_MINIMISE=rec,BAGUETTE_CDCL=1")]


def main(argv):
    ids = [l.split("\t")[0] for l in open(argv[1]) if l.strip() and not l.startswith("#")]
    dirs = argv[2:]
    for k, i in enumerate(ids):
        z = next(os.path.join(d, i + ".baguette.fzn") for d in dirs
                 if os.path.exists(os.path.join(d, i + ".baguette.fzn")))
        arms = ARMS[k % len(ARMS):] + ARMS[:k % len(ARMS)]
        modes = [("N", "--no-proof"), ("P", "--proof")]
        if k % 2:
            modes.reverse()
        for a, env in arms:
            for m, flag in modes:
                print("%s.%s%s %s %s %s" % (i, a, m, env, flag, z))


if __name__ == "__main__":
    main(sys.argv)
