#!/usr/bin/env python3
"""D-0286 (M19-config-T17): the job list. Five arms x two modes per instance, the ten runs of an instance
adjacent, arm order rotated by one per instance, mode order alternated (D-0267's interleave).

    python3 -I mkjobs.py instances.lst FZN_DIR NEW_BIN MAIN_BIN > all.jobs

Arms: off and offb (the branch, probing off), rootm (origin/main's binary, BAGUETTE_PROBE=root: the pass as
D-0250 built it), root (the branch, BAGUETTE_PROBE=root: store order, the budget now asked inside a probe),
deg (the branch, BAGUETTE_PROBE=degree: degree order, CPU cap 1 % of the limit).
"""
import sys

def main(argv):
    lst, fzn, new, old = argv[1:5]
    arms = [("off", new, "BAGUETTE_PROBE=off"), ("offb", new, "BAGUETTE_PROBE=off"),
            ("rootm", old, "BAGUETTE_PROBE=root"), ("root", new, "BAGUETTE_PROBE=root"),
            ("deg", new, "BAGUETTE_PROBE=degree")]
    ids = [l.split("\t")[0].strip() for l in open(lst) if l.strip() and not l.startswith("#")]
    for k, i in enumerate(ids):
        a = arms[k % len(arms):] + arms[:k % len(arms)]
        modes = [("N", "--no-proof"), ("P", "--proof")]
        if k % 2: modes.reverse()
        for name, b, env in a:
            for m, flag in modes:
                print("%s.%s%s %s %s %s %s/%s.baguette.fzn" % (i, name, m, b, env, flag, fzn, i))


if __name__ == "__main__":
    main(sys.argv)
