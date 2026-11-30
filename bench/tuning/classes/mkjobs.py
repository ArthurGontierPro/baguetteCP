#!/usr/bin/env python3
"""D-0287 (M19-config-T16): the instance list and the job list.

    python3 -I mkjobs.py list DIAG_INSTANCES HELDOUT EXTRA_IDS... > instances.lst
    python3 -I mkjobs.py jobs instances.lst FZN_DIR BIN > all.jobs

Arms (one binary): off and offb (the default), cls (BAGUETTE_PRIORITY=classes, D-0246), two
(BAGUETTE_PRIORITY=two), new (BAGUETTE_PB_WAKE=new); both modes; an instance's ten runs adjacent, the
arm order rotated by one per instance, the mode order alternated (D-0267's interleave).
"""
import sys

ARMS = [("off", "BAGUETTE_PRIORITY=off,BAGUETTE_PB_WAKE=all"), ("offb", "BAGUETTE_PRIORITY=off,BAGUETTE_PB_WAKE=all"),
        ("cls", "BAGUETTE_PRIORITY=classes,BAGUETTE_PB_WAKE=all"), ("two", "BAGUETTE_PRIORITY=two,BAGUETTE_PB_WAKE=all"),
        ("new", "BAGUETTE_PRIORITY=off,BAGUETTE_PB_WAKE=new")]


def main(argv):
    if argv[1] == "list":
        fam = {}
        for l in open(argv[3]):
            if l.strip() and not l.startswith("#"):
                f = l.rstrip("\n").split("\t"); fam[f[0]] = f[1]
        print("# D-0287 set: the 60 of D-0283 (bench/tuning/diag/instances.lst), then the held-out instances where "
              "learned PB rows ran most per node under D-0267's off arm")
        for l in open(argv[2]):
            if l.strip() and not l.startswith("#"):
                f = l.rstrip("\n").split("\t"); print("%s\t%s" % (f[0], f[1]))
        for i in argv[4:]:
            print("%s\t%s" % (i, fam[i]))
        return
    lst, fzn, b = argv[2:5]
    ids = [l.split("\t")[0].strip() for l in open(lst) if l.strip() and not l.startswith("#")]
    for k, i in enumerate(ids):
        a = ARMS[k % len(ARMS):] + ARMS[:k % len(ARMS)]
        modes = [("N", "--no-proof"), ("P", "--proof")]
        if k % 2: modes.reverse()
        for name, env in a:
            for m, flag in modes:
                print("%s.%s%s %s %s %s %s/%s.baguette.fzn" % (i, name, m, b, env, flag, fzn, i))


if __name__ == "__main__":
    main(sys.argv)
