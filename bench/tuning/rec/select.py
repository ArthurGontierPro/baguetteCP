#!/usr/bin/env python3
"""D-0292 (M19-config-T15): the campaign's 80 instances, by a rule fixed before any run.

D-0283's 60 (bench/tuning/diag/instances.lst), plus 20 from bench/tuning/heldout.lst whose family is not
among those 60: the families ordered by sha1 of their name, the first 20, and in each the instance with
the smallest sha1 of its id.

    python3 -I select.py ../heldout.lst ../diag/instances.lst > instances.lst
"""
import hashlib
import sys


def rows(path):
    return [l.rstrip("\n").split("\t") for l in open(path) if l.strip() and not l.startswith("#")]


def h(s):
    return hashlib.sha1(s.encode()).hexdigest()


def main(argv):
    held = rows(argv[1])
    diag = rows(argv[2])
    seen = {r[1] for r in diag}
    fam = {}
    for r in held:
        if r[1] not in seen:
            fam.setdefault(r[1], []).append(r[0])
    print("# D-0292 rec set: D-0283's 60, then 20 new families (sha1 order), one instance each (sha1 order)")
    for r in diag:
        print("%s\t%s\tdiag" % (r[0], r[1]))
    for f in sorted(fam, key=h)[:20]:
        print("%s\t%s\tnew" % (min(fam[f], key=h), f))


if __name__ == "__main__":
    main(sys.argv)
