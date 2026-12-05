#!/usr/bin/env python3
"""bench/tuning/lns/mkjobs.py -- the job file of one pass (M19-config-T20, D-0320).

    mkjobs.py IDS MODES ARM [ARM ...] > jobs.tsv

IDS is a file of `id<TAB>fzn` lines. MODES is N, P or NP (no proof, proof, both). An ARM is
`name` or `name:VAR=VALUE[,VAR=VALUE]`, and `name:-` sets nothing, which is the binary's default.
Each instance's runs are adjacent, the arm order rotated by one per instance and the mode order
alternated, the instances in md5 order of the id (D-0307's layout), so that the pool runs the arms
of one instance at the same time and no arm always goes first. Output lines are
`NAME<TAB>ENV<TAB>MODE<TAB>FZN` with NAME = id.arm.mode.
"""
import hashlib
import sys


def main(argv):
    ids = [l.rstrip("\n").split("\t") for l in open(argv[0]) if l.strip() and not l.startswith("#")]
    modes = list(argv[1])
    arms = []
    for a in argv[2:]:
        name, _, env = a.partition(":")
        arms.append((name, env or "-"))
    ids.sort(key=lambda r: hashlib.md5(r[0].encode()).hexdigest())
    for k, (i, fzn) in enumerate(ids):
        r = k % len(arms)
        rot = arms[r:] + arms[:r]
        ms = modes if k % 2 == 0 else modes[::-1]
        for m in ms:
            for name, env in rot:
                print("%s.%s.%s\t%s\t%s\t%s" % (i, name, m, env, m, fzn))


if __name__ == "__main__":
    main(sys.argv[1:])
