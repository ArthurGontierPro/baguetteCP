#!/usr/bin/env python3
"""D-0300: the job list of the campaign. Part A on D-0287's 72 instances (arms off, offb, pw = the indexed wake,
pwt = pw with BAGUETTE_PRIORITY=two), part B on D-0286's 81 (arms off, offb, root, yld = BAGUETTE_PROBE=yield);
the 60 instances in both sets run off and offb once. One binary; both modes; an instance's runs adjacent, the
arm order rotated by one per instance, the mode order alternated (D-0267's interleave).

    python3 -I mkjobs.py A_LIST B_LIST FZN_DIR BIN WAKE > all.jobs
"""
import sys


def ids(p):
    return [l.split("\t")[0].strip() for l in open(p) if l.strip() and not l.startswith("#")]


def main(argv):
    a_lst, b_lst, fzn, b, wake = argv[1:6]
    A, B = ids(a_lst), ids(b_lst)
    base = "BAGUETTE_PRIORITY=off,BAGUETTE_PB_WAKE=all,BAGUETTE_PROBE=off"
    arms_a = [("pw", "BAGUETTE_PRIORITY=off,BAGUETTE_PB_WAKE=%s,BAGUETTE_PROBE=off" % wake),
              ("pwt", "BAGUETTE_PRIORITY=two,BAGUETTE_PB_WAKE=%s,BAGUETTE_PROBE=off" % wake)]
    arms_b = [("root", "BAGUETTE_PRIORITY=off,BAGUETTE_PB_WAKE=all,BAGUETTE_PROBE=root"),
              ("yld", "BAGUETTE_PRIORITY=off,BAGUETTE_PB_WAKE=all,BAGUETTE_PROBE=yield")]
    order = A + [i for i in B if i not in A]
    for k, i in enumerate(order):
        arms = [("off", base), ("offb", base)]
        if i in A: arms += arms_a
        if i in B: arms += arms_b
        arms = arms[k % len(arms):] + arms[:k % len(arms)]
        modes = [("N", "--no-proof"), ("P", "--proof")]
        if k % 2: modes.reverse()
        for name, env in arms:
            for m, flag in modes:
                print("%s.%s%s %s %s %s %s/%s.baguette.fzn" % (i, name, m, b, env, flag, fzn, i))


if __name__ == "__main__":
    main(sys.argv)
