#!/usr/bin/env python3
"""M19-config-T14 (D-0309): the cost of a conflict and the number of conflicts, per family and arm, in a study
campaign. percost.py OUTDIR LIST BASE ARM [ARM ...]

For each family and arm, against BASE, on the instances where both runs exist: the geometric mean of the ratio
of milliseconds per conflict (wall time over conflicts), and of the ratio of conflicts on the instances both
complete. A time ratio is the product of the two on those instances. Standard library only."""
import math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import study


def gm(xs):
    return "%.2f" % math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else "-"


def main(argv):
    out, lst, base = argv[1], argv[2], argv[3]
    arms = argv[4:]
    ids = [l.strip() for l in open(lst) if l.strip() and not l.startswith("#")]
    fams = []
    for i in ids:
        f = i.split("_")[1]
        if f not in fams:
            fams.append(f)
    data = {(i, a): study.run(out, "%s.%s" % (i, a)) for i in ids for a in [base] + arms}
    print("cell: ms per conflict ratio (all instances) / conflicts ratio (both complete, n), against %s" % base)
    print("| family | " + " | ".join(arms) + " |")
    print("|---|" + "---|" * len(arms))
    for f in fams + ["ALL"]:
        row = []
        for a in arms:
            pc, nc = [], []
            for i in ids:
                if f != "ALL" and i.split("_")[1] != f:
                    continue
                x, y = data[(i, base)], data[(i, a)]
                if not x or not y or not x["conflicts"] or not y["conflicts"]:
                    continue
                pc.append((y["time"] / y["conflicts"]) / (x["time"] / x["conflicts"]))
                if x["complete"] and y["complete"]:
                    nc.append(y["conflicts"] / x["conflicts"])
            row.append("%s / %s (%d)" % (gm(pc), gm(nc), len(nc)))
        print("| %s | " % f + " | ".join(row) + " |")


if __name__ == "__main__":
    main(sys.argv)
