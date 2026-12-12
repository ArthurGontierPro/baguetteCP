#!/usr/bin/env python3
"""D-0359 (agent-richrows) step 1: the table of inventory.sh's runs.

    inventory_table.py IDS_DIR INV_DIR > inventory.txt

Per family (IDS_DIR/FAMILY.ids), over the instances that hold it: how many instances, on how many a reason of the
family entered `C`'s analysis in the run (its `diag: FAMILY-rows asked=` > 0), the questions in all, and the share of
the analysis's eliminations (`diag: pb ... steps=`) they are, as a median over the instances that asked and as a sum.
A question is one reason of the family read by the analysis (an eliminated entry or the conflict itself), as its row
or as the clause of its facts. Then one line per instance."""
import os, re, statistics, sys

FAMS = ["alldiff", "gcc", "cumulative", "element"]


def read(p):
    d = {}
    if not os.path.exists(p):
        return None
    for l in open(p):
        m = re.match(r"diag: (alldiff|gcc|cumulative|element)-rows asked=(\d+)", l)
        if m: d[m.group(1)] = int(m.group(2))
        m = re.match(r"diag: pb calls=(\d+) .*?steps=(\d+)", l)
        if m: d["calls"], d["steps"] = int(m.group(1)), int(m.group(2))
    return d


def main(argv):
    idsdir, inv = argv[1:3]
    sets = {f: [l.strip() for l in open(os.path.join(idsdir, f + ".ids")) if l.strip()] for f in FAMS}
    every = sorted(set().union(*sets.values()))
    runs = {i: read(os.path.join(inv, i + ".diag")) for i in every}
    print("family       held  asked>0  questions   steps(those)  share median  share sum")
    for f in FAMS:
        I = [i for i in sets[f] if runs[i] is not None]
        A = [i for i in I if runs[i].get(f, 0) > 0]
        q = sum(runs[i].get(f, 0) for i in I)
        st = sum(runs[i].get("steps", 0) for i in A)
        sh = [runs[i][f] / runs[i]["steps"] for i in A if runs[i].get("steps")]
        print("%-12s %4d  %7d  %10d  %13d  %12.3f  %9.3f" % (
            f, len(I), len(A), q, st, statistics.median(sh) if sh else 0, q / st if st else 0))
    print("\nper instance: calls steps " + " ".join(FAMS))
    for i in every:
        r = runs[i]
        if r is None:
            print("%s MISSING" % i); continue
        print("%s %d %d %s" % (i, r.get("calls", 0), r.get("steps", 0),
                               " ".join(str(r.get(f, "-")) if i in sets[f] else "." for f in FAMS)))


if __name__ == "__main__":
    main(sys.argv)
