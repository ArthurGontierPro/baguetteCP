#!/usr/bin/env python3
"""D-0287: the learned PB row wake experiment (10 instances where learned rows run most, 3 000 nodes, modes all,
false and new of BAGUETTE_PB_WAKE; BAGUETTE_PB_WAKE_DIAG=1 without proof, the .pbp hashed with proof).

    python3 -I pbwake.py /scratch/arthur/diag2/pbwake > pbwake.md
"""
import sys, os, re, glob

def main(argv):
    w = argv[1]
    ids = sorted({os.path.basename(p).split(".")[0] for p in glob.glob(os.path.join(w, "*.N.err"))})
    print("# D-0287: which wakes run a learned PB row (3 000 nodes, --no-proof for the counts)\n")
    print("| instance | mode | asks | with a literal on v false | falsified since the last run | learned_pb runs/node | eff/node | .pbp md5 | stdout same as all |")
    print("|---|---|---|---|---|---|---|---|---|")
    for i in ids:
        outs = {}
        for m in ("all", "false", "new"):
            p = os.path.join(w, "%s.%s" % (i, m))
            if not os.path.exists(p + ".N.err"): continue
            err = open(p + ".N.err", errors="replace").read()
            g = re.search(r"asks=(\d+) with_false=(\d+) with_new=(\d+)", err)
            f = re.search(r"stats: learned_pb\s+\d+ inst\s+([\d.]+) runs/node\s+([\d.]+) eff/node", err)
            md5 = open(p + ".pbp.md5").read().split()[0][:8] if os.path.exists(p + ".pbp.md5") else "-"
            outs[m] = open(p + ".N.out", errors="replace").read()
            a, fa, ne = (int(x) for x in g.groups()) if g else (0, 0, 0)
            print("| %s | %s | %d | %d (%.0f %%) | %d (%.0f %%) | %s | %s | %s | %s |" % (
                i, m, a, fa, 100.0 * fa / a if a else 0, ne, 100.0 * ne / a if a else 0,
                f.group(1) if f else "-", f.group(2) if f else "-", md5,
                "-" if m == "all" else ("yes" if outs[m] == outs.get("all") else "no")))

if __name__ == "__main__":
    main(sys.argv)
