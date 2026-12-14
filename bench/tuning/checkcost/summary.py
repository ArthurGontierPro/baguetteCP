#!/usr/bin/env python3
"""agent-checkcost (D-0386): one row per profiled check, from veripb-prof's PREFIX.prof.txt.

  summary.py DIR [LINECOUNTS]

LINECOUNTS is `wc -l` output (lines path) of the proofs, for the share of the proof read. Shares are of the
whole elapsed time: the .opb load, the parse and everything outside a rule, and each rule kind.
"""
import glob
import os
import sys


def main():
    d = sys.argv[1]
    total = {}
    if len(sys.argv) > 2:
        for ln in open(sys.argv[2]):
            n, p = ln.split()
            total[os.path.basename(p)[:-4]] = int(n)
    cols = ["rup-unhinted", "rup-hinted", "pol", "ia", "red", "del", "sol/soli"]
    print("instance\tdone\telapsed_s\tread\tload\tparse+rest\t" + "\t".join(cols) + "\tprojected_s")
    for f in sorted(glob.glob(os.path.join(d, "*.prof.txt"))):
        i = os.path.basename(f)[: -len(".prof.txt")]
        v, k = {}, {}
        for ln in open(f):
            p = ln.rstrip("\n").split("\t")
            if p[0] == "kind":
                k[p[1]] = float(p[3])
            elif len(p) == 2:
                v[p[0]] = p[1]
        el = float(v["elapsed_s"])
        read = int(v["last_line"]) / total[i] if i in total else float("nan")
        row = [i, v["done"], f"{el:.0f}", f"{read:.3f}", f"{float(v['load_s']) / el:.3f}",
               f"{float(v['parse_and_rest_s']) / el:.3f}"]
        row += [f"{k.get(c, 0.0) / el:.3f}" for c in cols]
        row.append(f"{el / read:.0f}" if read == read and read > 0 and v["done"] == "0" else "-")
        print("\t".join(row))


if __name__ == "__main__":
    main()
