#!/usr/bin/env python3
"""D-0300: the learned PB row's wake on D-0287's 10 instances at 3 000 nodes. Arms: ball and bnew (main's binary
before D-0300, BAGUETTE_PB_WAKE=all and =new), all, new (the indexed ask) and slack (the slack counter) of the
branch. Without proof: instructions (perf, user) per node, learned-row runs per node (--stats), asks declined
(the engine's `advised`); with proof: the .pbp hashed (identity of all with ball and of new with bnew).

    python3 -I pre.py PRE_OUT_DIR > pre.md
"""
import sys, os, re, glob

ARMS = ["ball", "bnew", "all", "new", "slack"]


def rd(p):
    return open(p, errors="replace").read() if os.path.exists(p) else ""


def main(argv):
    o = argv[1]
    ids = sorted({os.path.basename(p).split(".")[0] for p in glob.glob(os.path.join(o, "*.ballN.done"))})
    print("# D-0300: learned PB row wakes, 3 000 nodes (instructions per node: --no-proof, release binaries)\n")
    print("| instance | arm | nodes | instr/node (M) | vs ball | learned_pb runs/node | .pbp md5 | same .pbp as | stdout same as ball |")
    print("|---|---|---|---|---|---|---|---|---|")
    ratios = {a: [] for a in ARMS}
    for i in ids:
        base = None
        md5s = {}
        outs = {}
        for a in ARMS:
            p = os.path.join(o, "%s.%s" % (i, a))
            err = rd(p + "N.stderr")
            nodes = re.search(r"^stats: nodes\s+(\d+)", err, re.M)
            ins = re.search(r"^(\d+),,instructions", rd(p + "N.perf"), re.M)
            lp = re.search(r"learned_pb\s+\d+ inst\s+([\d.]+) runs/node", err)
            md5s[a] = rd(p + "P.pbpmd5").split()[0][:8] if rd(p + "P.pbpmd5") else "-"
            outs[a] = rd(p + "N.stdout")
            n = int(nodes.group(1)) if nodes else 0
            ipn = int(ins.group(1)) / n / 1e6 if ins and n else None
            if a == "ball": base = ipn
            r = ipn / base if ipn and base else None
            if r: ratios[a].append(r)
            same = {"all": "ball", "new": "bnew"}.get(a)
            print("| %s | %s | %d | %s | %s | %s | %s | %s | %s |" % (
                i, a, n, "%.3f" % ipn if ipn else "-", "%.3f" % r if r else "-", lp.group(1) if lp else "-", md5s[a],
                ("yes" if md5s[a] == md5s[same] else "NO") if same else "-",
                "-" if a == "ball" else ("yes" if outs[a] == outs["ball"] else "no")))
    print("\nGeometric mean of instructions per node against ball:\n")
    import math
    for a in ARMS[1:]:
        v = ratios[a]
        if v: print("- %s: %.3f (n=%d, min %.3f, max %.3f)" % (a, math.exp(sum(map(math.log, v)) / len(v)), len(v), min(v), max(v)))


if __name__ == "__main__":
    main(sys.argv)
