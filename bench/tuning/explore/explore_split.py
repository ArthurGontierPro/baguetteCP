#!/usr/bin/env python3
"""D-0400 (agent-explore): arms against a reference at EQUAL NODE BUDGETS with seeds, by family.

    explore_split.py RUNS.tsv FZN_TAGS.tsv FZN_SENSE.tsv RUNDIR REF ARM [ARM ...]

Runs are named <id>.<arm><seed>. For each (instance, seed) both REF and ARM ran: conflicts a node and instructions a
node (geometric means of arm over REF, pairs with >= 1000 conflicts on both sides), and the incumbent at the budget on
the optimisations neither completes: better / worse / equal for the ARM, with the two-sided sign test's p."""
import math
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from explore_equal import TAGS, group, num, objective  # noqa: E402


def sign_p(b, w):
    n = b + w
    if n == 0:
        return 1.0
    k = min(b, w)
    p = sum(math.comb(n, i) for i in range(k + 1)) / 2 ** n
    return min(1.0, 2 * p)


def main():
    runs, tags, sense, rundir, ref = sys.argv[1:6]
    arms = sys.argv[6:]
    tg = {}
    for ln in open(tags):
        f = ln.rstrip("\n").split("\t")
        tg[f[0]] = dict(zip(TAGS, (int(x) for x in f[1:])))
    sn, ov = {}, {}
    for ln in open(sense):
        f = ln.rstrip("\n").split("\t")
        sn[f[0]], ov[f[0]] = f[1], (f[2] if len(f) > 2 else "")
    rows = [ln.rstrip("\n").split("\t") for ln in open(runs)]
    R = {}
    for f in rows[1:]:
        r = dict(zip(rows[0], f))
        r["path"] = os.path.join(rundir, r["id"] + "." + r["arm"] + ".out")
        R[(r["id"], r["arm"][:-1], r["arm"][-1])] = r
    print("arm\tgroup\tpairs\tconfl/node\tinstr/node\tincumbent b/w/e\tsign p")
    for arm in arms:
        agg = {}
        for (iid, a, seed), x in sorted(R.items()):
            if a != arm or iid not in tg:
                continue
            d = R.get((iid, ref, seed))
            if not d:
                continue
            for g in (group(tg[iid]), "ALL"):
                s = agg.setdefault(g, {"n": 0, "c": [], "i": [], "b": 0, "w": 0, "e": 0})
                s["n"] += 1
                if num(d["conflicts"]) >= 1000 and num(x["conflicts"]) >= 1000:
                    s["c"].append(math.log((num(x["conflicts"]) / num(x["nodes"])) / (num(d["conflicts"]) / num(d["nodes"]))))
                    if num(x["instr"]) and num(d["instr"]):
                        s["i"].append(math.log((num(x["instr"]) / num(x["nodes"])) / (num(d["instr"]) / num(d["nodes"]))))
                if x["complete"] == "0" and d["complete"] == "0" and sn.get(iid) != "satisfy":
                    ox, od = objective(x["path"], ov[iid]), objective(d["path"], ov[iid])
                    if ox and od:
                        ox, od = int(ox), int(od)
                        better = ox < od if sn[iid] == "minimize" else ox > od
                        s["b" if better else ("e" if ox == od else "w")] += 1
        for g, s in sorted(agg.items()):
            gm = lambda v: math.exp(sum(v) / len(v)) if v else float("nan")
            print(f"{arm}\t{g}\t{s['n']}\t{gm(s['c']):.3f}\t{gm(s['i']):.3f}\t{s['b']}/{s['w']}/{s['e']}\t"
                  f"{sign_p(s['b'], s['w']):.3f}")


main()
