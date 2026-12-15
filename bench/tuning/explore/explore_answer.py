#!/usr/bin/env python3
"""D-0398 (agent-explore): nodes to the SAME answer (the optimum proved) against the default D, seeds paired.

    explore_answer.py FZN_TAGS.tsv RUNS.tsv [RUNS.tsv ...]

Arms are named <arm><seed> (seed 0 = BAGUETTE_SEED unset). For each instance, arm and seed where both D and the arm
complete, the ratio of nodes (and of conflicts and instructions) arm over D; per family the geometric mean over the
instance's seeds first, then over instances; and the completions of each side over every (instance, seed)."""
import math
import sys

TAGS = ["alldiff", "cumul", "elem", "velem", "gcc", "lin_le", "lin_eq", "table", "circuit", "times"]


def num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return 0.0


def group(t):
    for k, g in [("cumul", "cumulative"), ("alldiff", "all_different"), ("gcc", "gcc")]:
        if t[k] > 0:
            return g
    if t["elem"] + t["velem"] > 0:
        return "element"
    if t["table"] > 0:
        return "table"
    return "linear" if t["lin_le"] + t["lin_eq"] > 0 else "other"


def gm(xs):
    xs = [x for x in xs if x > 0]
    return math.exp(sum(map(math.log, xs)) / len(xs)) if xs else float("nan")


def main():
    tg = {}
    for ln in open(sys.argv[1]):
        f = ln.rstrip("\n").split("\t")
        tg[f[0]] = dict(zip(TAGS, (int(x) for x in f[1:])))
    runs = {}
    for p in sys.argv[2:]:
        rows = [ln.rstrip("\n").split("\t") for ln in open(p)]
        for f in rows[1:]:
            r = dict(zip(rows[0], f))
            arm, seed = r["arm"][:-1], r["arm"][-1]
            runs[(r["id"], arm, seed)] = r
    arms = sorted({a for (_, a, _) in runs} - {"D"})
    print("arm\tgroup\tinstances\tnodes arm/D\tconflicts arm/D\tinstr arm/D\tcomplete arm\tcomplete D")
    for arm in arms:
        agg = {}
        for iid in sorted({i for (i, _, _) in runs}):
            if iid not in tg:
                continue
            g = group(tg[iid])
            s = agg.setdefault(g, {"n": [], "c": [], "i": [], "ca": 0, "cd": 0})
            rn, rc, ri = [], [], []
            for seed in "0123":
                d, x = runs.get((iid, "D", seed)), runs.get((iid, arm, seed))
                if not d or not x:
                    continue
                s["ca"] += x["complete"] == "1"
                s["cd"] += d["complete"] == "1"
                if d["complete"] == "1" and x["complete"] == "1" and num(d["nodes"]) > 0:
                    rn.append(num(x["nodes"]) / num(d["nodes"]))
                    rc.append(max(1, num(x["conflicts"])) / max(1, num(d["conflicts"])))
                    if num(x["instr"]) and num(d["instr"]):
                        ri.append(num(x["instr"]) / num(d["instr"]))
            if rn:
                s["n"].append(gm(rn))
                s["c"].append(gm(rc))
                if ri:
                    s["i"].append(gm(ri))
        for g, s in sorted(agg.items()):
            print(f"{arm}\t{g}\t{len(s['n'])}\t{gm(s['n']):.3f}\t{gm(s['c']):.3f}\t{gm(s['i']):.3f}\t{s['ca']}\t{s['cd']}")
        alln = [x for s in agg.values() for x in s["n"]]
        allc = [x for s in agg.values() for x in s["c"]]
        alli = [x for s in agg.values() for x in s["i"]]
        print(f"{arm}\tALL\t{len(alln)}\t{gm(alln):.3f}\t{gm(allc):.3f}\t{gm(alli):.3f}\t"
              f"{sum(s['ca'] for s in agg.values())}\t{sum(s['cd'] for s in agg.values())}")


main()
