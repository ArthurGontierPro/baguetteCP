#!/usr/bin/env python3
"""D-0398 (agent-explore): the arms at EQUAL NODE BUDGETS, by constraint family, against the default D.

    explore_equal.py RUNS.tsv FZN_TAGS.tsv FZN_SENSE.tsv RUNDIR[:RUNDIR...] ARM [ARM ...]

Per family: instances, conflicts a node (geometric mean of the arm over D, instances where both made >= 1000
conflicts), instructions a node (the price), the arm's genuine-row share of conflicts and the analyses it gave up
at the cap, prunings a learned PB row and a learned clause, entries of each kind a later walk resolved, and the
incumbent at the budget on the optimisations neither completes (better / worse / equal for the arm)."""
import math
import os
import re
import sys

sys.path.insert(0, __import__("os").path.dirname(__file__))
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
    return (math.exp(sum(map(math.log, xs)) / len(xs)), len(xs)) if xs else (float("nan"), 0)


def objective(out, var):
    """The objective's last value printed in a run's stdout, or None."""
    if not var:
        return None
    pat = re.compile(r"^" + re.escape(var) + r" = (-?\d+);")
    last = None
    try:
        for ln in open(out, errors="replace"):
            m = pat.match(ln)
            if m:
                last = m.group(1)
    except OSError:
        return None
    return last


def main():
    runs, tags, sense, rundir = sys.argv[1:5]
    arms = sys.argv[5:]
    tg = {}
    for ln in open(tags):
        f = ln.rstrip("\n").split("\t")
        tg[f[0]] = dict(zip(TAGS, (int(x) for x in f[1:])))
    sn, ov = {}, {}
    for ln in open(sense):
        f = ln.rstrip("\n").split("\t")
        sn[f[0]] = f[1]
        ov[f[0]] = f[2] if len(f) > 2 else ""
    rows = [ln.rstrip("\n").split("\t") for ln in open(runs)]
    by = {}
    for f in rows[1:]:
        r = dict(zip(rows[0], f))
        cands = [os.path.join(d_, r["id"] + "." + r["arm"] + ".out") for d_ in rundir.split(":")]
        r["path"] = next((c for c in cands if os.path.exists(c)), cands[0])
        by.setdefault(r["id"], {})[r["arm"]] = r
    print("arm\tgroup\tn\tconfl/node\tinstr/node\trich_share\ttoo_long/calls\tprune/pbrow\tprune/clause\t"
          "reason/pbrow\treason/clause\tcomplete(arm,D)\tincumbent b/w/e")
    for arm in ["D"] + arms:
        agg = {}
        for iid, a in sorted(by.items()):
            d, x = a.get("D"), a.get(arm)
            if not d or not x or iid not in tg:
                continue
            g = group(tg[iid])
            s = agg.setdefault(g, {"n": 0, "cpn": [], "ipn": [], "conf": 0, "rich": 0, "calls": 0, "tl": 0,
                                   "pbi": 0, "pbp": 0, "cli": 0, "clp": 0, "pbr": 0, "clr": 0, "cx": 0, "cd": 0,
                                   "b": 0, "w": 0, "e": 0})
            s["n"] += 1
            if num(d["conflicts"]) >= 1000 and num(x["conflicts"]) >= 1000:
                s["cpn"].append((num(x["conflicts"]) / num(x["nodes"])) / (num(d["conflicts"]) / num(d["nodes"])))
                if num(x["instr"]) and num(d["instr"]):
                    s["ipn"].append((num(x["instr"]) / num(x["nodes"])) / (num(d["instr"]) / num(d["nodes"])))
            for k, c in [("conf", "conflicts"), ("rich", "richer"), ("calls", "calls"), ("tl", "too_long"),
                         ("pbi", "pb_instances"), ("pbp", "pb_prune"), ("cli", "clause_instances"),
                         ("clp", "cls_prune"), ("pbr", "use_pb_reason"), ("clr", "use_cls_reason")]:
                s[k] += num(x.get(c))
            s["cx"] += x["complete"] == "1"
            s["cd"] += d["complete"] == "1"
            dir_ = sn.get(iid, "satisfy")
            if dir_ != "satisfy" and x["complete"] == "0" and d["complete"] == "0":
                ox, od = objective(x["path"], ov[iid]), objective(d["path"], ov[iid])
                if ox and od:
                    ox, od = int(ox), int(od)
                    better = ox < od if dir_ == "minimize" else ox > od
                    s["b" if better else ("e" if ox == od else "w")] += 1
                elif ox:
                    s["b"] += 1
                elif od:
                    s["w"] += 1
        for g, s in sorted(agg.items()):
            c, i = gm(s["cpn"]), gm(s["ipn"])
            print(f"{arm}\t{g}\t{s['n']}\t{c[0]:.3f} ({c[1]})\t{i[0]:.3f}\t{s['rich'] / max(1, s['conf']):.3f}\t"
                  f"{s['tl'] / max(1, s['calls']):.3f}\t{s['pbp'] / max(1, s['pbi']):.1f}\t"
                  f"{s['clp'] / max(1, s['cli']):.1f}\t{s['pbr'] / max(1, s['pbi']):.2f}\t"
                  f"{s['clr'] / max(1, s['cli']):.2f}\t{s['cx']},{s['cd']}\t{s['b']}/{s['w']}/{s['e']}")


if __name__ == "__main__":
    main()
