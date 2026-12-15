#!/usr/bin/env python3
"""D-0398 (agent-explore): the census of the default's learned constraints, by constraint family.

    explore_census.py RUNS.tsv FZN_TAGS.tsv [--per-instance]

RUNS.tsv is explore_parse.py's output with arms D (the default), K0 (BAGUETTE_PB_ANALYSIS=off: clauses only) and L
(BAGUETTE_PB_ONLY=off: the clause loop with PB rows beside). An instance's group is the first of cumulative,
all_different, global_cardinality, element, table, linear its .fzn holds (fzn_tags.tsv's columns)."""
import math
import sys

TAGS = ["alldiff", "cumul", "elem", "velem", "gcc", "lin_le", "lin_eq", "table", "circuit", "times"]


def num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return 0.0


def group(t):
    if t["cumul"] > 0:
        return "cumulative"
    if t["alldiff"] > 0:
        return "all_different"
    if t["gcc"] > 0:
        return "gcc"
    if t["elem"] + t["velem"] > 0:
        return "element"
    if t["table"] > 0:
        return "table"
    if t["lin_le"] + t["lin_eq"] > 0:
        return "linear"
    return "other"


def gmean(xs):
    xs = [x for x in xs if x > 0]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def main():
    runs, tags = sys.argv[1], sys.argv[2]
    per = "--per-instance" in sys.argv
    tg = {}
    for ln in open(tags):
        f = ln.rstrip("\n").split("\t")
        tg[f[0]] = dict(zip(TAGS, (int(x) for x in f[1:])))
    rows = [ln.rstrip("\n").split("\t") for ln in open(runs)]
    hdr = rows[0]
    by = {}
    for f in rows[1:]:
        r = dict(zip(hdr, f))
        by.setdefault(r["id"], {})[r["arm"]] = r
    agg = {}
    for iid, arms in sorted(by.items()):
        d = arms.get("D")
        if d is None or iid not in tg:
            continue
        g = group(tg[iid])
        conf = num(d["conflicts"])
        a = agg.setdefault(g, {"n": 0, "n500": 0, "conf": 0, "richer": 0, "calls": 0, "too_long": 0, "gu0": 0,
                                "gu1": 0, "cls_inst": 0, "pb_inst": 0, "cls_prune": 0, "pb_prune": 0,
                                "cls_confl": 0, "pb_confl": 0, "cls_reason": 0, "pb_reason": 0, "walk": 0,
                                "rich_shares": [], "both": 0, "kd": [], "ld": []})
        a["n"] += 1
        if conf >= 500:
            a["n500"] += 1
            a["rich_shares"].append(num(d["richer"]) / conf)
        for k, c in [("conf", "conflicts"), ("richer", "richer"), ("calls", "calls"), ("too_long", "too_long"),
                     ("gu0", "gu0"), ("gu1", "gu1"), ("cls_inst", "clause_instances"),
                     ("pb_inst", "pb_instances"), ("cls_prune", "cls_prune"), ("pb_prune", "pb_prune"),
                     ("cls_confl", "cls_confl"), ("pb_confl", "pb_confl"), ("cls_reason", "use_cls_reason"),
                     ("pb_reason", "use_pb_reason"), ("walk", "use_walk_entries")]:
            a[k] += num(d.get(c, 0))
        k0, l = arms.get("K0"), arms.get("L")
        if k0 and l and all(x["complete"] == "1" for x in (d, k0, l)):
            cd, ck, cl = num(d["conflicts"]), num(k0["conflicts"]), num(l["conflicts"])
            if min(cd, ck, cl) >= 100:
                a["both"] += 1
                a["kd"].append(ck / cd)
                a["ld"].append(cl / cd)
        if per:
            print(f"{iid}\t{g}\tconf={int(conf)}\trich={num(d['richer']) / conf if conf else 0:.3f}\t"
                  f"tl={num(d['too_long']) / max(1, num(d['calls'])):.2f}\tgu0={d['gu0']}\tgu1={d['gu1']}\t"
                  f"pbp/i={num(d['pb_prune']) / max(1, num(d['pb_instances'])):.1f}\t"
                  f"clp/i={num(d['cls_prune']) / max(1, num(d['clause_instances'])):.1f}\t"
                  f"cD={d['complete']}"
                  + (f"\tK0/D={num(k0['conflicts']) / max(1, conf):.2f}\tcK0={k0['complete']}" if k0 else "")
                  + (f"\tL/D={num(l['conflicts']) / max(1, conf):.2f}\tcL={l['complete']}" if l else ""))
    print("group\tn\tn500\tconflicts\trich_share(all)\trich_share(median inst)\ttoo_long/calls\tgu0/(gu0+gu1)\t"
          "prunes/inst pb\tprunes/inst cls\tconfl/inst pb\tconfl/inst cls\treason/inst pb\treason/inst cls\t"
          "complete_all3\tK0/D conflicts\tL/D conflicts")
    for g, a in sorted(agg.items()):
        rs = sorted(a["rich_shares"])
        med = rs[len(rs) // 2] if rs else float("nan")
        print(f"{g}\t{a['n']}\t{a['n500']}\t{int(a['conf'])}\t{a['richer'] / max(1, a['conf']):.3f}\t{med:.3f}\t"
              f"{a['too_long'] / max(1, a['calls']):.3f}\t{a['gu0'] / max(1, a['gu0'] + a['gu1']):.2f}\t"
              f"{a['pb_prune'] / max(1, a['pb_inst']):.2f}\t{a['cls_prune'] / max(1, a['cls_inst']):.2f}\t"
              f"{a['pb_confl'] / max(1, a['pb_inst']):.3f}\t{a['cls_confl'] / max(1, a['cls_inst']):.3f}\t"
              f"{a['pb_reason'] / max(1, a['pb_inst']):.2f}\t{a['cls_reason'] / max(1, a['cls_inst']):.2f}\t"
              f"{a['both']}\t{gmean(a['kd']):.3f}\t{gmean(a['ld']):.3f}")


main()
