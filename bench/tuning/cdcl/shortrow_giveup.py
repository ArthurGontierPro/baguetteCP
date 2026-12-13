#!/usr/bin/env python3
"""D-0379 (agent-shortrow): the give-ups of the single PB analysis's cap, summed from the diag runs.

    shortrow_giveup.py OUTDIR ARMTAG [--per-instance]

Reads OUTDIR/*.ARMTAG.{N,P}.diag.err: the `diag: pb` line (the analyses and their fallbacks) and the two
`diag: pb-giveup` lines (step0: the conflict row itself over the cap; later: after a step), and prints, per mode and
per group (D-0368's three families, the rest), the shares a give-up's working row holds: terms falsified at the
conflict level, below it above level 0, at level 0, true at level 0, true above it, open, others; the reductions'
fits; the step that made the row pass.
"""
import glob, os, re, sys
from collections import defaultdict

FAM = "/cluster/arthur/baguette-results/rows2/ids"
KEYS = ["n", "steps", "rungs", "segs", "vars", "other", "f_cl", "f_mid", "f_0", "t_0", "t_mid", "open",
        "lvl_groups", "groups", "levels", "by_reason", "before", "moved", "reason_raw", "reduced", "red_fals",
        "red_nonfals", "after"]
ARRS = ["spread", "len", "fit"]
FITS = ["weaken true@0", "root (true@0 weakened, false@0 moved)", "falsified moved per level",
        "weaken all non-falsified", "both", "a segment one term"]


def parse(path):
    d = {"calls": 0, "too_long": 0, "learned": 0}
    gu = {}
    for line in open(path, errors="replace"):
        if line.startswith("diag: pb calls="):
            m = re.search(r"calls=(\d+) learned=(\d+)", line)
            d["calls"], d["learned"] = int(m.group(1)), int(m.group(2))
            m = re.search(r"too_long:(\d+)", line)
            d["too_long"] = int(m.group(1)) if m else 0
        elif line.startswith("diag: pb-giveup "):
            f = line.split()
            tag = f[2]
            g = {}
            for kv in f[3:]:
                k, v = kv.split("=")
                g[k] = [int(x) for x in v.split(",")] if k in ARRS else int(v)
            gu[tag] = g
    return d, gu


def main():
    out, tag = sys.argv[1], sys.argv[2]
    per = "--per-instance" in sys.argv
    fam = {}
    for f in ("alldiff", "cumulative", "element"):
        p = os.path.join(FAM, f + ".ids")
        for l in open(p):
            fam.setdefault(l.strip(), []).append(f)
    for mode in ("N", "P"):
        groups = defaultdict(lambda: {"calls": 0, "too_long": 0, "learned": 0, "inst": 0,
                                      "step0": defaultdict(int), "later": defaultdict(int),
                                      "arr": {t: {a: [0] * 6 for a in ARRS} for t in ("step0", "later")}})
        rows = []
        for path in sorted(glob.glob(f"{out}/*.{tag}.{mode}.diag.err")):
            iid = os.path.basename(path)[: -len(f".{tag}.{mode}.diag.err")]
            d, gu = parse(path)
            names = ["all"] + fam.get(iid, ["other"])
            for gname in names:
                G = groups[gname]
                G["inst"] += 1
                for k in ("calls", "too_long", "learned"):
                    G[k] += d[k]
                for t in ("step0", "later"):
                    if t in gu:
                        for k in KEYS:
                            G[t][k] += gu[t][k]
                        for a in ARRS:
                            for i, v in enumerate(gu[t][a]):
                                G["arr"][t][a][i] += v
            if per and d["calls"]:
                g0, g1 = gu.get("step0", {}), gu.get("later", {})
                n = g0.get("n", 0) + g1.get("n", 0)
                rows.append((iid, d["calls"], d["too_long"], g0.get("n", 0), g1.get("n", 0),
                             (g1.get("rungs", 0) + g0.get("rungs", 0)) / max(n, 1),
                             (g1.get("segs", 0) + g0.get("segs", 0)) / max(n, 1),
                             sum(g.get(k, 0) for g in (g0, g1) for k in ("f_cl", "f_mid", "f_0")) / max(
                                 sum(g.get("rungs", 0) for g in (g0, g1)), 1)))
        print(f"\n## mode {mode} ({'without' if mode == 'N' else 'with'} proof budget)")
        for gname in ("all", "alldiff", "cumulative", "element", "other"):
            G = groups.get(gname)
            if not G or not G["calls"]:
                continue
            print(f"\n### {gname}: {G['inst']} instances, {G['calls']} analyses, {G['too_long']} given up too_long "
                  f"({G['too_long'] / G['calls']:.3f}), {G['learned']} rows learned")
            for t in ("step0", "later"):
                g = G[t]
                n = g["n"]
                if not n:
                    continue
                r = g["rungs"]
                sh = lambda k: f"{g[k] / r:.3f}"
                print(f"- {t}: {n} give-ups ({n / max(G['too_long'], 1):.3f}), mean steps {g['steps'] / n:.1f}, "
                      f"mean terms {r / n:.1f}, segments {g['segs'] / n:.1f}, variables {g['vars'] / n:.1f}")
                print(f"  terms: falsified at the conflict level {sh('f_cl')}, below it {sh('f_mid')}, at level 0 "
                      f"{sh('f_0')}; true at level 0 {sh('t_0')}, true above {sh('t_mid')}, open {sh('open')}, "
                      f"others {sh('other')}")
                print(f"  falsified (variable, polarity, level) groups {g['lvl_groups'] / n:.1f}, (variable, "
                      f"polarity) groups {g['groups'] / n:.1f}, distinct levels {g['levels'] / n:.1f}")
                a = G["arr"][t]
                print(f"  coefficient max/min: 1 {a['spread'][0]}, <10 {a['spread'][1]}, <100 {a['spread'][2]}, "
                      f">=100 {a['spread'][3]}; terms <=100 {a['len'][0]}, <=200 {a['len'][1]}, <=500 "
                      f"{a['len'][2]}, <=1000 {a['len'][3]}, more {a['len'][4]}")
                print("  at most the cap after: " + "; ".join(f"{FITS[i]} {a['fit'][i] / n:.3f}" for i in range(6)))
                if t == "later":
                    print(f"  the step that passed: row before {g['before'] / n:.1f}, after the move "
                          f"{g['moved'] / n:.1f}, reason {g['reason_raw'] / n:.1f} terms, reduced {g['reduced'] / n:.1f} "
                          f"({g['red_fals'] / n:.1f} falsified before the entry, {g['red_nonfals'] / n:.1f} not), "
                          f"after {g['after'] / n:.1f}; the reduced reason alone over the cap {g['by_reason'] / n:.3f}")
        if per:
            print("\n| instance | analyses | too_long | at the conflict row | later | mean terms | mean segments | "
                  "falsified share |")
            print("|---|---|---|---|---|---|---|---|")
            for r in sorted(rows, key=lambda r: -r[2]):
                print(f"| {r[0]} | {r[1]} | {r[2]} | {r[3]} | {r[4]} | {r[5]:.1f} | {r[6]:.1f} | {r[7]:.3f} |")


main()
