#!/usr/bin/env python3
"""D-0358 (agent-pbqr): pbcost4_rule.py's time where both finish (the geometric mean of t_x / t_l over the 16 cross
pairs of four seeds a side and every instance both complete, times floored at 0.05 s, 95 % bootstrap over instances,
seed 348) on runs of pbqr_runner.sh named DIR/<inst>.<arm><seed><mode>, plus the completions per draw and the
conflicts and price terms of section 1's split.   pbqr_s1.py DIR IDS FZN_DIR MODE XARM LARM [XARM2 ...]"""
import math, os, random, re, sys
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import analyse as an  # noqa: E402
D, ids, F, M, L = sys.argv[1], [l.strip() for l in open(sys.argv[2]) if l.strip()], sys.argv[3], sys.argv[4], sys.argv[6]
XS = [sys.argv[5]] + sys.argv[7:]
def rd(p):
    try: return open(p).read()
    except OSError: return ""
def load(i, a, s):
    o = os.path.join(D, "%s.%s%d%s" % (i, a, s, M))
    if not os.path.exists(o + ".done"): return None
    out = rd(o + ".out").splitlines(); sense = an.sense_of(os.path.join(F, i + ".baguette.fzn"))[0]
    unsat = "=====UNSATISFIABLE=====" in out; done = "==========" in out; sol = "----------" in out
    comp = unsat or (done if sense in ("min", "max") else sol)
    if M == "P" and comp: comp = "s VERIFIED" in rd(o + ".veripb")
    t = re.search(r"TIME (\S+)", rd(o + ".time")); I = re.search(r"^(\d+),,instructions", rd(o + ".perf"), re.M)
    c = re.search(r"stats: conflicts\s+(\d+)", rd(o + ".err"))
    return dict(comp=comp, t=float(t.group(1)) if t else None, I=int(I.group(1)) if I else None, c=int(c.group(1)) if c else 0)
for X in XS:
    per = {}; parts = []
    for xs in range(4):
        for ls in range(4):
            for i in ids:
                p, q = load(i, L, ls), load(i, X, xs)
                if not p or not q or not (p["comp"] and q["comp"] and p["t"] and q["t"]): continue
                r = math.log(max(q["t"], 0.05) / max(p["t"], 0.05)); per.setdefault(i, []).append(r)
                if p["I"] and q["I"]:
                    cl, cx = max(p["c"], 1), max(q["c"], 1)
                    parts.append((math.log(cx / cl), math.log((q["I"] / cx) / (p["I"] / cl))))
    keys = sorted(per); allr = [v for k in keys for v in per[k]]
    g = math.exp(sum(allr) / len(allr)); rnd = random.Random(348); bs = []
    for _ in range(2000):
        s = n = 0
        for _k in keys:
            v = per[keys[rnd.randrange(len(keys))]]; s += sum(v); n += len(v)
        bs.append(math.exp(s / n))
    bs.sort()
    comp = lambda a: [sum(1 for i in ids if (lambda r: r and r["comp"])(load(i, a, s))) for s in range(4)]
    print("%s vs %s (%s): time_bar %.3f [%.3f, %.3f] over %d ratios, %d instances; conflicts %.3f, price %.3f; complete %s vs %s" % (
        X, L, "with proof" if M == "P" else "without proof", g, bs[49], bs[1949], len(allr), len(keys),
        math.exp(sum(a for a, b in parts) / len(parts)), math.exp(sum(b for a, b in parts) / len(parts)), comp(X), comp(L)))
    worst = sorted(keys, key=lambda k: -sum(per[k]))[:8]
    print("   carrying the most: " + ", ".join("%s %.2f" % (k[5:35], math.exp(sum(per[k]) / len(per[k]))) for k in worst))
