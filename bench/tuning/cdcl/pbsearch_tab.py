#!/usr/bin/env python3
"""D-0361 (agent-pbsearch): per instance and arm, complete runs of four seeds, geometric means of time and conflicts;
over the instances the time where both finish, conflicts and price against LARM over the 16 cross pairs where both
complete.   pbsearch_tab.py DIR[:DIR...] IDS MODE LARM ARM...   (runs DIR/<inst>.<arm><seed><mode>, pbqr_runner.sh)"""
import math, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import analyse as an
D, ids, M, L = sys.argv[1], [l.strip() for l in open(sys.argv[2]) if l.strip()], sys.argv[3], sys.argv[4]
ARMS = [L] + sys.argv[5:]; F = '/scratch/arthur/cdcl/pbclause/camp/fzn'
def rd(p):
    try: return open(p).read()
    except OSError: return ""
def load(i, a, s):
    for d in D.split(":"):
        o = os.path.join(d, "%s.%s%d%s" % (i, a, s, M))
        if os.path.exists(o + ".done"): break
    else: return None
    out = rd(o + ".out").splitlines(); sense = an.sense_of(os.path.join(F, i + ".baguette.fzn"))[0]
    unsat = "=====UNSATISFIABLE=====" in out; done = "==========" in out; sol = "----------" in out
    comp = unsat or (done if sense in ("min", "max") else sol)
    if M == "P" and comp: comp = "s VERIFIED" in rd(o + ".veripb")
    t = re.search(r"TIME (\S+)", rd(o + ".time")); I = re.search(r"^(\d+),,instructions", rd(o + ".perf"), re.M)
    e = rd(o + ".err"); c = re.search(r"stats: conflicts\s+(\d+)", e)
    return dict(comp=comp, t=float(t.group(1)) if t else None, I=int(I.group(1)) if I else None, c=int(c.group(1)) if c else 0)
gm = lambda xs: math.exp(sum(math.log(max(x, 1e-9)) for x in xs) / len(xs)) if xs else float('nan')
print("%-34s" % "instance" + "".join("%17s" % a for a in ARMS))
agg = {a: ([], [], []) for a in ARMS}
for i in ids:
    line = "%-34s" % i[5:39]
    R = {a: [load(i, a, s) for s in range(4)] for a in ARMS}
    for a in ARMS:
        rs = [r for r in R[a] if r]
        cs = [r for r in rs if r["comp"]]
        line += "  %d/%d %5.1fs %6.0f" % (len(cs), len(rs), gm([max(r["t"], 0.05) for r in cs]) if cs else float('nan'), gm([max(r["c"], 1) for r in rs]) if rs else float('nan'))
        if a != L:
            for p in R[L]:
                for q in R[a]:
                    if p and q and p["comp"] and q["comp"]:
                        agg[a][0].append(math.log(max(q["t"], .05) / max(p["t"], .05)))
                        agg[a][1].append(math.log(max(q["c"], 1) / max(p["c"], 1)))
                        if p["I"] and q["I"]: agg[a][2].append(math.log((q["I"] / max(q["c"], 1)) / (p["I"] / max(p["c"], 1))))
    print(line)
NI = {a: 0 for a in ARMS}
for i in ids:
    for a in ARMS[1:]:
        if any(load(i, L, s1) and load(i, a, s2) and load(i, L, s1)["comp"] and load(i, a, s2)["comp"] for s1 in range(4) for s2 in range(4)): NI[a] += 1
print("against %s, pairs where both complete: time / conflicts (pairs)" % L)
for a in ARMS[1:]:
    t, c, pr = agg[a]
    if t: print("  %-5s time %.3f  conflicts %.3f  price %.3f  (%d pairs, %d instances)" % (a, math.exp(sum(t)/len(t)), math.exp(sum(c)/len(c)), math.exp(sum(pr)/len(pr)) if pr else float('nan'), len(t), NI[a]))
