#!/usr/bin/env python3
"""D-0382: fixed-budget table. lp_table.py DIR BASEARM ARM [ARM...]: per instance and mode, instructions and cycles a
conflict and a node of each ARM over BASEARM's, peak RSS, conflicts; geometric means over the instances listed."""
import math, os, re, sys
d, base, arms = sys.argv[1], sys.argv[2], sys.argv[3:]
def perf(p):
    v = {}
    for l in open(p):
        f = l.strip().split(",")
        if len(f) > 2 and f[0].replace(".", "").isdigit():
            v[f[2].split(":")[0]] = float(f[0])
    return v
def stats(p):
    s = open(p).read()
    c = int(re.search(r"^stats: conflicts\s+(\d+)", s, re.M).group(1))
    n = int(re.search(r"^stats: nodes\s+(\d+)", s, re.M).group(1))
    return c, n
def load(inst, arm, m):
    o = f"{d}/{inst}.{arm}.{m}.stat"
    if not os.path.exists(o + ".done"):
        return None
    p = perf(o + ".perf"); c, n = stats(o + ".err")
    t = open(o + ".time").read().split()
    return dict(ins=p["instructions"], cyc=p["cycles"], conf=c, nodes=n, rss=int(t[2]), wall=float(t[1]))
insts = sorted({f.split(".K.")[0] if ".K." in f else None for f in os.listdir(d) if f.endswith(".stat.done")} - {None})
insts = sorted({re.sub(r"\.(%s)\.[NP]\.stat\.done$" % "|".join([base] + arms), "", f) for f in os.listdir(d) if f.endswith(".stat.done")})
for m in "NP":
    print(f"mode {m}: ratio over {base} (instructions a conflict, cycles a conflict, cycles a node), peak RSS ratio, conflicts")
    gm = {a: [[], [], []] for a in arms}
    for inst in insts:
        b = load(inst, base, m)
        if not b: continue
        row = [f"{inst[:44]:44s} {base} conf {b['conf']:6d} cyc/conf {b['cyc']/b['conf']/1e6:7.2f}M"]
        for a in arms:
            r = load(inst, a, m)
            if not r: continue
            ic = (r['ins']/r['conf'])/(b['ins']/b['conf']); cc = (r['cyc']/r['conf'])/(b['cyc']/b['conf']); cn = (r['cyc']/r['nodes'])/(b['cyc']/b['nodes'])
            gm[a][0].append(ic); gm[a][1].append(cc); gm[a][2].append(cn)
            row.append(f"| {a} {ic:5.2f} {cc:5.2f} {cn:5.2f} rss {r['rss']/b['rss']:4.2f} conf {r['conf']:6d}")
        print(" ".join(row))
    for a in arms:
        g = [math.exp(sum(map(math.log, x))/len(x)) if x else float('nan') for x in gm[a]]
        print(f"  geomean {a}: ins/conf {g[0]:.3f} cyc/conf {g[1]:.3f} cyc/node {g[2]:.3f} over {len(gm[a][0])}")
