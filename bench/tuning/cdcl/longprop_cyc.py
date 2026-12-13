#!/usr/bin/env python3
"""D-0382: compact table, one column per arm: instructions a conflict / cycles a conflict over BASE's, mode M."""
import math, os, re, sys
sys.argv.insert(1, sys.argv.pop(1))
d, m, base, arms = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
exec(open(os.path.join(os.path.dirname(__file__), "longprop_common.py")).read())
insts = sorted({re.sub(r"\.[^.]+\.[NP]\.stat\.done$", "", f) for f in os.listdir(d) if f.endswith(".stat.done")})
print(f"{'instance':40s} " + " ".join(f"{a:>13s}" for a in arms))
g = {a: [] for a in arms}; gi = {a: [] for a in arms}
for inst in insts:
    b = load(d, inst, base, m)
    if not b: continue
    row = []
    for a in arms:
        r = load(d, inst, a, m)
        if not r: row.append(f"{'-':>13s}"); continue
        ic = (r['ins']/r['conf'])/(b['ins']/b['conf']); cc = (r['cyc']/r['conf'])/(b['cyc']/b['conf'])
        g[a].append(cc); gi[a].append(ic)
        row.append(f"{ic:6.2f}/{cc:6.2f}")
    print(f"{inst[:40]:40s} " + " ".join(row))
print(f"{'geomean':40s} " + " ".join(f"{math.exp(sum(map(math.log,gi[a]))/len(gi[a])):6.3f}/{math.exp(sum(map(math.log,g[a]))/len(g[a])):6.3f}" if g[a] else f"{'-':>13s}" for a in arms))
