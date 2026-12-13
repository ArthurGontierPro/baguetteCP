#!/usr/bin/env python3
"""D-0383: T1's price against K on one binary (side A or B of paired runs): cycles a conflict and a node, geometric mean
over repetitions, per instance and mode.  kc_price.py DIR SIDE"""
import math, os, re, sys, collections
D, S = sys.argv[1], sys.argv[2]
def perf(p):
    r = {}
    for l in open(p):
        f = l.strip().split(",")
        if len(f) > 3 and f[0].strip().isdigit(): r[f[2].split(":")[0]] = int(f[0])
    return r
def stat(p, k):
    m = re.search(r"^stats: %s\s+(\d+)" % k, open(p).read(), re.M); return int(m.group(1)) if m else None
v = collections.defaultdict(list)
for f in os.listdir(D):
    m = re.match(r"(.*)\.(K|T1)\.([NP])\.stat(\.r\d+)?\.%s\.done$" % S, f)
    if not m: continue
    b = os.path.join(D, f[:-5]); c = perf(b + ".perf")["cycles"]
    v[(m.group(1), m.group(3), m.group(2))].append((c / stat(b + ".err", "conflicts"), c / stat(b + ".err", "nodes")))
gm = lambda xs: math.exp(sum(map(math.log, xs)) / len(xs))
for mode in ("N", "P"):
    rc, rn = [], []
    for inst in sorted({k[0] for k in v if k[1] == mode}):
        k, t = v.get((inst, mode, "K")), v.get((inst, mode, "T1"))
        if not k or not t: continue
        a = gm([x[0] for x in t]) / gm([x[0] for x in k]); b = gm([x[1] for x in t]) / gm([x[1] for x in k])
        rc.append(a); rn.append(b)
        print("%s %-48s T1/K cycles a conflict %.3f, a node %.3f" % (mode, inst[:48], a, b))
    if rc: print("mode %s: %d instances, geomean T1/K cycles a conflict %.3f, a node %.3f" % (mode, len(rc), gm(rc), gm(rn)))
