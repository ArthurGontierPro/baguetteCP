#!/usr/bin/env python3
"""D-0383: paired runs NAME.{A,B} (kc_units.py with two binaries) -> per instance, arm and mode the geometric mean over
repetitions of B/A for instructions, cycles and cache misses (a run's count over its conflicts are equal when the runs are
identical), the identity (stdout, stderr without the clock fields, exit, proof md5), and the geometric mean over instances.
   kc_pairs.py DIR [-v] [--arm K] [--set FILE-of-instances]"""
import math, os, re, sys, collections
D = sys.argv[1]; V = "-v" in sys.argv
def perf(p):
    r = {}
    try:
        for l in open(p):
            f = l.strip().split(",")
            if len(f) > 3 and f[0].strip().isdigit():
                r[f[2].split(":")[0]] = int(f[0])
    except FileNotFoundError:
        pass
    return r
def rd(p, filt=False):
    try:
        s = open(p, errors="replace").read()
    except FileNotFoundError:
        return None
    if filt:
        s = re.sub(r"cpu=\S+ wall=\S+", "", s)
        s = re.sub(r"(?m)^stats: (time|wall|cpu|elapsed)[^\n]*\n", "", s)
    return s
def conf(p):
    m = re.search(r"^stats: conflicts\s+(\d+)", rd(p) or "", re.M)
    return int(m.group(1)) if m else None
g = collections.defaultdict(list)   # (inst, arm, mode) -> list of (i, c, m) ratios
bad = []
for f in sorted(os.listdir(D)):
    m = re.match(r"(.*)\.(K|T1)\.([NP])\.stat(\.r\d+)?\.A\.done$", f)
    if not m: continue
    inst, arm, mode, r = m.group(1), m.group(2), m.group(3), m.group(4) or ""
    a = os.path.join(D, f"{inst}.{arm}.{mode}.stat{r}.A"); b = a[:-1] + "B"
    if not os.path.exists(b + ".done"): continue
    pa, pb = perf(a + ".perf"), perf(b + ".perf")
    if "cycles" not in pa or "cycles" not in pb:
        bad.append((inst, arm, mode, r, "missing perf")); continue
    same = rd(a + ".out") == rd(b + ".out") and rd(a + ".err", True) == rd(b + ".err", True) \
        and rd(a + ".exit") == rd(b + ".exit") and rd(a + ".md5") == rd(b + ".md5")
    if not same: bad.append((inst, arm, mode, r, "DIFFERENT"))
    g[(inst, arm, mode)].append((pb["instructions"] / pa["instructions"], pb["cycles"] / pa["cycles"],
                                 pb.get("cache-misses", 1) / max(1, pa.get("cache-misses", 1)),
                                 pa["cycles"] / max(1, conf(a + ".err") or 1)))
gm = lambda xs: math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")
for arm in ("K", "T1"):
    for mode in ("N", "P"):
        ks = [k for k in g if k[1] == arm and k[2] == mode]
        if not ks: continue
        if V:
            for k in sorted(ks):
                v = g[k]
                print("  %s %s %-50s instr %.4f cycles %.4f (%s) misses %.3f  A cyc/conf %.0f" % (
                    arm, mode, k[0][:50], gm([x[0] for x in v]), gm([x[1] for x in v]),
                    " ".join("%.3f" % x[1] for x in v), gm([x[2] for x in v]), gm([x[3] for x in v])))
        print("arm %s mode %s: %d instances, B/A instructions %.4f, cycles %.4f, cache-misses %.4f" % (
            arm, mode, len(ks), gm([gm([x[0] for x in g[k]]) for k in ks]), gm([gm([x[1] for x in g[k]]) for k in ks]),
            gm([gm([x[2] for x in g[k]]) for k in ks])))
for x in bad: print("   ", x)
print("IDENTITY", "OK" if not bad else "FAILED (%d)" % len(bad))
