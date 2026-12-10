#!/usr/bin/env python3
"""D-0344 (agent-pbcost2): where the single PB analysis's price of a conflict remains, BY FAMILY. Without proof, per
instance with 50 conflicts or more in both arms: instructions a conflict of P over L (job.sh's .perf over the
cdcl-stats conflicts), and the share of P's learned rows that say more than a clause (the `pb-rows:` line). Per family:
the instances, the geometric mean of the ratio, the median share, and the complete answers of L and P.
    pbcost2_family.py ALL.ids FAMILIES.tsv OUT_DIR [P L]"""
import sys, re, math, statistics
from collections import defaultdict
ids = [l.strip() for l in open(sys.argv[1]) if l.strip()]
fam = dict(l.rstrip("\n").split("\t")[:2] for l in open(sys.argv[2]) if "\t" in l)
out = sys.argv[3]; P = sys.argv[4] if len(sys.argv) > 4 else "P"; L = sys.argv[5] if len(sys.argv) > 5 else "L"
def rd(p):
    try: return open(p, errors="replace").read()
    except OSError: return ""
def ins(i, a):
    m = re.search(r"^(\d+),", rd("%s/%s.%sN.perf" % (out, i, a)), re.M)
    return int(m.group(1)) if m else None
def conf(i, a):
    m = re.search(r"cdcl-stats:.*? conflicts=(\d+)", rd("%s/%s.%sN.counters" % (out, i, a)))
    return int(m.group(1)) if m else None
def share(i):
    m = re.search(r"pb-rows: learned=(\d+) richer=(\d+)", rd("%s/%s.%sN.stderr" % (out, i, P)))
    return (int(m.group(2)) / int(m.group(1))) if m and int(m.group(1)) > 0 else None
def done(i, a):
    s = rd("%s/%s.%sN.stdout" % (out, i, a))
    return "==========" in s or "=====UNSATISFIABLE=====" in s
by = defaultdict(list); allr = []
for i in ids:
    f = fam.get(i, i.split("_")[1] if "_" in i else i)
    ip, il, cp, cl = ins(i, P), ins(i, L), conf(i, P), conf(i, L)
    r = (ip / cp) / (il / cl) if ip and il and cp and cl and cp >= 50 and cl >= 50 else None
    by[f].append((i, r, share(i), done(i, L), done(i, P)))
    if r: allr.append(r)
print("%-28s %4s %4s %8s %7s %4s %4s" % ("family", "n", "nr", "ratio", "richer", "L", "P"))
rows = []
for f, v in by.items():
    rs = [r for _, r, _, _, _ in v if r]; sh = [s for _, _, s, _, _ in v if s is not None]
    g = math.exp(sum(map(math.log, rs)) / len(rs)) if rs else float("nan")
    rows.append((g if rs else 0, f, len(v), len(rs), g, statistics.median(sh) if sh else float("nan"),
                 sum(1 for x in v if x[3]), sum(1 for x in v if x[4])))
for _, f, n, nr, g, s, cl, cp in sorted(rows, reverse=True):
    print("%-28s %4d %4d %8.2f %7.2f %4d %4d" % (f[:28], n, nr, g, s, cl, cp))
g = math.exp(sum(map(math.log, allr)) / len(allr))
print("all: %d instances with 50 conflicts or more in both, geometric mean %.2f" % (len(allr), g))
# By the share of P's rows that say more than a clause (D-0338's three classes): instances, the geometric mean of the
# ratio, and the complete answers of L and P (without proof).
print("by share of richer rows:")
cls = [("nearly all clauses (< 0.1)", 0, 0.1), ("mostly clauses (0.1 to 0.5)", 0.1, 0.5), ("mostly richer (>= 0.5)", 0.5, 1.01)]
for name, lo, hi in cls:
    v = [x for f in by.values() for x in f if x[2] is not None and lo <= x[2] < hi]
    rs = [x[1] for x in v if x[1]]
    g = math.exp(sum(map(math.log, rs)) / len(rs)) if rs else float("nan")
    print("  %-30s n=%3d ratio %.2f (n=%d)  L %d  P %d" % (name, len(v), g, len(rs), sum(1 for x in v if x[3]), sum(1 for x in v if x[4])))
