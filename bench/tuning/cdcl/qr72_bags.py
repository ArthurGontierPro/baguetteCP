#!/usr/bin/env python3
"""D-0363 (agent-qr72): the qr72 bags table from pbqr_runner.sh outputs named DIR/<bag>.<arm>.s<seed><mode> (seed 0 for
   unset): per bag, mode and arm, the time to the answer of each seed (`-` none in the limit), how many answered, the
   checker's verdicts with proof, and the conflicts a second of the runs that answered.   qr72_bags.py DIR"""
import sys, os, re, glob, collections
D = sys.argv[1]
def rd(p):
    try: return open(p).read()
    except OSError: return ""
cells = collections.defaultdict(dict)
for o in glob.glob(os.path.join(D, "*.exit")):
    n = os.path.basename(o)[:-5]
    m = re.match(r"(\w+)\.(\w+)\.s(\d)([NP])$", n)
    if not m: continue
    bag, arm, seed, mode = m.groups()
    base = o[:-5]
    out = rd(base + ".out"); t = rd(base + ".time").split()
    ans = bool(re.search(r"^(=====UNSATISFIABLE=====|==========|----------)$", out, re.M))
    c = re.search(r"stats: conflicts\s+(\d+)", rd(base + ".err"))
    v = rd(base + ".veripb")
    ver = "REJ" if re.search(r"Checking error|Verification error", v) else ("ok" if "VERIFIED" in v else ("" if mode == "N" or not ans else "?"))
    cells[(bag, mode, arm)][int(seed)] = (float(t[1]) if len(t) > 2 else None, ans, int(c.group(1)) if c else 0, ver)
for key in sorted(cells):
    bag, mode, arm = key; r = cells[key]
    times = ", ".join(("%.0f" % r[s][0]) if s in r and r[s][1] else "-" for s in range(4))
    n = sum(1 for s in r if r[s][1]); vs = "".join(r[s][3][:1] for s in sorted(r) if r[s][3])
    cps = [r[s][2] / r[s][0] for s in r if r[s][1] and r[s][0]]
    print("%-4s %s %-4s %-22s (%d of 4) %s  %s" % (bag, mode, arm, times, n, ("checker " + vs) if vs else "",
          ("%.0f conflicts/s" % (sum(cps) / len(cps))) if cps else ""))
