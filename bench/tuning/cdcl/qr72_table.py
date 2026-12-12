#!/usr/bin/env python3
"""D-0363 (agent-qr72): one line per run of qr72_cnt.sh's directory: conflicts, M instructions and M cycles a conflict,
   wall time, peak RSS; with proof the proof's lines and bytes a conflict by kind (NAME.kinds), the checker's time and
   verdict. A pair NAME.N / NAME.P gives the proof's share as the difference.   qr72_table.py DIR"""
import sys, os, re, glob
d = sys.argv[1]
def rd(p):
    try: return open(p).read()
    except OSError: return ""
rows = {}
for err in sorted(glob.glob(os.path.join(d, "*.err"))):
    n = os.path.basename(err)[:-4]
    e = rd(err)
    m = re.search(r"stats: conflicts +(\d+)", e)
    if not m: continue
    c = int(m.group(1))
    perf = rd(os.path.join(d, n + ".perf"))
    ins = re.search(r"^(\d+),,instructions", perf, re.M); cyc = re.search(r"^(\d+),,cycles", perf, re.M)
    t = rd(os.path.join(d, n + ".time")).split()
    r = dict(name=n, confl=c, ins=int(ins.group(1)) / c / 1e6 if ins else 0, cyc=int(cyc.group(1)) / c / 1e6 if cyc else 0,
             wall=float(t[1]) if len(t) > 2 else 0, rss=int(t[2]) // 1024 if len(t) > 2 else 0)
    k = rd(os.path.join(d, n + ".kinds"))
    if k:
        kinds = {}
        for line in k.splitlines():
            f = line.split()
            kinds[f[0]] = (int(f[1]), int(f[2]), int(f[3]) if len(f) > 3 and f[3] else 0)
        r["kinds"] = kinds
        v = rd(os.path.join(d, n + ".veripb")); vt = rd(os.path.join(d, n + ".vtime")).split()
        r["verdict"] = ("REJECTED" if re.search(r"Checking error|Verification error", v) else
                        "VERIFIED" if "VERIFIED" in v or "NO CONCLUSION" in v.upper() or "exit 0" in v else "?")
        r["vtime"] = float(vt[1]) if len(vt) > 2 else 0; r["vrss"] = int(vt[2]) // 1024 if len(vt) > 2 else 0
    rows[n] = r
print("%-14s %7s %7s %7s %7s %6s" % ("run", "confl", "Mins/c", "Mcyc/c", "wall", "RSS MB"))
for n, r in rows.items():
    print("%-14s %7d %7.3f %7.3f %7.1f %6d" % (n, r["confl"], r["ins"], r["cyc"], r["wall"], r["rss"]))
print()
for n, r in rows.items():
    if n.endswith(".P") and n[:-2] + ".N" in rows:
        q = rows[n[:-2] + ".N"]
        print("%-10s proof's share a conflict: %.3f M instructions, %.3f M cycles, %.1f s wall (%.0f %% of the run)" %
              (n[:-2], r["ins"] - q["ins"], r["cyc"] - q["cyc"], r["wall"] - q["wall"],
               100 * (r["wall"] - q["wall"]) / max(r["wall"], 1e-9)))
print()
for n, r in rows.items():
    if "kinds" not in r: continue
    c = r["confl"]; ks = r["kinds"]; tot = ks.get("total", (0, 0, 0))
    print("%s: checker %s in %.1f s (%d MB), %.1f s a 1 000 conflicts; proof %.0f MB, %.1f lines and %.0f bytes a conflict" %
          (n, r["verdict"], r["vtime"], r["vrss"], 1000 * r["vtime"] / c, tot[1] / 1e6, tot[0] / c, tot[1] / c))
    for kk in sorted(ks, key=lambda x: -ks[x][1]):
        if kk == "total": continue
        l, b, lit = ks[kk]
        print("   %-12s %10d lines %8.2f a conflict %9.0f bytes a conflict %s" %
              (kk, l, l / c, b / c, ("%.1f literals a line" % (lit / l)) if lit and l else ""))
