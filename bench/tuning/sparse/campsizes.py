#!/usr/bin/env python3
"""agent-sparse (D-0392), reported beside: per set, over the with-proof runs of campaign `sparse`, the instances whose
every draw of both sides was VERIFIED: the sum of the check times (VTIME) and of the solve times, the median .pbp size
ratio and the peak checker RSS, on side over off side.
    campsizes.py IDS OUT"""
import os, re, statistics, sys

ids = [l.split()[0] for l in open(sys.argv[1]) if l.strip()]
out = sys.argv[2]
XS, LS = ["E", "ES1", "ES2", "ES3"], ["L", "S1", "S2", "S3"]


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def run(i, a):
    n = os.path.join(out, "%s.%sP" % (i, a))
    v = rd(n + ".veripb"); vt = re.search(r"VTIME (\S+) (\S+)", rd(n + ".vtime")); t = re.search(r"TIME (\S+)", rd(n + ".time"))
    sz = rd(n + ".pbpsize").strip()
    return dict(ok="s VERIFIED" in v, vt=float(vt.group(1)) if vt else None, vrss=int(vt.group(2)) if vt else None,
                t=float(t.group(1)) if t else None, size=int(sz) if sz else None)


cx = cl = sx = sl = 0.0; ratios = []; rss_x = []; rss_l = []; n = 0
for i in ids:
    rx = [run(i, a) for a in XS]; rl = [run(i, a) for a in LS]
    if not all(r["ok"] for r in rx + rl):
        continue
    n += 1
    cx += sum(r["vt"] for r in rx); cl += sum(r["vt"] for r in rl)
    sx += sum(r["t"] for r in rx); sl += sum(r["t"] for r in rl)
    ratios.append(statistics.median(r["size"] for r in rx) / max(1, statistics.median(r["size"] for r in rl)))
    rss_x.append(max(r["vrss"] for r in rx)); rss_l.append(max(r["vrss"] for r in rl))
if n:
    print("%d instances verified in all 8 draws: check time on/off %.0f / %.0f s (%.3f), solve time %.0f / %.0f s (%.3f), "
          "median proof size ratio %.3f (range %.3f to %.3f), median peak checker RSS %.0f / %.0f MB" % (
              n, cx, cl, cx / cl, sx, sl, sx / sl, statistics.median(ratios), min(ratios), max(ratios),
              statistics.median(rss_x) / 1024, statistics.median(rss_l) / 1024))
else:
    print("no instance verified in all 8 draws")
