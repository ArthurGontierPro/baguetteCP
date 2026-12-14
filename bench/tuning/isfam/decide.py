#!/usr/bin/env python3
"""agent-isfam (D-0390): the five criteria of D-0390 section 5 over a solvepair.sh directory.
    decide.py DIR setS.txt setK3.txt checkdec.txt"""
import os, re, statistics, sys

d, fs, fk, fc = sys.argv[1:5]
S = [l.strip() for l in open(fs) if l.strip()]
K = [l.strip() for l in open(fk) if l.strip()]
C = set(l.strip() for l in open(fc) if l.strip())

def tm(p):
    try:
        t = open(p).read().split("\n")
        t = [x for x in t if "wall=" in x][-1]
        return {k: float(v) for k, v in re.findall(r"(\w+)=([0-9.]+)", t)}
    except Exception:
        return None

def cmp_ok(i):
    try:
        s = open(os.path.join(d, i + ".cmp")).read()
    except Exception:
        return None
    return all(x in s for x in ("stdout same", "counters same", "opb same", "pbp same"))

def verdict(i):
    p = os.path.join(d, i + ".new.vp")
    if not os.path.exists(p):
        return None
    s = open(p).read()
    m = re.search(r"^s (\S+.*)$", s, re.M)
    done = open(os.path.join(d, i + ".new.vdone")).read() if os.path.exists(os.path.join(d, i + ".new.vdone")) else ""
    w = re.search(r"wall=([0-9.]+)", done)
    return (m.group(1)[:30] if m else "NO VERDICT (" + s.strip().split("\n")[-1][:60] + ")", float(w.group(1)) if w else None)

ok = True
for name, L in (("S", S), ("K3", K)):
    rows, missing = [], []
    for i in L:
        o, n, c = tm(os.path.join(d, i + ".old.time")), tm(os.path.join(d, i + ".new.time")), cmp_ok(i)
        if o is None or n is None or c is None:
            missing.append(i)
            continue
        rows.append((i, o["wall"], n["wall"], o["rss_kb"], n["rss_kb"], c))
    so, sn = sum(r[1] for r in rows), sum(r[2] for r in rows)
    ident = all(r[5] for r in rows)
    worst = max(((r[2] / r[1], r[0]) for r in rows if r[1] >= 5), default=(0, "-"))
    med = statistics.median(r[4] / r[3] for r in rows) if rows else float("nan")
    print("%s: %d of %d finished both arms%s" % (name, len(rows), len(L), (" (missing: %s)" % " ".join(missing)) if missing else ""))
    print("  identity (stdout, counters, .opb, .pbp): %s" % ("all same" if ident else "DIFFERS: " + " ".join(r[0] for r in rows if not r[5])))
    print("  solve sum old %.1f s new %.1f s ratio %.3f; worst ratio at >= 5 s %.3f (%s); median RSS ratio %.3f" % (so, sn, sn / so if so else float("nan"), worst[0], worst[1], med))
    for r in sorted(rows, key=lambda r: -r[1]):
        v = verdict(r[0]) if r[0] in C else None
        print("  %-60s %9.2f %9.2f %6.3f  rss %7.0f %7.0f MB %s" % (r[0], r[1], r[2], r[2] / r[1], r[3] / 1024, r[4] / 1024, ("| check %s %s s" % (v[0], ("%.0f" % v[1]) if v[1] else "?")) if v else ""))
