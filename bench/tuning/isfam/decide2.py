#!/usr/bin/env python3
"""agent-isfam (D-0390 section 6b): criteria 1, 4 and 5 over a solverep.sh directory (K4: the median of
REPS alternating walls per arm), and criterion 2's checks.
    decide2.py DIR setK4.txt REPS"""
import os, re, statistics, sys

d, fk, reps = sys.argv[1], sys.argv[2], int(sys.argv[3])
K = [l.strip() for l in open(fk) if l.strip()]

def tm(p):
    try:
        t = [x for x in open(p).read().split("\n") if "wall=" in x][-1]
        return {k: float(v) for k, v in re.findall(r"(\w+)=([0-9.]+)", t)}
    except Exception:
        return None

rows, missing, bad = [], [], []
for i in K:
    o = [tm(os.path.join(d, "%s.old%d.time" % (i, k))) for k in range(1, reps + 1)]
    n = [tm(os.path.join(d, "%s.new%d.time" % (i, k))) for k in range(1, reps + 1)]
    if any(x is None for x in o + n) or not os.path.exists(os.path.join(d, i + ".end")):
        missing.append(i)
        continue
    c = open(os.path.join(d, i + ".cmp")).read().split("\n")
    diff = [x for x in c if x.strip() and not x.endswith(" same")]
    if diff:
        bad.append((i, diff))
    v = ""
    vp = os.path.join(d, i + ".new1.vp")
    if os.path.exists(vp):
        m = re.search(r"^s (.*)$", open(vp).read(), re.M)
        w = re.search(r"wall=([0-9.]+)", open(os.path.join(d, i + ".new1.vdone")).read()) if os.path.exists(os.path.join(d, i + ".new1.vdone")) else None
        v = "%s %s s" % (m.group(1)[:28] if m else "NO VERDICT", ("%.0f" % float(w.group(1))) if w else "?")
    mo, mn = statistics.median(x["wall"] for x in o), statistics.median(x["wall"] for x in n)
    rows.append((i, mo, mn, o[0]["rss_kb"], n[0]["rss_kb"], [x["wall"] for x in o], [x["wall"] for x in n], v))

so, sn = sum(r[1] for r in rows), sum(r[2] for r in rows)
worst = max(((r[2] / r[1], r[0]) for r in rows if r[1] >= 5), default=(0, "-"))
print("K4: %d of %d finished all %d x 2 runs%s" % (len(rows), len(K), reps, (" (missing: %s)" % " ".join(missing)) if missing else ""))
print("  identity on every run: %s" % ("all same" if not bad else "DIFFERS: %s" % bad))
print("  sum of medians old %.1f s new %.1f s ratio %.3f; worst median ratio at >= 5 s %.3f (%s); median RSS ratio %.3f"
      % (so, sn, sn / so if so else float("nan"), worst[0], worst[1],
         statistics.median(r[4] / r[3] for r in rows) if rows else float("nan")))
for r in sorted(rows, key=lambda r: -r[1]):
    print("  %-58s %8.2f %8.2f %6.3f old %s new %s | %s" % (r[0], r[1], r[2], r[2] / r[1],
          "/".join("%.1f" % x for x in r[5]), "/".join("%.1f" % x for x in r[6]), r[7]))
