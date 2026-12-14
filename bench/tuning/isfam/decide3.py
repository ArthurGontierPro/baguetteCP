#!/usr/bin/env python3
"""agent-isfam (D-0390 section 6d): the criteria over a solveinstr.sh directory, on instructions:u.
    decide3.py DIR setS.txt setK5.txt checkfile"""
import os, re, statistics, sys

d, fs, fk, fc = sys.argv[1:5]
S = [l.strip() for l in open(fs) if l.strip()]
K = [l.strip() for l in open(fk) if l.strip()]
C = set(l.strip() for l in open(fc) if l.strip())

def num(p, key):
    try:
        t = [x for x in open(p).read().split("\n") if key in x]
        return t
    except Exception:
        return None

def instr(p):
    t = num(p, "instructions")
    if not t:
        return None
    v = t[-1].split(",")[0]
    return float(v) if v.replace(".", "").isdigit() else None

def tm(p):
    t = num(p, "wall=")
    return {k: float(v) for k, v in re.findall(r"(\w+)=([0-9.]+)", t[-1])} if t else None

for name, L in (("S", S), ("K5", K)):
    rows, missing = [], []
    for i in L:
        b = os.path.join(d, i)
        io, inn, to, tn = instr(b + ".old.perf"), instr(b + ".new.perf"), tm(b + ".old.time"), tm(b + ".new.time")
        if None in (io, inn, to, tn) or not os.path.exists(b + ".end"):
            missing.append(i)
            continue
        c = open(b + ".cmp").read().strip()
        v = ""
        if i in C and os.path.exists(b + ".new.vp"):
            m = re.search(r"^s (.*)$", open(b + ".new.vp").read(), re.M)
            w = re.search(r"wall=([0-9.]+)", open(b + ".new.vdone").read()) if os.path.exists(b + ".new.vdone") else None
            v = "| check %s %s s" % (m.group(1)[:26] if m else "NO VERDICT", ("%.0f" % float(w.group(1))) if w else "?")
        rows.append((i, io, inn, to["wall"], tn["wall"], to["rss_kb"], tn["rss_kb"], c, v))
    print("%s: %d of %d finished%s" % (name, len(rows), len(L), (" (missing: %s)" % " ".join(missing)) if missing else ""))
    print("  identity: %s" % ("all same" if all(r[7] == "same" for r in rows) else "DIFFERS: %s" % [(r[0], r[7]) for r in rows if r[7] != "same"]))
    si, sn = sum(r[1] for r in rows), sum(r[2] for r in rows)
    worst = max(((r[2] / r[1], r[0]) for r in rows if r[3] >= 5), default=(0, "-"))
    print("  instructions sum new/old %.4f; worst at >= 5 s old wall %.4f (%s); wall sum new/old %.3f; median RSS ratio %.3f"
          % (sn / si, worst[0], worst[1], sum(r[4] for r in rows) / sum(r[3] for r in rows), statistics.median(r[6] / r[5] for r in rows)))
    for r in sorted(rows, key=lambda r: -r[3]):
        print("  %-62s instr %.4f  wall %8.2f %8.2f  rss %6.0f %6.0f MB %s" % (r[0], r[2] / r[1], r[3], r[4], r[5] / 1024, r[6] / 1024, r[8]))
