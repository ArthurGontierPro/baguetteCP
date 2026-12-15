#!/usr/bin/env python3
"""agent-hints (D-0397): D-0397 section 4's rule over pair.sh's directory.
  decide.py DIR setS.txt setK.txt setK2.txt [--md]
Per instance: same stdout, nodes and conflicts (stats lines), each arm's verdict (the checker's last line), check wall
(.vdone), solve wall and peak RSS (/usr/bin/time), proof bytes (.size). Then the five criteria per set."""
import os, re, sys, statistics

D = sys.argv[1]
sets = [("S", sys.argv[2]), ("K", sys.argv[3]), ("K2", sys.argv[4])]
md = "--md" in sys.argv
CAP = 3600.0


def rd(p):
    try:
        with open(p, errors="replace") as f:
            return f.read()
    except OSError:
        return None


def arm(i, a):
    L = os.path.join(D, f"{i}.{a}")
    r = {}
    err = rd(L + ".err") or ""
    m = re.search(r"^stats: nodes\s+(\d+)", err, re.M)
    r["nodes"] = int(m.group(1)) if m else None
    m = re.search(r"^stats: conflicts\s+(\d+)", err, re.M)
    r["confl"] = int(m.group(1)) if m else None
    t = rd(L + ".time") or ""
    m = re.search(r"wall=([\d.]+)", t)
    r["solve"] = float(m.group(1)) if m else None
    m = re.search(r"rss_kb=(\d+)", t)
    r["rss"] = int(m.group(1)) if m else None
    vd = rd(L + ".vdone") or ""
    m = re.search(r"wall=([\d.]+)", vd)
    r["check"] = float(m.group(1)) if m else None
    vp = (rd(L + ".vp") or "").strip().splitlines()
    last = vp[-1] if vp else ""
    if "VERIFIED" in last:
        r["verdict"] = "VERIFIED"
    elif re.search(r"rc=124|rc=137", vd):
        r["verdict"] = "TIMEOUT-CHECK"
    elif "Checking error" in "\n".join(vp) or "Verification error" in "\n".join(vp):
        r["verdict"] = "REFUSED"
    elif vd:
        r["verdict"] = "CHECK-OTHER(" + (last[:40]) + ")"
    else:
        r["verdict"] = "PENDING"
    s = rd(L + ".size")
    r["size"] = int(s) if s and s.strip().isdigit() else None
    r["rc"] = (rd(L + ".solved") or "").strip()
    return r


for name, path in sets:
    ids = [l.split()[0] for l in open(path) if l.strip()]
    rows = []
    for i in ids:
        o, n = arm(i, "old"), arm(i, "new")
        same = (rd(os.path.join(D, i + ".stdout")) or "").strip()
        rows.append((i, o, n, same))
    done = [r for r in rows if r[1]["verdict"] != "PENDING" and r[2]["verdict"] != "PENDING"]
    print(f"== {name}: {len(rows)} instances, {len(done)} judged")
    c1 = [r[0] for r in done if not (r[3] == "same" and r[1]["nodes"] == r[2]["nodes"] and r[1]["confl"] == r[2]["confl"])]
    print(f"  1. same stdout, nodes and conflicts: {len(done) - len(c1)} of {len(done)}; differing: {c1}")
    c2 = [r[0] for r in done if r[2]["verdict"] not in ("VERIFIED", "TIMEOUT-CHECK")]
    print(f"  2. new-arm verdicts other than VERIFIED or the check limit: {c2}")
    ver = lambda a: a["verdict"] == "VERIFIED" and a["check"] is not None and a["check"] <= CAP
    vo = [r[0] for r in done if ver(r[1])]
    vn = [r[0] for r in done if ver(r[2])]
    print(f"  verified within 3600 s: main {len(vo)}, new {len(vn)}; gained {sorted(set(vn) - set(vo))}; lost {sorted(set(vo) - set(vn))}")
    both = [r for r in done if ver(r[1]) and ver(r[2])]
    so = sum(r[1]["check"] for r in both)
    sn = sum(r[2]["check"] for r in both)
    if both:
        print(f"  check time where both verify: {sn:.0f} s / {so:.0f} s = {sn / so:.3f} ({len(both)} answers)")
    sol = [r for r in done if r[1]["solve"] and r[2]["solve"]]
    if sol:
        a = sum(r[1]["solve"] for r in sol)
        b = sum(r[2]["solve"] for r in sol)
        rss = [r[2]["rss"] / r[1]["rss"] for r in sol if r[1]["rss"] and r[2]["rss"]]
        print(f"  5. solve {b:.0f} s / {a:.0f} s = {b / a:.3f}; median peak RSS ratio {statistics.median(rss):.3f}")
    sz = [r for r in done if r[1]["size"] and r[2]["size"]]
    if sz:
        print(f"  proof bytes new/old {sum(r[2]['size'] for r in sz) / sum(r[1]['size'] for r in sz):.3f}")
    for i, o, n, same in rows:
        f = lambda a: f"{a['verdict']} {a['check']:.0f}s" if a["check"] is not None else a["verdict"]
        sz = lambda a: f"{a['size'] / 1e9:.2f}GB" if a["size"] else "-"
        rs = lambda a: f"{a['rss'] / 1e6:.2f}GB" if a["rss"] else "-"
        sv = lambda a: f"{a['solve']:.0f}s" if a["solve"] else "-"
        print(f"     {i} nodes={o['nodes']}/{n['nodes']} {same} | main {sv(o)} {f(o)} {sz(o)} {rs(o)} | new {sv(n)} {f(n)} {sz(n)} {rs(n)}")
