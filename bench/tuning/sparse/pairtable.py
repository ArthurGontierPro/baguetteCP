#!/usr/bin/env python3
"""agent-sparse (D-0392): one line per instance of a pair.sh directory: for each arm the nodes, conflicts, solve wall
seconds, peak RSS (MB), .pbp size (MB) and the check (seconds and verdict); then the sums over the instances both arms
finished and the medians of the ratios.
    pairtable.py DIR IDS [ARM_A ARM_B]"""
import os, re, statistics, sys

d, ids = sys.argv[1], [l.split()[0] for l in open(sys.argv[2]) if l.strip()]
A, B = (sys.argv[3], sys.argv[4]) if len(sys.argv) > 4 else ("off", "on")


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def arm(i, a):
    L = os.path.join(d, "%s.%s" % (i, a))
    err, tm, vd, vp = rd(L + ".err"), rd(L + ".time"), rd(L + ".vdone"), rd(L + ".vp")
    g = lambda k: (re.search(r"^stats: %s\s+(\d+)" % k, err, re.M) or [None, None])[1]
    w = re.search(r"wall=([\d.]+)", tm); r = re.search(r"rss_kb=(\d+)", tm)
    cw = re.search(r"wall=([\d.]+)", vd)
    v = "VERIFIED" if "s VERIFIED" in vp else ("REJECTED" if re.search("Checking error|Verification error", vp)
                                               else ("over cap" if vd and "rc=124" in vd else ("-" if not vd else "?")))
    return dict(nodes=g("nodes"), conf=g("conflicts"), wall=float(w.group(1)) if w else None,
                rss=int(r.group(1)) // 1024 if r else None, size=int(rd(L + ".size") or 0) / 1e6 if rd(L + ".size") else None,
                check=float(cw.group(1)) if cw else None, verdict=v, out=rd(L + ".out"))


rows, rs, rp, rc = [], [], [], []
print("| instance | nodes %s / %s | conflicts | solve s | RSS MB | proof MB | check s | verdicts | stdout |" % (A, B))
print("|---|---|---|---|---|---|---|---|---|")
for i in ids:
    a, b = arm(i, A), arm(i, B)
    f = lambda x, fmt: (fmt % x) if x is not None else "-"
    print("| %s | %s / %s | %s / %s | %s / %s | %s / %s | %s / %s | %s / %s | %s / %s | %s |" % (
        i, a["nodes"], b["nodes"], a["conf"], b["conf"], f(a["wall"], "%.2f"), f(b["wall"], "%.2f"),
        f(a["rss"], "%d"), f(b["rss"], "%d"), f(a["size"], "%.1f"), f(b["size"], "%.1f"),
        f(a["check"], "%.1f"), f(b["check"], "%.1f"), a["verdict"], b["verdict"],
        "same" if a["out"] == b["out"] else "differs"))
    if a["wall"] and b["wall"]:
        rs.append(b["wall"] / max(a["wall"], 0.01))
    if a["size"] and b["size"]:
        rp.append(b["size"] / a["size"])
    if a["check"] and b["check"] and a["verdict"] == b["verdict"] == "VERIFIED":
        rc.append(b["check"] / max(a["check"], 0.01))
med = lambda l: "%.3f (n=%d)" % (statistics.median(l), len(l)) if l else "-"
print("\nmedian ratio %s/%s: solve %s, proof size %s, check (both verified) %s" % (B, A, med(rs), med(rp), med(rc)))
