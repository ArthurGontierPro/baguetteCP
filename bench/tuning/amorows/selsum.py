#!/usr/bin/env python3
"""D-0385 (agent-amorows): selsum.py SELDIR SIZES: the table of selmeasure.sh's pairs, A (default `auto`) and B (`amo`)
at the same node budget with proof. Per instance: the largest pairwise table (D-0272's tables_size.py, SIZES), the solve
wall of each side and B/A, the check of each side and B/A, the proof size of each side, solve+check B/A, nodes and
stdout equal, the verdicts. Then the geometric means over the pairs where both sides are VERIFIED."""
import glob, math, os, re, sys

d, sizes_p = sys.argv[1], sys.argv[2]
size = {}
for l in open(sizes_p):
    f = l.split()
    if len(f) >= 3: size[f[0]] = int(f[2])
def kv(p):
    try: s = open(p).read()
    except OSError: return None
    r = dict(re.findall(r"(\w+)=(\S+)", s)); r["_"] = s.strip(); return r
def wall(s):
    p = [float(x) for x in s.split(":")]; t = 0
    for x in p: t = t * 60 + x
    return t
rows, gm = [], {"solve": [], "check": [], "tot": [], "pbp": []}
for a in sorted(glob.glob(os.path.join(d, "*.A.sum"))):
    i = os.path.basename(a)[:-6]
    A, B = kv(a), kv(os.path.join(d, i + ".B.sum"))
    CA, CB = kv(os.path.join(d, i + ".A.chk")), kv(os.path.join(d, i + ".B.chk"))
    if not (A and B): continue
    sa, sb = wall(A["wall"]), wall(B["wall"])
    va = "V" if CA and "VERIFIED" in CA["_"] else ("-" if not CA else ("T" if CA.get("vrc") == "124" else "x" + CA.get("vrc", "?")))
    vb = "V" if CB and "VERIFIED" in CB["_"] else ("-" if not CB else ("T" if CB.get("vrc") == "124" else "x" + CB.get("vrc", "?")))
    ca = float(CA["secs"]) if CA else float("nan"); cb = float(CB["secs"]) if CB else float("nan")
    same = "=" if (A["nodes"] == B["nodes"] and A["md5_out"] == B["md5_out"]) else ("N!" if A["nodes"] != B["nodes"] else "O!")
    pa, pb = int(A["pbp_bytes"]) / 1e9, int(B["pbp_bytes"]) / 1e9
    r = dict(i=i, size=size.get(i, -1), sa=sa, sb=sb, ca=ca, cb=cb, pa=pa, pb=pb, va=va, vb=vb, same=same,
             nodes=A["nodes"], rca=A["rc"], rcb=B["rc"])
    rows.append(r)
    if va == "V" and vb == "V" and sa > 0 and ca > 0:
        gm["solve"].append(sb / sa); gm["check"].append(cb / ca); gm["tot"].append((sb + cb) / (sa + ca))
        if pa > 0: gm["pbp"].append(pb / pa)
print("%-66s %10s %7s %6s %6s %5s | %6s %6s %5s | %6s %6s | %5s %4s %s" % (
    "instance", "table", "nodes", "sA", "sB", "B/A", "cA", "cB", "B/A", "GB A", "GB B", "tot", "same", "verdicts"))
for r in sorted(rows, key=lambda r: r["size"]):
    f = lambda x, y: "%5.2f" % (y / x) if x and x == x and y == y and x > 0 else "  -  "
    print("%-66s %10d %7s %6.1f %6.1f %5s | %6.1f %6.1f %5s | %6.2f %6.2f | %5s %4s %s/%s rc %s/%s" % (
        r["i"][:66], r["size"], r["nodes"], r["sa"], r["sb"], f(r["sa"], r["sb"]), r["ca"], r["cb"], f(r["ca"], r["cb"]),
        r["pa"], r["pb"], f(r["sa"] + r["ca"], r["sb"] + r["cb"]), r["same"], r["va"], r["vb"], r["rca"], r["rcb"]))
g = lambda v: math.exp(sum(map(math.log, v)) / len(v)) if v else float("nan")
print("\n%d pairs; both VERIFIED %d: geometric means B/A solve %.3f, check %.3f, solve+check %.3f, proof bytes %.3f" % (
    len(rows), len(gm["solve"]), g(gm["solve"]), g(gm["check"]), g(gm["tot"]), g(gm["pbp"])))
print("check slower than 1.10 under B: %s" % ", ".join("%s %.2f" % (r["i"], r["cb"] / r["ca"]) for r in rows
      if r["va"] == "V" and r["vb"] == "V" and r["ca"] > 1 and r["cb"] / r["ca"] > 1.10))
print("solve+check slower than 1.10 under B: %s" % ", ".join("%s %.2f" % (r["i"], (r["sb"] + r["cb"]) / (r["sa"] + r["ca"]))
      for r in rows if r["va"] == "V" and r["vb"] == "V" and (r["sb"] + r["cb"]) / (r["sa"] + r["ca"]) > 1.10))
