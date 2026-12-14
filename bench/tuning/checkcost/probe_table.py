#!/usr/bin/env python3
"""agent-checkcost (D-0387): probe2.sh's results as one row per instance and configuration.

  probe_table.py OUT [SETS...]

Per configuration: the revivals kept against the largest of any configuration on that instance, the
most dormant lines, the proof's size against the configuration `off`, the solver's peak RSS and wall
against `off`; then per set (a file of instance ids each) the medians and sums.
"""
import os
import re
import statistics
import sys


def kv(s, k):
    m = re.search(k + r"=([0-9.]+)", s)
    return float(m.group(1)) if m else None


def read(p):
    try:
        return open(p).read()
    except OSError:
        return ""


def main():
    out = sys.argv[1]
    confs = [l.split()[0] for l in open(os.path.join(out, "configs.txt")) if l.strip()]
    rows = {}
    for f in os.listdir(out):
        if not f.endswith(".done"):
            continue
        base = f[:-5]
        inst, conf = base.rsplit(".", 1)
        pool = read(os.path.join(out, base + ".pool"))
        t = read(os.path.join(out, base + ".time"))
        size = read(os.path.join(out, base + ".size")).strip()
        rows[(inst, conf)] = dict(
            revived=kv(pool, "revived") or 0, pooled=kv(pool, "pooled") or 0,
            first=kv(pool, "first") or 0, mxd=kv(pool, "max_dormant") or 0, cap=kv(pool, "cap") or 0,
            model=kv(pool, "model") or 0, size=float(size) if size else None,
            rss=kv(t, "rss_kb"), wall=kv(t, "wall"),
            counts=read(os.path.join(out, base + ".counts")))
    insts = sorted({i for i, _ in rows})
    sets = {}
    for sf in sys.argv[2:]:
        sets[os.path.basename(sf)] = [l.strip() for l in open(sf) if l.strip()]
    print("instance\tconf\trevived\tkept\tmax_dormant\tcap\tproof/off\trss/off\twall/off\tcounts=off")
    agg = {}
    for i in insts:
        best = max((rows[(i, c)]["revived"] for c in confs if (i, c) in rows), default=0) or 1
        off = rows.get((i, "off"))
        for c in confs:
            r = rows.get((i, c))
            if not r:
                continue
            kept = r["revived"] / best
            ps = r["size"] / off["size"] if off and off["size"] and r["size"] else float("nan")
            rr = r["rss"] / off["rss"] if off and off["rss"] and r["rss"] else float("nan")
            wr = r["wall"] / off["wall"] if off and off["wall"] and r["wall"] else float("nan")
            same = off is not None and r["counts"] == off["counts"]
            agg.setdefault(c, {})[i] = (kept, ps, rr, wr, r["mxd"], same)
            print(f"{i}\t{c}\t{r['revived']:.0f}\t{kept:.2f}\t{r['mxd']:.0f}\t{r['cap']:.0f}\t{ps:.2f}\t{rr:.2f}\t{wr:.2f}\t{same}")
    for sname, lst in list(sets.items()) + [("all", insts)]:
        print(f"\n== {sname}: median kept, median proof/off, median rss/off, sum-ratio wall, median max dormant, counts same")
        for c in confs:
            v = [agg[c][i] for i in lst if c in agg and i in agg[c]]
            if not v:
                continue
            med = lambda k: statistics.median([x[k] for x in v if x[k] == x[k]])
            print(f"{c}\t{len(v)}\t{med(0):.2f}\t{med(1):.2f}\t{med(2):.3f}\t{statistics.mean([x[3] for x in v if x[3] == x[3]]):.3f}\t{med(4):.0f}\t{all(x[5] for x in v)}")


if __name__ == "__main__":
    main()
