#!/usr/bin/env python3
"""D-0300: what the campaign did not record (it ran without BAGUETTE_PROBE_STATS): the pass of root and yield.
(a) The instances off solves in under 20 s, per mode, rerun under root and yield with BAGUETTE_PROBE_STATS=1:
the share of the run in the pass, probes, failed literals, whether the yield stop ended the pass. (b) The pass
alone (BAGUETTE_NODE_LIMIT=1) on the 81 instances under yield, beside the census of root (census.md's runs).

    python3 -I supp.py SUPP_OUT PRE_OUT > supp.md
"""
import sys, os, re, glob, statistics

PR = re.compile(r"probe: candidates=(\d+) probed=(\d+) failed=(\d+) passes=(\d+) runs=(\d+) cpu=([\d.]+) "
                r"budget_hit=(\w+).*yield_hit=(\w+)")
PR0 = re.compile(r"probe: candidates=(\d+) probed=(\d+) failed=(\d+) passes=(\d+) runs=(\d+) cpu=([\d.]+) "
                 r"budget_hit=(\w+)")


def rd(p):
    return open(p, errors="replace").read() if os.path.exists(p) else ""


def probe(err):
    m = PR.search(err) or PR0.search(err)
    if not m: return None
    g = m.groups()
    return dict(probed=int(g[1]), failed=int(g[2]), cpu=float(g[5]), budget=g[6] == "true",
                yhit=len(g) > 7 and g[7] == "true")


def q(v):
    if not v: return "-"
    v = sorted(v); k = len(v)
    return "%.3f [%.3f, %.3f]" % (statistics.median(v), v[k // 4], v[(3 * k) // 4])


def main(argv):
    s, pre = argv[1], argv[2]
    P = print
    P("# D-0300: the probing pass of root and yield (K = 300)\n")
    P("## (a) Instances off solves in under 20 s, rerun with BAGUETTE_PROBE_STATS=1\n")
    P("| mode | arm | n | share of the run in the pass, median [q1, q3] | pass CPU s, median | probes, median | failed literals, median | yield stop hit |")
    P("|---|---|---|---|---|---|---|---|")
    for m in "NP":
        for a in ("root", "yield"):
            rows = []
            for p in glob.glob(os.path.join(s, "*.s%s%s.done" % (a, m))):
                n = p[:-5]
                pr = probe(rd(n + ".stderr"))
                t = re.search(r"TIME (\S+)", rd(n + ".time"))
                if pr and t: rows.append((pr, float(t.group(1))))
            P("| %s | %s | %d | %s | %s | %s | %s | %d |" % (
                "no proof" if m == "N" else "proof", a, len(rows), q([pr["cpu"] / t for pr, t in rows if t > 0]),
                "%.2f" % statistics.median([pr["cpu"] for pr, t in rows]) if rows else "-",
                "%.0f" % statistics.median([pr["probed"] for pr, t in rows]) if rows else "-",
                "%.0f" % statistics.median([pr["failed"] for pr, t in rows]) if rows else "-",
                sum(1 for pr, t in rows if pr["yhit"])))
    P("\n## (b) The pass alone on the 81 instances (BAGUETTE_NODE_LIMIT=1, no proof)\n")
    ys, rs = {}, {}
    for p in glob.glob(os.path.join(s, "*.census.done")):
        i = os.path.basename(p)[:-len(".census.done")]
        ys[i] = probe(rd(p[:-5] + ".stderr"))
    for p in glob.glob(os.path.join(pre, "*.census.done")):
        i = os.path.basename(p)[:-len(".census.done")]
        rs[i] = probe(rd(p[:-5] + ".stderr"))
    ids = [i for i in ys if ys[i] and rs.get(i)]
    P("| arm | n | pass CPU s, median [q1, q3] | probes, median | failed literals, median | budget ended it | yield stop ended it |")
    P("|---|---|---|---|---|---|---|")
    for lab, d in (("root", rs), ("yield", ys)):
        v = [d[i] for i in ids]
        P("| %s | %d | %s | %.0f | %.0f | %d | %d |" % (lab, len(v), q([x["cpu"] for x in v]),
                                                     statistics.median([x["probed"] for x in v]),
                                                     statistics.median([x["failed"] for x in v]),
                                                     sum(x["budget"] for x in v), sum(x["yhit"] for x in v)))
    fk = [ys[i]["failed"] / rs[i]["failed"] for i in ids if rs[i]["failed"] > 0]
    pk = [ys[i]["probed"] / rs[i]["probed"] for i in ids if rs[i]["probed"] > 0]
    ck = [ys[i]["cpu"] / rs[i]["cpu"] for i in ids if rs[i]["cpu"] > 0.01]
    P("\nyield / root per instance, median [q1, q3]: probes %s, failed literals %s (instances with a failure), "
      "pass CPU %s.\n" % (q(pk), q(fk), q(ck)))


if __name__ == "__main__":
    main(sys.argv)
