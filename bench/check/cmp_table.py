#!/usr/bin/env python3
"""M11-complexity-T22 (D-0311). A switch against the baseline on named instances, both regenerated
and checked on this node: solver time, proof size, lines by kind, the checker's verdict and time.

    cmp_table.py LIST BASE_TAG CAND_TAG > cmp.tsv      (summary on stderr)

A check stopped at its limit is reported with the fraction of the proof read and the linear
projection of its time (the offset samples of chk.sh), marked `>`.
"""
import os, sys

W = "/scratch/arthur/check"
SER = "/cluster/arthur/baguette-results/series5/tables/results_A.tsv"


def kv(path, sep="="):
    d = {}
    try:
        for line in open(path, errors="replace"):
            if sep in line and not line.startswith("D0311"):
                k, v = line.rstrip("\n").split(sep, 1)
                d.setdefault(k, v)
    except OSError:
        pass
    return d


def side(tag, n):
    L = os.path.join(W, "run", tag, n)
    g, c, k = kv(L + ".gen"), kv(L + ".chk"), kv(L + ".kinds", " ")
    if not g:
        return None
    size = int(g.get("pbp_bytes", 0) or 0)
    complete = g.get("rc") == "0"
    t = pos = 0
    try:
        for line in open(L + ".prog"):
            p = line.split()
            if len(p) >= 2 and p[1].isdigit() and int(p[1]) > 0:
                t, pos = int(p[0]), int(p[1])
    except OSError:
        pass
    rc = c.get("rc")
    if rc == "0" and "VERIFIED" in c.get("verdict", ""):
        st, secs = "verified", float(c["check_wall"])
    elif rc is None:
        st, secs = "running", (t * size / pos if pos else 0.0)
    elif rc in ("124", "143"):
        st, secs = "limit", (t * size / pos if pos else 0.0)
    else:
        st, secs = "ERROR rc=" + rc, 0.0
    return dict(solve=float(g.get("wall", 0) or 0), complete=complete, size=size, st=st, secs=secs,
                read=(100.0 * pos / size if size else 0.0), rup=int(k.get("lines_rup", 0)), pol=int(k.get("lines_pol", 0)),
                verdict=c.get("verdict", ""))


def main():
    names = [x.strip() for x in open(sys.argv[1]) if x.strip()]
    bt, ct = sys.argv[2], sys.argv[3]
    ser = {}
    for line in open(SER, errors="replace"):
        c = line.rstrip("\n").split("\t")
        if len(c) > 10:
            ser[c[0]] = c
    print("\t".join(["name", "series_solve_s", "base_solve_s", "cand_solve_s", "base_pbp_GB", "cand_pbp_GB", "base_rup_M",
                     "cand_rup_M", "cand_pol_M", "base_check", "base_check_s", "cand_check", "cand_check_s", "ratio"]))
    nb = nc = both = 0
    for n in names:
        b, c = side(bt, n), side(ct, n)
        if b is None and c is None:
            continue
        f = lambda s, key, fmt: (fmt % s[key]) if s else "-"
        chk = lambda s: ("-", "-") if s is None else (s["st"] + ("" if s["complete"] else " (solver at its limit)"),
                                                     ("%.0f" % s["secs"]) if s["st"] == "verified" else (">%.0f (%.0f %% read)" % (s["secs"], s["read"])))
        bs, cs = chk(b), chk(c)
        ratio = "-"
        if b and c and b["st"] == "verified" and c["st"] == "verified":
            ratio = "%.2f" % (c["secs"] / b["secs"])
        under = lambda s: s is not None and s["st"] == "verified" and s["secs"] <= 3600 and s["complete"]
        nb += under(b)
        nc += under(c)
        both += 1
        print("\t".join([n, ser.get(n, ["-"] * 4)[3], f(b, "solve", "%.0f"), f(c, "solve", "%.0f"),
                         ("%.2f" % (b["size"] / 1e9)) if b else "-", ("%.2f" % (c["size"] / 1e9)) if c else "-",
                         ("%.2f" % (b["rup"] / 1e6)) if b else "-", ("%.2f" % (c["rup"] / 1e6)) if c else "-",
                         ("%.2f" % (c["pol"] / 1e6)) if c else "-", bs[0], bs[1], cs[0], cs[1], ratio]))
    sys.stderr.write("instances %d: complete and verified within 3 600 s on this node, baseline %d, candidate %d\n" % (both, nb, nc))


main()
