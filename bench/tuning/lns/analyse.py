#!/usr/bin/env python3
"""bench/tuning/lns/analyse.py -- the tables of one pass (M19-config-T20, D-0320).

    analyse.py DIR [--pairs X:B,Y:B] [--only IDS] [--detail IDS] [--limit 300] [--diag]

DIR is a pass of launch.sh (jobs.tsv, out/). Writes DIR/results.tsv, one row per run: id, arm, mode,
status, time, objective, nodes, conflicts, verdict, solutions, the time of the last solution. Then,
for each pair X:B and each mode, D-0307's readings of X against B:
  share     X's share of the best objective on the instances NEITHER completes and where one of the
            two has a solution (a tie counts a half);
  complete  answers gained and lost (OPT or UNSAT; with proof only VERIFIED ones count), and the net;
  time      where both complete, the geometric mean of time(X) / time(B) and its 95 % bootstrap
            interval (2 000 resamples, seed 320); the same restricted to max(time) >= 1 s;
  stops     REFUSED and MEM runs; rejected proofs.
--only restricts every table to the ids of a file (first column). --detail prints one line per
instance of a file, every arm. --diag sums the `diag: lns` counters per arm.
"""
import math
import os
import random
import re
import sys
from collections import defaultdict

TAIL = 1 << 18


def tail(path, n=TAIL):
    try:
        with open(path, "rb") as f:
            f.seek(0, 2)
            size = f.tell()
            f.seek(max(0, size - n))
            return f.read().decode("utf-8", errors="replace")
    except OSError:
        return ""


def sense_of(fzn, cache={}):
    if fzn in cache:
        return cache[fzn]
    s = tail(fzn, 1 << 16)
    k = s.rfind("\nsolve")
    if k < 0:
        s = tail(fzn, 1 << 22)
        k = s.rfind("\nsolve")
    s = s[k + 1:] if k >= 0 else s
    m = re.search(r"^solve\b.*?\b(minimize|maximize)\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", s, re.M | re.S)
    r = ("sat", "-") if not m else (("min" if m.group(1) == "minimize" else "max"), m.group(2))
    cache[fzn] = r
    return r


def last(text, pat):
    m = None
    for m in re.finditer(pat, text, re.M):
        pass
    return m.group(1) if m else None


def meta(path):
    d = {}
    try:
        for l in open(path):
            k, _, v = l.rstrip("\n").partition("=")
            d[k] = v
    except OSError:
        pass
    return d


def parse(name, mode, fzn, out, limit):
    base = os.path.join(out, name)
    m = meta(base + ".meta")
    if not m:
        return None
    sense, objname = sense_of(fzn)
    o, e = tail(base + ".out"), tail(base + ".err")
    rc = int(m.get("rc", "1") or 1)
    wall = float(m.get("wall", "0") or 0)
    obj = None
    if sense != "sat":
        v = last(o, r"^" + re.escape(objname) + r"\s*=\s*(-?\d+)\s*;")
        obj = int(v) if v is not None else None
    lines = set(l.strip() for l in o.splitlines())
    if "=====UNSATISFIABLE=====" in lines:
        st = "UNSAT"
    elif "==========" in lines:
        st = "OPT"
    elif rc in (2, 3, 5):
        st = "REFUSED"
    elif "the heap budget is exhausted" in e or rc == 137:
        st = "MEM"
    elif wall >= limit - 2 or rc == 124:
        st = "TIMEOUT"
    else:
        st = "ERROR"
    verdict = "-"
    if mode == "P":
        v = m.get("verdict", "")
        if v.startswith("s VERIFIED"):
            verdict = "VERIFIED"
        elif "error at" in v:
            verdict = "REJECTED"
        elif m.get("check_rc") in ("124", "137"):
            verdict = "TIMEOUT-CHECK"
        elif "check_rc" in m:
            verdict = "CHECK-ERROR"
        else:
            verdict = "NOT-CHECKED"
    sols = [l.split() for l in tail(base + ".sols").splitlines() if l.strip()]
    diag = {}
    dl = last(e, r"^diag: lns (.*)$")
    if dl:
        for kv in dl.split():
            k, _, v = kv.partition("=")
            try:
                diag[k] = float(v)
            except ValueError:
                pass
    return dict(status=st, t=wall, obj=obj, sense=sense, verdict=verdict,
                nodes=last(e, r"^stats: nodes\s+(\d+)") or "-",
                confl=last(e, r"^stats: conflicts\s+(\d+)") or "-",
                nsol=len(sols), tlast=float(sols[-1][1]) if sols else None, diag=diag,
                has=("----------" in lines))


def complete(r, mode):
    if r is None or r["status"] not in ("OPT", "UNSAT"):
        return False
    return mode == "N" or r["verdict"] == "VERIFIED"


def better(a, b, sense):
    """-1, 0, 1: a's objective better than, equal to, worse than b's (None is the worst)"""
    if a is None and b is None:
        return 0
    if a is None:
        return 1
    if b is None:
        return -1
    if a == b:
        return 0
    return -1 if ((a < b) == (sense == "min")) else 1


def gm_ci(rs, seed=320):
    if not rs:
        return None
    lg = [math.log(r) for r in rs]
    g = math.exp(sum(lg) / len(lg))
    rnd = random.Random(seed)
    bs = []
    for _ in range(2000):
        x = [lg[rnd.randrange(len(lg))] for _ in lg]
        bs.append(math.exp(sum(x) / len(x)))
    bs.sort()
    return g, bs[49], bs[1949], len(rs)


def fmt_ci(c):
    return "-" if c is None else "%.3f [%.3f, %.3f] n=%d" % c


def pair(data, ids, mode, x, b):
    w = l = t = 0
    gain = []
    lost = []
    ratios = []
    ratios1 = []
    for i in ids:
        rx, rb = data.get((i, x, mode)), data.get((i, b, mode))
        if rx is None or rb is None:
            continue
        cx, cb = complete(rx, mode), complete(rb, mode)
        if cx and not cb:
            gain.append(i)
        if cb and not cx:
            lost.append(i)
        if cx and cb:
            r = max(rx["t"], 0.01) / max(rb["t"], 0.01)
            ratios.append(r)
            if max(rx["t"], rb["t"]) >= 1.0:
                ratios1.append(r)
        done_x = rx["status"] in ("OPT", "UNSAT")
        done_b = rb["status"] in ("OPT", "UNSAT")
        if not done_x and not done_b and (rx["obj"] is not None or rb["obj"] is not None):
            c = better(rx["obj"], rb["obj"], rx["sense"])
            if c < 0:
                w += 1
            elif c > 0:
                l += 1
            else:
                t += 1
    n = w + l + t
    share = (w + 0.5 * t) / n if n else float("nan")
    return dict(share=share, n=n, w=w, l=l, t=t, gain=gain, lost=lost, ci=gm_ci(ratios), ci1=gm_ci(ratios1))


def main(argv):
    d = argv[0]
    opt = {}
    flags = set()
    k = 1
    while k < len(argv):
        if argv[k] in ("--diag",):
            flags.add(argv[k])
            k += 1
        else:
            opt[argv[k]] = argv[k + 1]
            k += 2
    limit = float(opt.get("--limit", "300"))
    jobs = [l.rstrip("\n").split("\t") for l in open(os.path.join(d, "jobs.tsv")) if l.strip()]
    data = {}
    arms = []
    modes = []
    ids = []
    for name, _env, mode, fzn in jobs:
        i, arm, _m = name.rsplit(".", 2)
        r = parse(name, mode, fzn, os.path.join(d, "out"), limit)
        if arm not in arms:
            arms.append(arm)
        if mode not in modes:
            modes.append(mode)
        if i not in ids:
            ids.append(i)
        if r is not None:
            data[(i, arm, mode)] = r
    with open(os.path.join(d, "results.tsv"), "w") as f:
        f.write("# id\tarm\tmode\tstatus\ttime\tobj\tnodes\tconflicts\tverdict\tsolutions\tt_last_solution\n")
        for (i, arm, mode), r in sorted(data.items()):
            f.write("%s\t%s\t%s\t%s\t%.3f\t%s\t%s\t%s\t%s\t%d\t%s\n" % (
                i, arm, mode, r["status"], r["t"], "-" if r["obj"] is None else "%s:%d" % (r["sense"], r["obj"]),
                r["nodes"], r["confl"], r["verdict"], r["nsol"], "-" if r["tlast"] is None else "%.1f" % r["tlast"]))
    if "--only" in opt:
        keep = set(l.split("\t")[0].strip() for l in open(opt["--only"]) if l.strip() and not l.startswith("#"))
        ids = [i for i in ids if i in keep]
    modes.sort()
    print("pass %s: %d instances, %d runs read of %d" % (d, len(ids), len(data), len(jobs)))
    for mode in modes:
        print("\nmode %s" % mode)
        print("%-10s %8s %8s %8s %6s %8s %8s" % ("arm", "complete", "verified", "solution", "stops", "rejected", "missing"))
        for a in arms:
            rs = [data.get((i, a, mode)) for i in ids]
            miss = sum(1 for r in rs if r is None)
            rs = [r for r in rs if r is not None]
            print("%-10s %8d %8s %8d %6d %8d %8d" % (
                a, sum(1 for r in rs if r["status"] in ("OPT", "UNSAT")),
                "-" if mode == "N" else str(sum(1 for r in rs if complete(r, mode))),
                sum(1 for r in rs if r["has"]), sum(1 for r in rs if r["status"] in ("REFUSED", "MEM")),
                sum(1 for r in rs if r["verdict"] == "REJECTED"), miss))
    pairs = [p.split(":") for p in opt.get("--pairs", "").split(",") if p]
    for mode in modes:
        for x, b in pairs:
            p = pair(data, ids, mode, x, b)
            print("\n[%s] %s against %s: share %.3f (n %d; %d/%d/%d)  complete +%d/-%d net %+d" % (
                mode, x, b, p["share"], p["n"], p["w"], p["l"], p["t"], len(p["gain"]), len(p["lost"]),
                len(p["gain"]) - len(p["lost"])))
            print("   time where both complete: %s ; with max >= 1 s: %s" % (fmt_ci(p["ci"]), fmt_ci(p["ci1"])))
            if p["gain"]:
                print("   gained: " + " ".join(p["gain"]))
            if p["lost"]:
                print("   lost:   " + " ".join(p["lost"]))
    if "--diag" in flags:
        for mode in modes:
            print("\ndiag sums, mode %s" % mode)
            for a in arms:
                s = defaultdict(float)
                for i in ids:
                    r = data.get((i, a, mode))
                    if r:
                        for kk, v in r["diag"].items():
                            s[kk] += v
                if s:
                    print("%-10s %s" % (a, " ".join("%s=%d" % (kk, v) for kk, v in s.items() if kk != "fraction")))
    if "--detail" in opt:
        want = [l.split("\t")[0].strip() for l in open(opt["--detail"]) if l.strip() and not l.startswith("#")]
        for mode in modes:
            print("\ndetail, mode %s: status time objective (conflicts) per arm" % mode)
            print("%-44s %s" % ("id", " | ".join("%-26s" % a for a in arms)))
            for i in want:
                cells = []
                for a in arms:
                    r = data.get((i, a, mode))
                    if r is None:
                        cells.append("%-26s" % "-")
                    else:
                        cells.append("%-26s" % ("%s %.0f %s (%s)" % (
                            r["status"][:3], r["t"], "-" if r["obj"] is None else r["obj"], r["confl"])))
                print("%-44s %s" % (i[:44], " | ".join(cells)))


if __name__ == "__main__":
    main(sys.argv[1:])
