#!/usr/bin/env python3
"""M25-gap-T3 continued (D-0340). The whole run's time, arm against arm, from the r-D-K
phases of job.sh:  timing.py C BASE ARM [TNAMES_FROM]

Per instance and arm: the median over the repetitions of cycles:u and task-clock (ms).
Kept: the instances where every run of both arms ended on the node budget (same search:
the same nodes and passes in every run). Prints the instances whose median moved by
more than 2 % either way, then totals and ratios by tasks per pass."""
import os
import re
import statistics
import sys

C, BASE, ARM = sys.argv[1:4]
OUT = os.path.join(C, "out")


def phases(d):
    return sorted(p for p in os.listdir(OUT) if re.fullmatch(rf"r-{d}-\d+", p))


def perf(path):
    v = {}
    try:
        for line in open(path):
            parts = line.split(",")
            if len(parts) > 2:
                for k in ("instructions", "cycles", "task-clock"):
                    if parts[2].startswith(k):
                        try:
                            v[k] = float(parts[0])
                        except ValueError:
                            pass
    except OSError:
        pass
    return v


DET = re.compile(r"cumulative-detect passes=(\d+) tasks=(\d+)")
LIM = re.compile(r"limit: reached .*?nodes=(\d+).*? at=(\w+)")


def run(phase, n):
    p = os.path.join(OUT, phase, n)
    err = open(p + ".stderr", errors="replace").read() if os.path.exists(p + ".stderr") else ""
    d = DET.search(err)
    lim = LIM.search(err)
    return perf(p + ".perf"), (d.groups() if d else None), (lim.groups() if lim else None)


names = None
for ph in phases(BASE) + phases(ARM):
    s = {f[:-5] for f in os.listdir(os.path.join(OUT, ph)) if f.endswith(".exit")}
    names = s if names is None else names & s
rows = []
for n in sorted(names or []):
    runs = {a: [run(ph, n) for ph in phases(a)] for a in (BASE, ARM)}
    allr = runs[BASE] + runs[ARM]
    if any(r[1] is None for r in allr) or len({r[1] for r in allr}) != 1:
        continue
    if any(r[2] is not None and r[2][1] != "node" for r in allr):
        continue  # a time limit or another stop: not the same work
    if any("cycles" not in r[0] for r in allr):
        continue
    med = {a: (statistics.median(r[0]["cycles"] for r in runs[a]),
               statistics.median(r[0]["task-clock"] for r in runs[a])) for a in (BASE, ARM)}
    passes, tasks = map(int, allr[0][1])
    rows.append((n, tasks / passes if passes else 0, med[BASE], med[ARM]))
print(f"{len(rows)} instances with the same search in every run")
print(f"{'instance':55} {'n/pass':>7} {BASE + ' ms':>10} {ARM + ' ms':>10} {'cycles ratio':>12}")
for n, npp, b, a in sorted(rows, key=lambda r: r[3][0] / r[2][0]):
    r = a[0] / b[0]
    if abs(r - 1) > 0.02:
        print(f"{n[:55]:55} {npp:7.1f} {b[1]:10.0f} {a[1]:10.0f} {r:12.3f}")
cb = sum(r[2][0] for r in rows)
ca = sum(r[3][0] for r in rows)
print(f"total cycles {ARM}/{BASE}: {ca / cb:.3f}; task-clock {sum(r[3][1] for r in rows) / sum(r[2][1] for r in rows):.3f}")
for lo, hi in [(0, 20), (20, 40), (40, 100), (100, 10**9)]:
    sel = [r for r in rows if lo <= r[1] < hi]
    if sel:
        rs = sorted(r[3][0] / r[2][0] for r in sel)
        print(f"  n/pass in [{lo},{hi}): {len(sel):3d} instances, total cycles ratio "
              f"{sum(r[3][0] for r in sel) / sum(r[2][0] for r in sel):.3f}, "
              f"per instance median {statistics.median(rs):.3f}, worst {rs[-1]:.3f}")
