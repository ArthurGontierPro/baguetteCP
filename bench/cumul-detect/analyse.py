#!/usr/bin/env python3
"""M25-gap-T3 continued (D-0340). Reads a detection campaign (bench/cumul-detect/job.sh):

  analyse.py C

check    every run's exit, and every "tree <> scan" (must be none);
identity per instance: the stdout of id-scan and id-tree with timing lines removed, and the
         md5 of their .pbp and .opb (must be equal wherever both runs ended);
time     per instance where t-scan and t-tree did the same search (same nodes, same
         passes): instructions of each, their difference, the detection's seconds by its
         own clock, the passes and the tasks per pass. Prints a table and a summary."""
import os
import re
import sys

C = sys.argv[1]
OUT = os.path.join(C, "out")


def read(path):
    try:
        with open(path, errors="replace") as f:
            return f.read()
    except OSError:
        return None


def names(phase):
    d = os.path.join(OUT, phase)
    if not os.path.isdir(d):
        return set()
    return {f[: -len(".exit")] for f in os.listdir(d) if f.endswith(".exit")}


def instr(phase, n):
    s = read(os.path.join(OUT, phase, n + ".perf")) or ""
    for line in s.splitlines():
        parts = line.split(",")
        if len(parts) > 2 and "instructions" in parts[2]:
            try:
                return int(parts[0])
            except ValueError:
                return None
    return None


DIAG = re.compile(
    r"diag: cumulative-detect passes=(\d+) tasks=(\d+) pairs=(\d+) rescans=(\d+) seconds=([\d.]+)"
)
NODES = re.compile(r"^%%%mzn-stat: (?:nodes|decisions)=(\d+)", re.M)


def diag(phase, n):
    s = read(os.path.join(OUT, phase, n + ".stderr")) or ""
    m = DIAG.search(s)
    return tuple(float(x) for x in m.groups()) if m else None


def stdout_core(phase, n):
    s = read(os.path.join(OUT, phase, n + ".stdout"))
    if s is None:
        return None
    keep = []
    for line in s.splitlines():
        low = line.lower()
        if "time" in low or "seconds" in low or "mzn-stat: " in low and (
            "time" in low or "mem" in low or "heap" in low or "rss" in low
        ):
            continue
        keep.append(line)
    return "\n".join(keep)


print("== check")
ch = sorted(names("check"))
codes = {}
diffs = []
for n in ch:
    e = (read(os.path.join(OUT, "check", n + ".exit")) or "?").strip()
    codes[e] = codes.get(e, 0) + 1
    if "tree <> scan" in (read(os.path.join(OUT, "check", n + ".stderr")) or ""):
        diffs.append(n)
print(f"runs {len(ch)}, exits {dict(sorted(codes.items()))}, tree <> scan: {len(diffs)}")
for n in diffs:
    print("  DIFFERENCE", n)

print("== identity (proof at a node budget)")
both = sorted(names("id-scan") & names("id-tree"))
same = differ = 0
for n in both:
    a = [stdout_core("id-scan", n)] + [
        read(os.path.join(OUT, "id-scan", n + x)) for x in (".pbp.md5", ".opb.md5")
    ]
    b = [stdout_core("id-tree", n)] + [
        read(os.path.join(OUT, "id-tree", n + x)) for x in (".pbp.md5", ".opb.md5")
    ]
    if a == b:
        same += 1
    else:
        differ += 1
        what = [k for k, x, y in zip(("stdout", "pbp", "opb"), a, b) if x != y]
        print("  DIFFER", n, what)
print(f"instances {len(both)}: identical {same}, different {differ}")

print("== time (no proof, node budget; the same search in both arms)")
rows = []
for n in sorted(names("t-scan") & names("t-tree")):
    ds, dt = diag("t-scan", n), diag("t-tree", n)
    i_s, i_t = instr("t-scan", n), instr("t-tree", n)
    if not ds or not dt or i_s is None or i_t is None:
        continue
    if ds[0] != dt[0] or ds[1] != dt[1]:
        print("  NOT THE SAME SEARCH", n, ds[:2], dt[:2])
        continue
    rows.append((n, ds, dt, i_s, i_t))
rows.sort(key=lambda r: -(r[3] - r[4]))
print(
    f"{'instance':55} {'passes':>9} {'n/pass':>6} {'det s scan':>10} {'det s tree':>10} "
    f"{'ratio':>6} {'instr saved':>12} {'of run':>7}"
)
tot_s = tot_t = tot_is = tot_it = 0.0
for n, ds, dt, i_s, i_t in rows:
    passes, tasks = ds[0], ds[1]
    r = dt[4] / ds[4] if ds[4] > 0 else float("nan")
    print(
        f"{n[:55]:55} {int(passes):9d} {tasks / passes if passes else 0:6.1f} {ds[4]:10.3f} "
        f"{dt[4]:10.3f} {r:6.2f} {i_s - i_t:12d} {(i_s - i_t) / i_s:7.1%}"
    )
    tot_s += ds[4]
    tot_t += dt[4]
    tot_is += i_s
    tot_it += i_t
if rows:
    print(
        f"{len(rows)} instances: detection {tot_s:.1f} s by the scan, {tot_t:.1f} s by the tree "
        f"(ratio {tot_t / tot_s if tot_s else float('nan'):.2f}); instructions of the runs "
        f"{tot_it / tot_is:.3f} of the scan's"
    )
