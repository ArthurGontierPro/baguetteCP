#!/usr/bin/env python3
"""M19-config-T18 (D-0315): where the time of PB conflict analysis goes, summed over a campaign's runs.

    phases.py OUT_DIR ARM [PREFIX ...]

Reads the `diag: pb` and `diag: pb-cpu` lines (BAGUETTE_DIAG=1) of OUT_DIR/<id>.<ARM>N.stderr and prints, for
the runs whose id starts with one of the prefixes (all runs when none is given): the runs, their wall time,
the CPU of the analysis by phase, the share spent in analyses that fell back, the calls, the rows learned, the
fallbacks by kind, and the eliminations and terms of analyses that fell back."""
import glob, os, re, sys
from collections import defaultdict

out, arm, prefixes = sys.argv[1], sys.argv[2], sys.argv[3:]
cpu = defaultdict(float)
cnt = defaultdict(float)
fb = defaultdict(int)
wall = 0.0
n = 0
for f in sorted(glob.glob(os.path.join(out, "*.%sN.stderr" % arm))):
    i = os.path.basename(f)
    if prefixes and not any(i.startswith(p) for p in prefixes):
        continue
    err = open(f, errors="replace").read()
    m = re.search(r"^diag: pb (.*)$", err, re.M)
    c = re.search(r"^diag: pb-cpu (.*)$", err, re.M)
    t = re.search(r"TIME ([0-9.]+)", open(f[:-7] + ".time").read()) if os.path.exists(f[:-7] + ".time") else None
    n += 1
    wall += float(t.group(1)) if t else 0.0
    if not m:
        continue
    for kv in m.group(1).split():
        k, _, v = kv.partition("=")
        if k == "fallbacks":
            for x in v.split(","):
                if ":" in x:
                    a, b = x.split(":")
                    fb[a] += int(b)
        else:
            cnt[k] += float(v)
    if c:
        for kv in c.group(1).split():
            k, _, v = kv.partition("=")
            cpu[k] += float(v)
tot = cnt["cpu_learned"] + cnt["cpu_fallback"]
print("runs %d, wall %.0f s, analysis CPU %.0f s (%.1f %% of the wall), in analyses that fell back %.1f %%" % (
    n, wall, tot, 100 * tot / wall if wall else 0, 100 * cnt["cpu_fallback"] / tot if tot else 0))
print("calls %d, rows learned %d (%.1f %%), more than a clause %d, truly asserting %d" % (
    cnt["calls"], cnt["learned"], 100 * cnt["learned"] / cnt["calls"] if cnt["calls"] else 0, cnt["genuine"],
    cnt["asserting"]))
print("eliminations in learned rows %d, in analyses that fell back %d; terms read by eliminations %d, of which in "
      "analyses that fell back %d" % (cnt["steps"], cnt["steps_wasted"], cnt["terms"], cnt["terms_wasted"]))
if "norow_conflict" in cnt:
    print("no row for the conflicting instance %d, for the first reason %d" % (cnt["norow_conflict"], cnt["norow_first"]))
print("fallbacks: " + ", ".join("%s %d" % kv for kv in sorted(fb.items(), key=lambda kv: -kv[1])))
s = sum(cpu.values())
print("CPU by phase (s, %% of the phases' sum %.0f s):" % s)
for k, v in sorted(cpu.items(), key=lambda kv: -kv[1]):
    print("  %-14s %9.1f %5.1f" % (k, v, 100 * v / s if s else 0))
