#!/usr/bin/env python3
"""M19-config-T18 (D-0315): the signal the gate reads, per instance, beside the verdict of the on/off comparison.

    signal.py OUT_DIR TABLE [ARM]

TABLE is where.py's table of `off` against `on` (its third column is the verdict). For each instance, from
the `diag: pb` line of OUT_DIR/<id>.<ARM>N.stderr (ARM defaults to on): the analyses, the share that learned a
row over ALL conflicts, the share of rows saying more than a clause over the analyses that READ a row (those
whose conflicting instance has one), and the CPU share of the analysis. Then the verdicts counted by that
second share, which is what BAGUETTE_PB_GATE counts."""
import os, re, sys
out, table = sys.argv[1], sys.argv[2]
arm = sys.argv[3] if len(sys.argv) > 3 else "on"
rows = []
for l in open(table):
    f = l.rstrip("\n").split("\t")
    if l.startswith("#") or len(f) < 10 or f[0] == "instance":
        continue
    if not l.strip():
        break
    i, verdict = f[0], f[2]
    try:
        err = open(os.path.join(out, "%s.%sN.stderr" % (i, arm)), errors="replace").read()
        wall = float(re.search(r"TIME ([0-9.]+)", open(os.path.join(out, "%s.%sN.time" % (i, arm))).read()).group(1))
    except (OSError, AttributeError):
        continue
    m = re.search(r"^diag: pb (.*)$", err, re.M)
    if not m:
        rows.append((i, verdict, 0, None, None, 0.0))
        continue
    d = dict(kv.split("=", 1) for kv in m.group(1).split() if "=" in kv)
    calls = int(d["calls"])
    read = calls - int(d.get("norow_conflict", 0))
    s1 = int(d["learned"]) / calls if calls else None
    s2 = int(d["genuine"]) / read if read else None
    cpu = (float(d["cpu_learned"]) + float(d["cpu_fallback"])) / wall if wall else 0.0
    rows.append((i, verdict, calls, s1, s2, cpu))
print("instance\tverdict\tanalyses\tlearned/all\tgenuine/read\tcpu%")
for i, v, c, s1, s2, cpu in sorted(rows, key=lambda r: (-1 if r[4] is None else r[4])):
    f = lambda x: "-" if x is None else "%.2f" % x
    print("%s\t%s\t%d\t%s\t%s\t%.0f" % (i, v, c, f(s1), f(s2), 100 * cpu))
print()
bins = [(None, "no analysis read a row"), (0.05, "under 0.05"), (0.25, "0.05 to 0.25"), (0.5, "0.25 to 0.5"),
        (0.75, "0.5 to 0.75"), (1.01, "0.75 and over")]
print("genuine/read\ton wins\toff wins\tties")
lo = 0.0
for hi, name in bins:
    sel = [r for r in rows if (r[4] is None) == (hi is None) and (hi is None or lo <= r[4] < hi)]
    if hi is not None:
        lo = hi
    print("%s\t%d\t%d\t%d" % (name, sum(1 for r in sel if r[1] == "on"), sum(1 for r in sel if r[1] == "off"),
                              sum(1 for r in sel if r[1] == "=")))
