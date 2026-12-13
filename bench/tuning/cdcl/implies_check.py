#!/usr/bin/env python3
"""D-0380 (agent-implies): the verdicts of the proofs checked at the budget (implies_job.sh with CHECK=1), by arm.

    implies_check.py OUTDIR [OUTDIR...]

A later directory's run replaces an earlier one's of the same name (c3r re-ran four runs of c3, D-0380 section 7).
Per arm: runs, VERIFIED (by conclusion), rejected (the checker's wording), not judged (timeout, no proof), the
largest proof.
"""
import glob, os, re, sys

runs = {}
for d in sys.argv[1:]:
    for p in glob.glob(os.path.join(d, "*.P.stat.done")):
        runs[os.path.basename(p)[: -len(".done")]] = p[: -len(".done")]
by = {}
for name, b in sorted(runs.items()):
    arm = name.split(".")[-3]
    v = open(b + ".veripb", errors="replace").read() if os.path.exists(b + ".veripb") else ""
    code = open(b + ".verdict").read().strip() if os.path.exists(b + ".verdict") else "none"
    m = re.search(r"^s VERIFIED (\w+(?: \w+)?)", v, re.M)
    if m and code == "0":
        k = "VERIFIED " + ("BOUNDS" if m.group(1).startswith("BOUNDS") else m.group(1))
    elif re.search(r"Checking error|Verification error", v):
        k = "REJECTED"
    elif code == "124":
        k = "timeout"
    else:
        k = "other (" + code + ")"
    s = open(b + ".sizes").read().split() if os.path.exists(b + ".sizes") else []
    size = int(s[0]) if s and s[0].isdigit() else 0
    e = by.setdefault(arm, {"n": 0, "max": 0})
    e["n"] += 1
    e[k] = e.get(k, 0) + 1
    e["max"] = max(e["max"], size)
    if k == "REJECTED" or k.startswith("other"):
        print("  ", name, k)
for arm, e in sorted(by.items()):
    ks = ", ".join(f"{k} {v}" for k, v in sorted(e.items()) if k not in ("n", "max"))
    print(f"{arm}: {e['n']} runs: {ks}; largest proof {e['max'] / 1e9:.1f} GB")
