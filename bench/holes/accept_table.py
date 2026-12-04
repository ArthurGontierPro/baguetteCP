#!/usr/bin/env python3
"""bench/holes/accept_table.py OUT_DIR IDS ARMS FZN_DIR -- campaign A of D-0325 (M25-gap-T4): one row per instance and mode,
one cell per arm: `time/conflicts` for a complete answer (`V` appended when veripb verified it, `R` when it
REJECTED it), `-/conflicts` for an unfinished run, `?` when the run is missing or still running. Reads job.sh's
files (bench/tuning/cdcl/job.sh): NAME.stdout, .time, .counters, .veripb, .done. ARMS comma-separated."""
import os, re, sys

out, ids_f, arms, fzn = sys.argv[1], sys.argv[2], sys.argv[3].split(","), sys.argv[4]


def is_opt(i):
    """Does the instance optimise? (its solve item, at the end of the file)"""
    p = os.path.join(fzn, i + ".baguette.fzn")
    with open(p, "rb") as fh:
        fh.seek(0, 2)
        n = fh.tell()
        fh.seek(max(0, n - 65536))
        tail = fh.read().decode(errors="replace")
    return re.search(r"^solve.*\b(minimize|maximize)\b", tail, re.M) is not None


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def cell(n, opt):
    b = os.path.join(out, n)
    if not os.path.exists(b + ".done"):
        return "?"
    so = rd(b + ".stdout").split("\n")
    lines = [l for l in so if l.strip()]
    last = lines[-1] if lines else ""
    complete = last in ("==========", "=====UNSATISFIABLE=====") or (last == "----------" and not opt)
    m = re.search(r"^TIME ([0-9.]+)", rd(b + ".time"), re.M)
    t = float(m.group(1)) if m else -1
    m = re.search(r"conflicts=(\d+)", rd(b + ".counters")) or re.search(r"stats: conflicts\s+(\d+)", rd(b + ".counters"))
    c = m.group(1) if m else "?"
    v = rd(b + ".veripb")
    tag = ""
    if "s VERIFIED" in v:
        tag = "V"
    elif re.search(r"Checking error|Verification error", v):
        tag = "R"
    sat_only = last == "----------"  # an optimisation's incumbent at the stop
    if complete:
        return "%.1f/%s%s" % (t, c, tag)
    if sat_only:
        return "sol %.1f/%s%s" % (t, c, tag)
    return "-/%s" % c


ids = [l.split("\t")[0].strip() for l in open(ids_f) if l.strip() and not l.startswith("#")]
print("| instance | mode | " + " | ".join(arms) + " |")
print("|---|---|" + "---|" * len(arms))
for i in ids:
    opt = is_opt(i)
    for mode in "NP":
        print("| %s | %s | %s |" % (i, mode, " | ".join(cell("%s.%s%s" % (i, a, mode), opt) for a in arms)))
