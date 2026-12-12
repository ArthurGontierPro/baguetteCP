#!/usr/bin/env python3
"""D-0358 (agent-pbqr): reads a survey of runs to the answer (pbqr_runner.sh, BAGUETTE_DIAG=1), one line per instance:
the L and C runs' status, time, conflicts and M instructions a conflict, their ratio, and C's PB-analysis diagnosis
(analyses, rows learned, the largest reason or learned row, reason-row terms read a conflict, counting asks a conflict).
    pbqr_survey.py DIR IDS [ARM_L ARM_C]"""
import os, re, sys
D, ids = sys.argv[1], [l.strip() for l in open(sys.argv[2]) if l.strip()]
AL, AC = (sys.argv[3], sys.argv[4]) if len(sys.argv) > 4 else ("LN", "CN")
def rd(p):
    try: return open(p).read()
    except OSError: return ""
def kv(s, key):
    m = re.search(r"\b%s=(-?\d+)" % key, s); return int(m.group(1)) if m else 0
def load(i, a):
    o = os.path.join(D, "%s.%s" % (i, a)); out = rd(o + ".out"); err = rd(o + ".err")
    st = "UNSAT" if "=====UNSATISFIABLE=====" in out else ("OPT" if "==========" in out else ("SAT" if "----------" in out else "-"))
    t = re.search(r"TIME (\S+)", rd(o + ".time")); m = re.search(r"^(\d+),,instructions", rd(o + ".perf"), re.M)
    c = re.search(r"stats: conflicts\s+(\d+)", err)
    pb = next((l for l in err.splitlines() if l.startswith("diag: pb calls")), "")
    rs = next((l for l in err.splitlines() if l.startswith("diag: pb-reasons")), "")
    ct = next((l for l in err.splitlines() if l.startswith("diag: learned_pb_count")), "")
    return dict(st=st, t=float(t.group(1)) if t else 0, I=int(m.group(1)) if m else 0, c=int(c.group(1)) if c else 0,
                calls=kv(pb, "calls"), learned=kv(pb, "learned"), genuine=kv(pb, "genuine"), rmax=kv(pb, "row_max"),
                rterms=kv(rs, "int_terms") + kv(rs, "list_terms"), asks=kv(ct, "asks"), runs=kv(ct, "runs"), done=os.path.exists(o + ".done"))
print("%-50s %-5s %7s %8s %6s | %-5s %7s %8s %6s | %5s | %5s %5s %7s %8s %6s %5s" % (
    "instance", "L st", "L t", "L confl", "L M/c", "C st", "C t", "C confl", "C M/c", "C/L", "pb%", "row%", "rowmax", "rterms/c", "asks/c", "runs/c"))
for i in ids:
    l, c = load(i, AL), load(i, AC)
    pl = l["I"] / max(l["c"], 1) / 1e6; pc = c["I"] / max(c["c"], 1) / 1e6
    n = max(c["c"], 1)
    print("%-50s %-5s %7.1f %8d %6.2f | %-5s %7.1f %8d %6.2f | %5.2f | %5.0f %5.0f %7d %8.0f %6.0f %5.1f" % (
        i[:50], l["st"], l["t"], l["c"], pl, c["st"], c["t"], c["c"], pc, pc / pl if pl else 0,
        100 * c["calls"] / n, 100 * c["genuine"] / max(c["calls"], 1), c["rmax"], c["rterms"] / n, c["asks"] / n, c["runs"] / n))
