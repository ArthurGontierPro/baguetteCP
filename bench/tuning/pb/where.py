#!/usr/bin/env python3
"""M19-config-T18 (D-0315): where PB conflict analysis pays. Reads a campaign of mkjobs_where.py.

    where.py OUT_DIR FZN_DIRS IDS.lst [A B]     (FZN_DIRS comma-separated, searched for <id>.baguette.fzn or
                                                 <id>.fzn; A and B the two arms compared, default on off)

Writes to stdout a per-instance table and a per-family one. Per run: the status (OPT, UNSAT, SAT for a complete
answer, sol for an incumbent, - for none), the wall time, the conflicts, the instructions per conflict (perf),
and from `--stats` and BAGUETTE_DIAG=1 of arm A: the share of analyses that yield a row, the share of rows
with a coefficient below the degree (more than a clause), the fallbacks by kind, the eliminations and terms
wasted in analyses that fell back, the CPU share of the analysis, and the yield of the learned PB rows
(prunings and conflicts per row registered).

The verdict per instance, A against B: `A` when A alone completes, or both complete and A takes under 0.8
of B's time (and the difference is over 1 s), or neither completes and A's incumbent is strictly better;
`B` symmetrically; `=` otherwise. Under 0.8 is far above the noise of two runs of one setting (D-0307)."""
import math, os, re, sys
from collections import defaultdict

OUT, FZNS, LST = sys.argv[1], sys.argv[2].split(","), sys.argv[3]
A, B = (sys.argv[4], sys.argv[5]) if len(sys.argv) > 5 else ("on", "off")


def fzn_of(i):
    for d in FZNS:
        for s in (".baguette.fzn", ".fzn"):
            if os.path.exists(os.path.join(d, i + s)):
                return os.path.join(d, i + s)
    return None


def sense_of(fzn):
    if fzn is None:
        return "-"
    with open(fzn, "rb") as fh:
        fh.seek(0, 2)
        n = fh.tell()
        fh.seek(max(0, n - 262144))
        s = fh.read().decode(errors="replace")
    m = re.search(r"^solve\b.*?\b(minimize|maximize|satisfy)\b", s, re.M | re.S)
    if not m:
        return "-"
    return {"minimize": "min", "maximize": "max", "satisfy": "-"}[m.group(1)]


def family(i):
    if i.startswith("X2_"):
        return "codes-" + ("sum" if i.endswith("_e2") else "xor")
    if i.startswith("H_"):
        return "codes-H"
    p = i.split("_")
    return p[1] if len(p) > 2 and p[0].isdigit() else i


def rd(n, ext):
    try:
        return open(n + ext, errors="replace").read()
    except OSError:
        return ""


def stat(err, key):
    m = re.search(r"^stats: " + re.escape(key) + r"\s+(-?\d+)", err, re.M)
    return int(m.group(1)) if m else 0


def load(i, arm, sense):
    n = os.path.join(OUT, "%s.%sN" % (i, arm))
    if not os.path.exists(n + ".done"):
        return None
    out, err = rd(n, ".stdout"), rd(n, ".stderr")
    lines = [l.strip() for l in out.splitlines()]
    r = {}
    sols = [l.split() for l in rd(n, ".sols").splitlines() if l.strip()]
    r["obj"] = None
    if sols and sols[-1][2] != "-":
        r["obj"] = int(sols[-1][2])
    if "=====UNSATISFIABLE=====" in lines:
        r["status"] = "UNSAT"
    elif "==========" in lines:
        r["status"] = "OPT" if sense != "-" else "SAT"
    elif sols and sense == "-":
        r["status"] = "SAT"
    elif sols:
        r["status"] = "sol"
    else:
        r["status"] = "-"
    r["complete"] = r["status"] in ("UNSAT", "OPT", "SAT")
    m = re.search(r"TIME ([0-9.]+) (\d+)", rd(n, ".time"))
    r["time"] = float(m.group(1)) if m else float("nan")
    r["rss"] = int(m.group(2)) if m else 0
    m = re.search(r"^(\d+),,instructions", rd(n, ".perf"), re.M)
    r["instr"] = int(m.group(1)) if m else 0
    r["rc"] = int(rd(n, ".exit").strip() or 1)
    for k in ("conflicts", "nodes", "pb-tried", "pb-learned", "pb-fallback", "pb-steps", "pb-inst", "pb-prune",
              "pb-confl", "cls-prune", "cls-inst"):
        r[k] = stat(err, k)
    d = {}
    m = re.search(r"^diag: pb (.*)$", err, re.M)
    if m:
        for kv in m.group(1).split():
            k, _, v = kv.partition("=")
            d[k] = v
    r["diag"] = d
    c = {}
    m = re.search(r"^diag: pb-cpu (.*)$", err, re.M)
    if m:
        for kv in m.group(1).split():
            k, _, v = kv.partition("=")
            c[k] = float(v)
    r["cpu"] = c
    return r


def better(sense, x, y):
    if x is None or y is None:
        return x is not None and y is None
    return x < y if sense == "min" else x > y


def verdict(sense, a, b):
    if a["complete"] != b["complete"]:
        return A if a["complete"] else B
    if a["complete"]:
        if abs(a["time"] - b["time"]) > 1.0:
            if a["time"] < 0.8 * b["time"]:
                return A
            if b["time"] < 0.8 * a["time"]:
                return B
        return "="
    if sense == "-":
        return "="
    if better(sense, a["obj"], b["obj"]):
        return A
    if better(sense, b["obj"], a["obj"]):
        return B
    return "="


def gm(xs):
    xs = [x for x in xs if x > 0 and not math.isnan(x)]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def fl(d, k):
    try:
        return float(d.get(k, 0))
    except ValueError:
        return 0.0


ids = [l.split("\t")[0].strip() for l in open(LST) if l.strip() and not l.startswith("#")]
rows = []
for i in ids:
    sense = sense_of(fzn_of(i))
    a, b = load(i, A, sense), load(i, B, sense)
    if a is None or b is None:
        continue
    rows.append((i, family(i), sense, a, b, verdict(sense, a, b)))

print("# per instance: %s against %s (--no-proof)" % (A, B))
hdr = ["instance", "family", "verdict", "st_" + A, "st_" + B, "t_" + A, "t_" + B, "confl_" + A, "confl_" + B,
       "kI/confl_" + A, "kI/confl_" + B, "calls", "learned%", "genuine%", "steps/row", "terms/row", "wasted_terms%",
       "cpu_pb%", "cpu_fallback%", "pb_yield", "fallbacks"]
print("\t".join(hdr))
for i, fam, sense, a, b, v in rows:
    d = a["diag"]
    calls = fl(d, "calls")
    learned = fl(d, "learned")
    terms = fl(d, "terms")
    cpu = fl(d, "cpu_learned") + fl(d, "cpu_fallback")
    ipc = lambda r: "%.0f" % (r["instr"] / 1000.0 / r["conflicts"]) if r["conflicts"] else "-"
    print("\t".join([
        i, fam, v, a["status"], b["status"], "%.1f" % a["time"], "%.1f" % b["time"],
        str(a["conflicts"]), str(b["conflicts"]), ipc(a), ipc(b), "%d" % calls,
        "%.0f" % (100 * learned / calls) if calls else "-",
        "%.0f" % (100 * fl(d, "genuine") / learned) if learned else "-",
        "%.1f" % (fl(d, "steps") / learned) if learned else "-",
        "%.0f" % (fl(d, "row_terms") / learned) if learned else "-",
        "%.0f" % (100 * fl(d, "terms_wasted") / terms) if terms else "-",
        "%.0f" % (100 * cpu / a["time"]) if a["time"] > 0 else "-",
        "%.0f" % (100 * fl(d, "cpu_fallback") / a["time"]) if a["time"] > 0 else "-",
        "%.1f" % ((a["pb-prune"] + a["pb-confl"]) / a["pb-inst"]) if a["pb-inst"] else "-",
        d.get("fallbacks", "-") or "-",
    ]))

print()
print("# per family: n, verdicts %s / %s / =, complete %s and %s, time ratio %s/%s where both complete (geometric"
      % (A, B, A, B, A, B))
print("# mean), conflicts per second ratio, CPU share of the analysis in %s, share of analyses that learn a row, the" % A)
print("# rows' yield (prunings and conflicts per row), share of the analysis CPU spent in analyses that fell back")
fams = defaultdict(list)
for r in rows:
    fams[r[1]].append(r)
fams["ALL"] = rows
fams["ALL-challenge"] = [r for r in rows if not r[1].startswith("codes")]
fams["ALL-codes"] = [r for r in rows if r[1].startswith("codes")]
print("\t".join(["family", "n", "w_" + A, "w_" + B, "ties", "compl_" + A, "compl_" + B, "time_ratio", "n_both",
                 "cps_ratio", "cpu_pb%", "learned%", "pb_yield", "fallback_cpu%"]))


def key(item):
    f, rs = item
    wa = sum(1 for r in rs if r[5] == A)
    wb = sum(1 for r in rs if r[5] == B)
    return (f.startswith("ALL"), -(wa - wb), f)


for f, rs in sorted(fams.items(), key=key):
    wa = sum(1 for r in rs if r[5] == A)
    wb = sum(1 for r in rs if r[5] == B)
    both = [r for r in rs if r[3]["complete"] and r[4]["complete"]]
    tr = gm([r[3]["time"] / r[4]["time"] for r in both if r[4]["time"] > 0 and max(r[3]["time"], r[4]["time"]) > 1])
    cps = gm([(r[3]["conflicts"] / r[3]["time"]) / (r[4]["conflicts"] / r[4]["time"]) for r in rs
              if r[3]["conflicts"] > 0 and r[4]["conflicts"] > 0 and r[3]["time"] > 1 and r[4]["time"] > 1])
    ta = sum(r[3]["time"] for r in rs)
    cpu = sum(fl(r[3]["diag"], "cpu_learned") + fl(r[3]["diag"], "cpu_fallback") for r in rs)
    cfb = sum(fl(r[3]["diag"], "cpu_fallback") for r in rs)
    calls = sum(fl(r[3]["diag"], "calls") for r in rs)
    learned = sum(fl(r[3]["diag"], "learned") for r in rs)
    inst = sum(r[3]["pb-inst"] for r in rs)
    yld = sum(r[3]["pb-prune"] + r[3]["pb-confl"] for r in rs)
    print("\t".join([
        f, str(len(rs)), str(wa), str(wb), str(len(rs) - wa - wb),
        str(sum(1 for r in rs if r[3]["complete"])), str(sum(1 for r in rs if r[4]["complete"])),
        "%.2f" % tr, str(len(both)), "%.2f" % cps,
        "%.0f" % (100 * cpu / ta) if ta else "-",
        "%.0f" % (100 * learned / calls) if calls else "-",
        "%.1f" % (yld / inst) if inst else "-",
        "%.0f" % (100 * cfb / cpu) if cpu else "-",
    ]))
