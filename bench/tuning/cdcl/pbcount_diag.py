#!/usr/bin/env python3
"""D-0353 (agent-pbcount): read BAGUETTE_PB_COUNT_DIAG's lines (pb.ml "THE COUNTING DIAGNOSIS") of runs at the largest
budget, at the dumps that follow the conflicts each smaller budget reached (the same trajectory: a node limit does not
change the path).    pbcount_diag.py DIAGDIR PRICEDIR ARM [--inst I ...] [--buckets]
DIAGDIR holds <inst>.<arm>.err of the diagnosed runs (dump every E conflicts, E read off the clocks); PRICEDIR is
pbcount_jobs.sh's layout (b1, b3, b6) whose conflicts place the budgets. Per instance and budget: the window's asks a
conflict, yes and idle runs, the sampled asks' watch hits (an ask a minimal watch would also get), the rows alive and
their terms (all, non-false now), the learned database (entries, terms). With --buckets: the sample's asks by size,
LBD and age at each budget, their hits and the minimal watch's share."""
import os, re, sys, glob, collections
dd, pd, arm = sys.argv[1:4]
args = sys.argv[4:]
only = [args[i + 1] for i in range(len(args)) if args[i] == "--inst"]
buckets = "--buckets" in args
S = os.environ.get("SAMPLE", "/scratch/arthur/pbcost5/sample.lst")
sample = [l.split()[0] for l in open(S) if l.strip()]
def kv(line):
    return {k: (int(v) if re.fullmatch(r"-?\d+", v) else v) for k, v in re.findall(r"(\w+)=(\S+)", line)}
def conflicts(o):
    try: e = open(o + ".err").read()
    except OSError: return None
    m = re.search(r"^stats: conflicts\s+(\d+)", e, re.M); return int(m.group(1)) if m else None
insts = sorted(set(os.path.basename(p).rsplit(".", 2)[0] for p in glob.glob(dd + "/*." + arm + ".err")))
if only: insts = [i for i in insts if i in only]
agg = collections.defaultdict(lambda: collections.Counter())
for i in insts:
    lines = open("%s/%s.%s.err" % (dd, i, arm)).read().splitlines()
    by = collections.defaultdict(list)
    for l in lines:
        if l.startswith("cdiag-"):
            t = l.split()[0]; d = kv(l); by[d["clock"]].append((t, d))
    clocks = sorted(by)
    if not clocks: continue
    E = clocks[0]
    for k in (1, 3, 6):
        c = conflicts("%s/b%d/%s.%s" % (pd, k, i, arm))
        if c is None: continue
        cl = next((x for x in clocks if x >= c), clocks[-1])
        rec = by[cl]
        win = next((d for t, d in rec if t == "cdiag-win"), {})
        al = next((d for t, d in rec if t == "cdiag-alive"), {})
        db = next((d for t, d in rec if t == "cdiag-db"), {})
        samp = sum(d["samp"] for t, d in rec if t == "cdiag-wbk" and d["dim"] == "size")
        hit = sum(d["hit"] for t, d in rec if t == "cdiag-wbk" and d["dim"] == "size")
        near = sum(d["near"] for t, d in rec if t == "cdiag-wbk" and d["dim"] == "size")
        a = win.get("asks", 0)
        if not buckets:
            print("%-40s b%d clock %6d | asks/cf %7.0f yes %5.2f%% runs/cf %6.1f idle %5.1f%% wasks/cf %6.1f wruns/cf %6.1f widle %5.1f%% | hit %5.1f%% near %5.1f%% | alive %5d rows %8d terms %8d nonfalse | db %6d entries %8d terms" % (
                i[:40], k, cl, a / E, 100 * win.get("yes", 0) / max(1, a), win.get("runs", 0) / E,
                100 * win.get("idle", 0) / max(1, win.get("runs", 0)), win.get("wasks", 0) / E, win.get("wruns", 0) / E,
                100 * win.get("widle", 0) / max(1, win.get("wruns", 0)), 100 * hit / max(1, samp), 100 * near / max(1, samp),
                al.get("rows", 0), al.get("terms", 0), al.get("nonfalse", 0), db.get("live", 0), db.get("terms", 0)))
        if i in sample or not buckets:
            for t, d in rec:
                if t == "cdiag-wbk":
                    key = (k, d["dim"], d["b"])
                    agg[key]["asks"] += d["asks"]; agg[key]["samp"] += d["samp"]; agg[key]["near"] += d["near"]
                    agg[key]["hit"] += d["hit"]; agg[key]["shn"] += d["sh"] * (d["samp"] - d["near"])
                    agg[key]["shrn"] += d["shr"] * (d["samp"] - d["near"])
                if t == "cdiag-abk":
                    key = (k, "alive-" + d["dim"], d["b"])
                    for f in ("rows", "terms", "nonfalse", "built", "near", "asks"): agg[key][f] += d[f]
                    agg[key]["shn"] += d["sh"] * (d["built"] - d["near"])
if buckets:
    LAB = {"size": ["<=10", "11-30", "31-100", "101-300", ">300"], "lbd": ["<=2", "3-6", "7-15", "16-40", ">40"],
           "age": ["<1k", "1k-5k", "5k-20k", "20k-50k", ">50k"]}
    for k in (1, 3, 6):
        for dim in ("size", "lbd", "age"):
            tot = sum(agg[(k, dim, b)]["asks"] for b in range(5))
            for b in range(5):
                x = agg[(k, dim, b)]
                if x["asks"] == 0: continue
                nn = x["samp"] - x["near"]
                print("b%d asks by %-4s %-7s %5.1f%% of asks | hit %5.1f%% near %5.1f%% | minimal watch %5.1f%% of non-false groups, %5.1f%% of the row's" % (
                    k, dim, LAB[dim][b], 100 * x["asks"] / max(1, tot), 100 * x["hit"] / max(1, x["samp"]),
                    100 * x["near"] / max(1, x["samp"]), x["shn"] / max(1, nn) / 10, x["shrn"] / max(1, nn) / 10))
        for dim in ("size", "lbd", "age"):
            for b in range(5):
                x = agg[(k, "alive-" + dim, b)]
                if x["rows"] == 0: continue
                nn = x["built"] - x["near"]
                print("b%d alive by %-4s %-7s rows %6d terms %8d non-false %8d near %5.1f%% minimal watch %5.1f%%" % (
                    k, dim, LAB[dim][b], x["rows"], x["terms"], x["nonfalse"], 100 * x["near"] / max(1, x["built"]),
                    x["shn"] / max(1, nn) / 10))
