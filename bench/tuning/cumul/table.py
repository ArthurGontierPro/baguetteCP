#!/usr/bin/env python3
"""M25-gap-T3 (D-0321, D-0322, agent-cumul): what the cumulative campaigns measure, per arm.

    table.py OUT_DIR IDS.lst BASE ARM [ARM ...]  > table.txt

Runs are OUT_DIR/<id>.<ARM><N|P> as job.sh writes them (N --no-proof, P with proof). Per arm and mode:
complete answers (OPT, UNSAT, or SAT on a satisfaction model; with proof they must be VERIFIED), proofs
REJECTED, resource stops, and over the instances every arm completes in that mode: conflicts (sum), the
geometric mean of the time ratio to BASE, proof bytes and checker seconds (sums). From `diag: pb`, summed
over all instances: analyses, the share that learned a row, and D-0315's signal, the share of the
analyses that READ a row (the conflicting constraint has one) whose row says more than a clause. Then
one line per instance and mode: status, time, conflicts of each arm."""
import math, os, re, sys
out, lst, base = sys.argv[1:4]
arms = sys.argv[4:]
if base not in arms: arms = [base] + arms
ids = [l.split("\t")[0].strip() for l in open(lst) if l.strip() and not l.startswith("#")]


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def load(i, arm, mode):
    n = os.path.join(out, "%s.%s%s" % (i, arm, mode))
    if not os.path.exists(n + ".done"): return None
    so, se = rd(n + ".stdout"), rd(n + ".stderr")
    lines = [l.strip() for l in so.splitlines()]
    rc = int(rd(n + ".exit").strip() or 1)
    opt = re.search(r"^solve\b[^;]*\b(minimize|maximize)\b", so, re.M) is not None
    nsol = sum(1 for l in lines if l == "----------")
    sols = rd(n + ".sols").split("\n")
    obj = sols[-2].split()[2] if len(sols) >= 2 and len(sols[-2].split()) >= 3 else "-"
    isopt = obj != "-"
    if "=====UNSATISFIABLE=====" in lines: st = "UNSAT"
    elif "==========" in lines and nsol: st = "OPT"
    elif nsol and not isopt and rc == 0 and "limit:" not in se: st = "SAT"
    elif nsol: st = "inc"
    elif rc in (5, 137): st = "RES"
    else: st = "-"
    v = rd(n + ".veripb")
    ver = "-" if not v else "V" if "s VERIFIED" in v else "REJECTED" if ("Checking error" in v or "Verification error" in v) else "CHK?"
    t = re.search(r"TIME (\S+)", rd(n + ".time"))
    c = re.search(r"^stats: conflicts\s+(\d+)", se, re.M)
    d = dict(re.findall(r"(\w+)=([0-9.]+)", (re.search(r"^diag: pb (.*)$", se, re.M) or [None, ""])[1]))
    vt = re.search(r"VTIME (\S+)", rd(n + ".vtime"))
    size = sum(int(s) for s in (rd(n + ".pbpsize").strip(), rd(n + ".opbsize").strip()) if s.isdigit())
    complete = st in ("UNSAT", "OPT", "SAT") and (mode == "N" or ver == "V")
    return dict(st=st, ver=ver, t=float(t.group(1)) if t else None, conf=int(c.group(1)) if c else None,
                d=d, vt=float(vt.group(1)) if vt else None, size=size, complete=complete, obj=obj, rc=rc)


R = {(i, a, m): load(i, a, m) for i in ids for a in arms for m in "NP"}
print("# %s, %d instances, base %s" % (out, len(ids), base))
for m in "NP":
    have = [i for i in ids if all(R[(i, a, m)] for a in arms)]
    if not have: continue
    both = [i for i in have if all(R[(i, a, m)]["complete"] for a in arms)]
    print("\n## mode %s: %d instances run in every arm, %d complete in every arm" % (m, len(have), len(both)))
    print("arm\tcomplete\trejected\tres-stops\tconflicts(common)\ttime-ratio(common)\tproof-GB(common)\tcheck-s(common)\tanalyses\tlearned-share\tsignal\tconflicts(all)")
    for a in arms:
        rs = [R[(i, a, m)] for i in have]
        comp = sum(r["complete"] for r in rs)
        rej = sum(r["ver"] == "REJECTED" for r in rs)
        res = sum(r["st"] == "RES" for r in rs)
        conf = sum(R[(i, a, m)]["conf"] or 0 for i in both)
        ratios = [R[(i, a, m)]["t"] / max(R[(i, base, m)]["t"], 0.01) for i in both if R[(i, a, m)]["t"] and R[(i, base, m)]["t"]]
        gm = math.exp(sum(math.log(max(x, 1e-6)) for x in ratios) / len(ratios)) if ratios else float("nan")
        gb = sum(R[(i, a, m)]["size"] for i in both) / 1e9
        vt = sum(R[(i, a, m)]["vt"] or 0 for i in both)
        calls = sum(float(r["d"].get("calls", 0)) for r in rs)
        learned = sum(float(r["d"].get("learned", 0)) for r in rs)
        genuine = sum(float(r["d"].get("genuine", 0)) for r in rs)
        norow = sum(float(r["d"].get("norow_conflict", 0)) for r in rs)
        allc = sum(r["conf"] or 0 for r in rs)
        print("%s\t%d\t%d\t%d\t%d\t%.3f\t%.3f\t%.0f\t%d\t%.3f\t%.3f\t%d" % (
            a, comp, rej, res, conf, gm, gb, vt, calls, learned / calls if calls else 0,
            genuine / (calls - norow) if calls - norow > 0 else 0, allc))
    print("\ninstance\t" + "\t".join("%s:status,time,conflicts,obj,signal" % a for a in arms))
    for i in have:
        cells = []
        for a in arms:
            r = R[(i, a, m)]
            calls = float(r["d"].get("calls", 0)); norow = float(r["d"].get("norow_conflict", 0))
            sig = float(r["d"].get("genuine", 0)) / (calls - norow) if calls - norow > 0 else 0
            cells.append("%s%s,%.0f,%s,%s,%.2f" % (r["st"], "" if r["ver"] in "-V" else "!" + r["ver"], r["t"] or 0, r["conf"], r["obj"], sig))
        print(i + "\t" + "\t".join(cells))
