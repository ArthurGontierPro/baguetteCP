#!/usr/bin/env python3
"""D-0286 (M19-config-T17): the tables of the probe campaign (81 instances, arms off offb rootm root deg,
both modes, 300 s).

    python3 -I analyse.py OUT_DIR FZN_DIR instances.lst > tables.md

Ratios ARM / BASE as D-0283 (bench/tuning/diag/step1.py): geometric mean and 95 % bootstrap interval over
instances, on instances both arms complete; instructions per node on instances neither completes.
"""
import sys, os, math, pickle, statistics
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "diag"))
import runs as R
from step1 import gm, boot, pair_rows, ratios

ARMS = ["off", "offb", "rootm", "root", "deg"]


def med(v): return statistics.median(v) if v else float("nan")


def q(v, f="%.3g"):
    if not v: return "-"
    s = sorted(v); n = len(s)
    return (f + " [" + f + ", " + f + "]") % (med(s), s[n // 4], s[(3 * n) // 4])


def main(argv):
    out, fzn, lst = argv[1:4]
    rows = [l.rstrip("\n").split("\t") for l in open(lst) if l.strip() and not l.startswith("#")]
    fam = {r[0]: r[1] for r in rows}
    ids = [r[0] for r in rows]
    d = {}
    for i in ids:
        sense, objname = R.sense_of(os.path.join(fzn, i + ".baguette.fzn"))
        for a in ARMS:
            for m in "NP":
                n = os.path.join(out, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    d[(i, a, m)] = R.load(n, sense, objname)
    pickle.dump(d, open(os.path.join(out, "..", "probe.pkl"), "wb"))
    P = print
    P("# D-0286: the probe campaign\n")
    P("runs done: %d of %d.\n" % (len(d), 10 * len(ids)))
    rej = [k for k, r in d.items() if r["ver"] == "REJECTED"]
    P("REJECTED proofs: %s. VERIFIED: %d, check timed out or failed: %d.\n" % (
        ", ".join("%s.%s%s" % k for k in rej) or "none", sum(1 for r in d.values() if r["ver"] == "VERIFIED"),
        sum(1 for r in d.values() if r["ver"] == "UNCHECKED")))
    pairs = [("offb", "off", "off-b vs off (NOISE)"), ("rootm", "off", "root (main) vs off"),
             ("root", "off", "root (fixed) vs off"), ("deg", "off", "degree vs off"),
             ("deg", "offb", "degree vs off-b"), ("root", "rootm", "root (fixed) vs root (main)"),
             ("deg", "rootm", "degree vs root (main)")]
    for m, mode in (("N", "--no-proof"), ("P", "with proof")):
        P("## %s\n" % mode)
        P("| arm | complete | verified | probe CPU s | share of the run in the pass | failed literals | probed | budget hit | cap s | abandoned (where) | stopped in the pass |")
        P("|---|---|---|---|---|---|---|---|---|---|---|")
        for a in ARMS:
            rs = [d[(i, a, m)] for i in ids if (i, a, m) in d]
            pr = [r for r in rs if r["probe"]]
            ab = [r["probe"].get("abandoned_in", "") for r in pr if r["probe"].get("abandoned")]
            P("| %s | %d | %s | %s | %s | %s | %s | %d | %s | %d (%s) | %d |" % (
                a, sum(r["complete"] for r in rs),
                sum(1 for r in rs if r["complete"] and r["ver"] == "VERIFIED") if m == "P" else "-",
                q([r["probe"]["cpu"] for r in pr], "%.2f"),
                q([r["probe"]["cpu"] / r["t"] for r in pr if r["t"]], "%.3f"),
                q([r["probe"]["failed"] for r in pr], "%.0f"), q([r["probe"]["probed"] for r in pr], "%.0f"),
                sum(r["probe"]["budget_hit"] for r in pr),
                q([r["probe"]["cap"] for r in pr if "cap" in r["probe"]], "%.1f"),
                len(ab), ", ".join("%s %d" % (w, ab.count(w)) for w in sorted(set(ab))) or "-",
                sum(r["probe"]["stopped"] for r in pr)))
        P("\nBoth arms complete:\n")
        P("| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm | complete +/- |")
        P("|---|---|---|---|---|---|---|---|---|---|---|")
        for arm, base, lab in pairs:
            bc, bi = pair_rows(d, ids, base, arm, m)
            w, nd, ins, same = ratios(bc)
            ipn = [(y["ins"] / y["stats"]["nodes"]) / (x["ins"] / x["stats"]["nodes"]) for i, x, y in bc
                   if x["ins"] and y["ins"] and x["stats"].get("nodes") and y["stats"].get("nodes")]
            g = sum(1 for i in ids if (i, base, m) in d and (i, arm, m) in d and d[(i, arm, m)]["complete"]
                    and not d[(i, base, m)]["complete"])
            l = sum(1 for i in ids if (i, base, m) in d and (i, arm, m) in d and d[(i, base, m)]["complete"]
                    and not d[(i, arm, m)]["complete"])
            P("| %s | %d | %d | %.3f | %s | %.3f | %s | %.3f | %s | %.3f | +%d/-%d |" % (
                lab, len(bc), same, gm(w), boot(w), gm(ins), boot(ins), gm(nd), boot(nd), gm(ipn), g, l))
        P("\nNeither arm complete:\n")
        P("| pair | n | instr/node gm | 95 % | nodes reached gm | objective better/worse/same |")
        P("|---|---|---|---|---|---|")
        for arm, base, lab in pairs:
            bc, bi = pair_rows(d, ids, base, arm, m)
            ipn, nd, bw = [], [], [0, 0, 0]
            for i, x, y in bi:
                nx, ny = x["stats"].get("nodes"), y["stats"].get("nodes")
                if nx and ny and nx > 1 and ny > 1 and x["ins"] and y["ins"]:
                    ipn.append((y["ins"] / ny) / (x["ins"] / nx)); nd.append(ny / nx)
                if x["obj"] is not None or y["obj"] is not None:
                    v = R.better(x, y); bw[0 if v > 0 else 1 if v < 0 else 2] += 1
            P("| %s | %d | %.3f | %s | %.3f | %d/%d/%d |" % (lab, len(bi), gm(ipn), boot(ipn), gm(nd), *bw))
        P("\nSolved by off in under 20 s and by the arm (the easy instances, where D-0283 found the pass costing most of the run): instructions gm\n")
        for a in ("rootm", "root", "deg"):
            v = [d[(i, a, m)]["ins"] / d[(i, "off", m)]["ins"] for i in ids
                 if (i, a, m) in d and (i, "off", m) in d and d[(i, "off", m)]["complete"] and d[(i, a, m)]["complete"]
                 and d[(i, "off", m)]["t"] and d[(i, "off", m)]["t"] < 20 and d[(i, a, m)]["ins"] and d[(i, "off", m)]["ins"]]
            P("- %s: n=%d, gm %.3f %s" % (a, len(v), gm(v), boot(v)))
        P("\nPer instance (probe arms): failed literals and CPU of the pass, status and instructions against off\n")
        P("| instance | family | off status, wall | rootm failed, cpu, status, instr | root failed, cpu, status, instr | deg failed, cpu, status, instr |")
        P("|---|---|---|---|---|---|")
        for i in ids:
            x = d.get((i, "off", m))
            if not x: continue
            cells = []
            for a in ("rootm", "root", "deg"):
                y = d.get((i, a, m))
                if not y or not y["probe"]:
                    cells.append("-"); continue
                p = y["probe"]
                cells.append("%d, %.1f s, %s, %s" % (p["failed"], p["cpu"], y["status"],
                                                      "%.2f" % (y["ins"] / x["ins"]) if x["ins"] and y["ins"] else "-"))
            P("| %s | %s | %s, %.1f | %s |" % (i, fam[i], x["status"], x["t"] or 0, " | ".join(cells)))
        P("")


if __name__ == "__main__":
    main(sys.argv)
