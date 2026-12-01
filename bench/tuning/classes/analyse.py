#!/usr/bin/env python3
"""D-0287 (M19-config-T16): the tables of the classes campaign (72 instances, arms off offb cls two new, both
modes, 300 s) and the coordinator's rule for a default candidate.

    python3 -I analyse.py OUT_DIR FZN_DIR instances.lst > tables.md

The rule (coordinator, 2026-11-30): against off, in BOTH modes, (1) no verified complete answer lost beyond the
off/off-b floor (losses <= max(gains, losses) of offb against off), and (2) on instances both solve a geometric
mean ratio of wall time or of instructions under 0.97 with its 95 % bootstrap interval excluding 1.
"""
import sys, os, math, pickle, statistics
from collections import defaultdict
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "diag"))
import runs as R
from step1 import gm, boot, pair_rows, ratios

ARMS = ["off", "offb", "cls", "two", "new"]
CL = ["cheap", "row", "learned_row", "global"]


def bootv(v, n=4000, seed=287):
    import random
    if len(v) < 5: return None
    rnd = random.Random(seed); L = [math.log(x) for x in v]; k = len(L); g = []
    for _ in range(n): g.append(math.exp(sum(L[rnd.randrange(k)] for _ in range(k)) / k))
    g.sort()
    return g[int(0.025 * n)], g[int(0.975 * n) - 1]


def verified(r, m):
    return r["complete"] and (m == "N" or r["ver"] == "VERIFIED")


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
    pickle.dump(d, open(os.path.join(out, "..", "classes.pkl"), "wb"))
    P = print
    P("# D-0287: the classes campaign\n")
    P("runs done: %d of %d.\n" % (len(d), 10 * len(ids)))
    rej = [k for k, r in d.items() if r["ver"] == "REJECTED"]
    P("REJECTED proofs: %s. VERIFIED: %d, check timed out or failed: %d.\n" % (
        ", ".join("%s.%s%s" % k for k in rej) or "none", sum(1 for r in d.values() if r["ver"] == "VERIFIED"),
        sum(1 for r in d.values() if r["ver"] == "UNCHECKED")))
    pairs = [("offb", "off", "off-b vs off (NOISE)"), ("cls", "off", "classes vs off"), ("two", "off", "two vs off"),
             ("new", "off", "new vs off"), ("two", "offb", "two vs off-b"), ("new", "offb", "new vs off-b"),
             ("two", "cls", "two vs classes")]
    verdict = defaultdict(dict)
    for m, mode in (("N", "--no-proof"), ("P", "with proof")):
        P("## %s\n" % mode)
        P("| arm | complete | verified | gained / lost vs off (verified) | learned_pb runs/node (median) | eff/node (median) |")
        P("|---|---|---|---|---|---|")
        floor = None
        for a in ARMS:
            rs = [(i, d[(i, a, m)]) for i in ids if (i, a, m) in d]
            g = sum(1 for i, r in rs if (i, "off", m) in d and verified(r, m) and not verified(d[(i, "off", m)], m))
            l = sum(1 for i, r in rs if (i, "off", m) in d and not verified(r, m) and verified(d[(i, "off", m)], m))
            if a == "offb": floor = max(g, l)
            verdict[a][m + "_gl"] = (g, l)
            lp = [r["fam"]["learned_pb"][1] for i, r in rs if "learned_pb" in r["fam"]]
            le = [r["fam"]["learned_pb"][2] for i, r in rs if "learned_pb" in r["fam"]]
            P("| %s | %d | %s | +%d / -%d | %s | %s |" % (
                a, sum(r["complete"] for i, r in rs), sum(1 for i, r in rs if verified(r, "P")) if m == "P" else "-",
                g, l, "%.1f (n=%d)" % (statistics.median(lp), len(lp)) if lp else "-",
                "%.3f" % statistics.median(le) if le else "-"))
        verdict["floor"][m] = floor
        P("\nnoise floor (verified answers, max of off-b's gains and losses against off): %d\n" % floor)
        P("Both arms complete:\n")
        P("| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm |")
        P("|---|---|---|---|---|---|---|---|---|---|")
        for arm, base, lab in pairs:
            bc, bi = pair_rows(d, ids, base, arm, m)
            w, nd, ins, same = ratios(bc)
            ipn = [(y["ins"] / y["stats"]["nodes"]) / (x["ins"] / x["stats"]["nodes"]) for i, x, y in bc
                   if x["ins"] and y["ins"] and x["stats"].get("nodes") and y["stats"].get("nodes")]
            P("| %s | %d | %d | %.3f | %s | %.3f | %s | %.3f | %s | %.3f |" % (
                lab, len(bc), same, gm(w), boot(w), gm(ins), boot(ins), gm(nd), boot(nd), gm(ipn)))
            if base == "off":
                verdict[arm][m + "_w"] = (gm(w), bootv(w)); verdict[arm][m + "_i"] = (gm(ins), bootv(ins))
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
        P("\nPropagator runs per node by cost class (diag: classes), ratio gm against off:\n")
        P("| arm | n | cheap | row | learned_row | global | instr per node, global >= 1 run/node | instr per node, no global |")
        P("|---|---|---|---|---|---|---|---|")
        for a in ARMS[1:]:
            rc = defaultdict(list); gsplit = ([], [])
            for i in ids:
                x, y = d.get((i, "off", m)), d.get((i, a, m))
                if not x or not y or "classes" not in x["diag"] or "classes" not in y["diag"]: continue
                gx, gy = x["diag"]["classes"], y["diag"]["classes"]
                if gx["nodes"] < 2 or gy["nodes"] < 2: continue
                for c in CL:
                    if gx[c + "_runs"] > 0 and gy[c + "_runs"] > 0:
                        rc[c].append((gy[c + "_runs"] / gy["nodes"]) / (gx[c + "_runs"] / gx["nodes"]))
                if x["ins"] and y["ins"] and not (x["complete"] and y["complete"]):
                    k = 0 if gx["global_runs"] / gx["nodes"] >= 1 else 1
                    gsplit[k].append((y["ins"] / gy["nodes"]) / (x["ins"] / gx["nodes"]))
            P("| %s | %d | %s | %.3f (%d) | %.3f (%d) |" % (
                a, len(rc["cheap"]), " | ".join("%.3f" % gm(rc[c]) if rc[c] else "-" for c in CL),
                gm(gsplit[0]), len(gsplit[0]), gm(gsplit[1]), len(gsplit[1])))
        P("")
    P("## The rule (coordinator, 2026-11-30)\n")
    P("| arm | lost beyond the floor? (N, P) | wall gm [95 %] N | instr gm [95 %] N | wall gm [95 %] P | instr gm [95 %] P | candidate |")
    P("|---|---|---|---|---|---|---|")
    for a in ("cls", "two", "new"):
        v = verdict[a]; ok = True; cells = []
        lost = []
        for m in "NP":
            g, l = v[m + "_gl"]; okl = l <= verdict["floor"][m]; ok = ok and okl
            lost.append("%s -%d (floor %d)" % ("ok" if okl else "FAILS", l, verdict["floor"][m]))
            okm = False
            for key in ("_w", "_i"):
                g_, ci = v[m + key]
                if g_ < 0.97 and ci and ci[1] < 1.0: okm = True
            ok = ok and okm
        for m in "NP":
            for key in ("_w", "_i"):
                g_, ci = v[m + key]
                cells.append("%.3f [%s]" % (g_, "%.3f, %.3f" % ci if ci else "-"))
        P("| %s | %s | %s | %s |" % (a, "; ".join(lost), " | ".join(cells), "YES" if ok else "no"))


if __name__ == "__main__":
    main(sys.argv)
