#!/usr/bin/env python3
"""D-0283 (M19-config-T12) step 2: the diag campaign (60 instances, arms off offb root rec cls prb, both
modes, 300 s, BAGUETTE_DIAG=1 and BAGUETTE_PROBE_STATS=1 in every arm), what each switch DOES per instance.

    python3 -I step2.py OUT_DIR FZN_DIR instances.lst > step2.md
"""
import sys, os, math, pickle, statistics
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runs as R
from step1 import gm, dist, boot, pair_rows, ratios

ARMS = ["off", "offb", "root", "rec", "cls", "prb"]
CL = ["cheap", "row", "learned_row", "global"]


def med(v): return statistics.median(v) if v else float("nan")


def q(v):
    if not v: return "-"
    s = sorted(v); n = len(s)
    return "%.3g [%.3g, %.3g]" % (med(s), s[n // 4], s[(3 * n) // 4])


def main(argv):
    out, fzn, lst = argv[1:4]
    rows = [l.rstrip("\n").split("\t") for l in open(lst) if l.strip() and not l.startswith("#")]
    fam = {r[0]: r[1] for r in rows}; grp = {r[0]: r[2] for r in rows}
    ids = [r[0] for r in rows]
    d = {}
    for i in ids:
        z = os.path.join(fzn, i + ".baguette.fzn")
        sense, objname = R.sense_of(z)
        for a in ARMS:
            for m in "NP":
                n = os.path.join(out, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    d[(i, a, m)] = R.load(n, sense, objname)
    pickle.dump(d, open(os.path.join(out, "..", "diag.pkl"), "wb"))
    P = print
    P("# D-0283 step 2: the diag campaign\n")
    P("runs done: %d of %d. Ratios ARM / BASE as step 1 (median | [q1, q3] | gm | >1.2 | <0.8 | n).\n" % (len(d), 12 * len(ids)))
    rej = [k for k, r in d.items() if r["ver"] == "REJECTED"]
    P("REJECTED proofs: %s. Checks VERIFIED: %d, unchecked or timed out: %d.\n" % (
        ", ".join("%s.%s%s" % k for k in rej) or "none", sum(1 for r in d.values() if r["ver"] == "VERIFIED"),
        sum(1 for r in d.values() if r["ver"] == "UNCHECKED")))
    pairs = [("offb", "off", "off-b vs off (NOISE)"), ("root", "off", "root vs off"), ("rec", "off", "rec vs off"),
             ("rec", "offb", "rec vs off-b"), ("cls", "off", "classes vs off"), ("cls", "offb", "classes vs off-b"),
             ("prb", "off", "probe vs off"), ("prb", "offb", "probe vs off-b")]
    for m, mode in (("N", "--no-proof"), ("P", "with proof")):
        P("## %s\n" % mode)
        P("| arm | complete | of which verified |")
        P("|---|---|---|")
        for a in ARMS:
            rs = [d[(i, a, m)] for i in ids if (i, a, m) in d]
            P("| %s | %d | %s |" % (a, sum(r["complete"] for r in rs),
                                     sum(1 for r in rs if r["complete"] and r["ver"] == "VERIFIED") if m == "P" else "-"))
        P("\nBoth arms complete:\n")
        P("| pair | n | same tree | wall gm | 95 % | instr gm | 95 % | nodes gm | 95 % | instr/node gm |")
        P("|---|---|---|---|---|---|---|---|---|---|")
        for arm, base, lab in pairs:
            bc, bi = pair_rows(d, ids, base, arm, m)
            w, nd, ins, same = ratios(bc)
            ipn = [(y["ins"] / y["stats"]["nodes"]) / (x["ins"] / x["stats"]["nodes"]) for i, x, y in bc
                   if x["ins"] and y["ins"] and x["stats"].get("nodes") and y["stats"].get("nodes")]
            P("| %s | %d | %d | %.3f | %s | %.3f | %s | %.3f | %s | %.3f |" % (
                lab, len(bc), same, gm(w), boot(w), gm(ins), boot(ins), gm(nd), boot(nd), gm(ipn)))
        P("\nNeither arm complete (instructions per node, nodes reached):\n")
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
        P("")

        # ---------------- minimisation
        P("### Minimisation, what the rule does (diag: minimise), per instance with >= 100 learned clauses\n")
        P("| arm | n | width before (lits/clause) | shortened share | removed per clause | removed share of lits | minimise CPU s | CPU share of wall | learned LBD<=6 share | width>=16 share |")
        P("|---|---|---|---|---|---|---|---|---|---|")
        for a in ("off", "root", "rec"):
            wb, sh, rp, rs, cpu, cs, lk, w16 = [], [], [], [], [], [], [], []
            for i in ids:
                r = d.get((i, a, m))
                if not r or "minimise" not in r["diag"]: continue
                g = r["diag"]["minimise"]
                c = g.get("clauses", 0)
                if c < 100: continue
                wb.append(g["lits"] / c); sh.append(g["shortened"] / c)
                rp.append((g["root"] + g["rec"]) / c); rs.append((g["root"] + g["rec"]) / max(1, g["lits"]))
                cpu.append(g["cpu"])
                if r["t"]: cs.append(g["cpu"] / r["t"])
                tot = sum(r["lbd"].values())
                if tot: lk.append(sum(v for k, v in r["lbd"].items() if k <= 6) / tot)
                tw = sum(r["width"].values())
                if tw: w16.append(sum(v for k, v in r["width"].items() if k >= 16) / tw)
            P("| %s | %d | %s | %s | %s | %s | %s | %s | %s | %s |" % (a, len(wb), q(wb), q(sh), q(rp), q(rs), q(cpu), q(cs), q(lk), q(w16)))
        P("\nPer instance, rec against off (both complete or both not): the share of literals removed against the instructions ratio\n")
        P("| instance | family | removed share | shortened share | rec CPU share | status off / rec | wall off / rec | instr ratio | nodes ratio |")
        P("|---|---|---|---|---|---|---|---|---|")
        for i in ids:
            x, y = d.get((i, "off", m)), d.get((i, "rec", m))
            if not x or not y or "minimise" not in y["diag"]: continue
            g = y["diag"]["minimise"]
            if g.get("clauses", 0) < 100: continue
            nx, ny = x["stats"].get("nodes"), y["stats"].get("nodes")
            P("| %s | %s | %.3f | %.3f | %.3f | %s / %s | %.1f / %.1f | %s | %s |" % (
                i, fam[i], (g["root"] + g["rec"]) / max(1, g["lits"]), g["shortened"] / g["clauses"],
                g["cpu"] / y["t"] if y["t"] else 0, x["status"], y["status"], x["t"] or 0, y["t"] or 0,
                "%.2f" % (y["ins"] / x["ins"]) if x["ins"] and y["ins"] else "-", "%.2f" % (ny / nx) if nx and ny else "-"))
        P("")

        # ---------------- probe
        P("### Probing, what the pass does (probe: census), every instance\n")
        P("| instance | family | candidates | probed | failed | passes | runs | CPU s | budget hit | status off / prb | wall off / prb | instr ratio | nodes ratio |")
        P("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
        fl, nf = [], []
        for i in ids:
            x, y = d.get((i, "off", m)), d.get((i, "prb", m))
            if not x or not y or not y["probe"]: continue
            p = y["probe"]
            ir = y["ins"] / x["ins"] if x["ins"] and y["ins"] else None
            if x["complete"] and y["complete"] and ir: (fl if p["failed"] else nf).append((ir, p["cpu"] / max(0.01, y["t"] or 1)))
            nx, ny = x["stats"].get("nodes"), y["stats"].get("nodes")
            P("| %s | %s | %d | %d | %d | %d | %d | %.2f | %s | %s / %s | %.1f / %.1f | %s | %s |" % (
                i, fam[i], p["candidates"], p["probed"], p["failed"], p["passes"], p["runs"], p["cpu"],
                "yes" if p["budget_hit"] else "no", x["status"], y["status"], x["t"] or 0, y["t"] or 0,
                "%.2f" % ir if ir else "-", "%.2f" % (ny / nx) if nx and ny else "-"))
        P("\nBoth complete: with a failed literal n=%d instr gm %.3f, probe CPU share of the run median %.3f; without n=%d instr gm %.3f, CPU share %.3f\n" % (
            len(fl), gm([a for a, b in fl]), med([b for a, b in fl]), len(nf), gm([a for a, b in nf]), med([b for a, b in nf])))

        # ---------------- classes
        P("### Cost classes, propagator runs per node (diag: classes, engine classes with the arity rule)\n")
        P("| class | off runs/node (median) | classes runs/node (median) | ratio gm | eff share off -> classes (median) | n |")
        P("|---|---|---|---|---|---|")
        for c in CL:
            ro, rc, rt, eo, ec = [], [], [], [], []
            for i in ids:
                x, y = d.get((i, "off", m)), d.get((i, "cls", m))
                if not x or not y or "classes" not in x["diag"] or "classes" not in y["diag"]: continue
                gx, gy = x["diag"]["classes"], y["diag"]["classes"]
                if gx["nodes"] < 2 or gy["nodes"] < 2 or gx[c + "_runs"] == 0: continue
                a, b = gx[c + "_runs"] / gx["nodes"], gy[c + "_runs"] / gy["nodes"]
                ro.append(a); rc.append(b)
                if b > 0: rt.append(b / a)
                eo.append(gx[c + "_eff"] / gx[c + "_runs"]); ec.append(gy[c + "_eff"] / max(1, gy[c + "_runs"]))
            P("| %s | %s | %s | %.3f | %.3f -> %.3f | %d |" % (c, q(ro), q(rc), gm(rt), med(eo), med(ec), len(ro)))
        P("\nPer instance, classes against off: global runs per node, cheap runs per node, instructions per node, nodes\n")
        P("| instance | family | global runs/node off -> cls | cheap runs/node off -> cls | instr/node ratio | status off / cls | instr ratio | nodes ratio |")
        P("|---|---|---|---|---|---|---|---|")
        for i in ids:
            x, y = d.get((i, "off", m)), d.get((i, "cls", m))
            if not x or not y or "classes" not in x["diag"] or "classes" not in y["diag"]: continue
            gx, gy = x["diag"]["classes"], y["diag"]["classes"]
            if gx["nodes"] < 2 or gy["nodes"] < 2 or not x["ins"] or not y["ins"]: continue
            P("| %s | %s | %.1f -> %.1f | %.0f -> %.0f | %.2f | %s / %s | %.2f | %.2f |" % (
                i, fam[i], gx["global_runs"] / gx["nodes"], gy["global_runs"] / gy["nodes"], gx["cheap_runs"] / gx["nodes"],
                gy["cheap_runs"] / gy["nodes"], (y["ins"] / gy["nodes"]) / (x["ins"] / gx["nodes"]), x["status"], y["status"],
                y["ins"] / x["ins"], gy["nodes"] / gx["nodes"]))
        P("")


if __name__ == "__main__":
    main(sys.argv)
