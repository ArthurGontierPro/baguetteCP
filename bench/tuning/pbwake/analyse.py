#!/usr/bin/env python3
"""D-0300: the tables of the campaign and the coordinator's rule.

    python3 -I analyse.py OUT_DIR FZN_DIR a.lst b.lst > tables.md

Part A (a.lst, D-0287's 72): arms off, offb, pw (BAGUETTE_PB_WAKE=slack), pwt (pw with BAGUETTE_PRIORITY=two).
Part B (b.lst, D-0286's 81): arms off, offb, root (BAGUETTE_PROBE=root), yld (BAGUETTE_PROBE=yield, K = 300).
off and offb are the same runs in both parts on the 60 shared instances.

The rule (coordinator, 2026-11-30, as D-0287): against off, in BOTH modes, (1) no verified complete answer lost
beyond the off/off-b floor (losses <= max(gains, losses) of offb against off), and (2) on instances both solve a
geometric mean ratio of wall time or of instructions under 0.97 with its 95 % bootstrap interval excluding 1.
"""
import sys, os, math, statistics, re
from collections import defaultdict
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "diag"))
import runs as R
from step1 import gm, boot, pair_rows, ratios

P = print


def bootv(v, n=4000, seed=300):
    import random
    if len(v) < 5: return None
    rnd = random.Random(seed); L = [math.log(x) for x in v]; k = len(L); g = []
    for _ in range(n): g.append(math.exp(sum(L[rnd.randrange(k)] for _ in range(k)) / k))
    g.sort()
    return g[int(0.025 * n)], g[int(0.975 * n) - 1]


def verified(r, m):
    return r["complete"] and (m == "N" or r["ver"] == "VERIFIED")


def ids_of(p):
    return [l.split("\t")[0].strip() for l in open(p) if l.strip() and not l.startswith("#")]


def q(v):
    if not v: return "-"
    v = sorted(v); k = len(v)
    return "%.3f [%.3f, %.3f]" % (statistics.median(v), v[k // 4], v[(3 * k) // 4])


def part(d, out, ids, arms, pairs, title, rule_arms, probe):
    P("# %s\n" % title)
    verdict = defaultdict(dict)
    for m, mode in (("N", "--no-proof"), ("P", "with proof")):
        P("## %s\n" % mode)
        P("| arm | complete | verified | verified +/- vs off | learned_pb runs/node (median) |%s" %
          (" pass CPU s, median [q1, q3] | yield stop hit | failed literals, median |" if probe else ""))
        P("|---|---|---|---|---|%s" % ("---|---|---|" if probe else ""))
        floor = 0
        for a in arms:
            rs = [(i, d[(i, a, m)]) for i in ids if (i, a, m) in d]
            g = sum(1 for i, r in rs if (i, "off", m) in d and verified(r, m) and not verified(d[(i, "off", m)], m))
            l = sum(1 for i, r in rs if (i, "off", m) in d and not verified(r, m) and verified(d[(i, "off", m)], m))
            if a == "offb": floor = max(g, l)
            verdict[a][m + "_gl"] = (g, l)
            lp = [r["fam"]["learned_pb"][1] for i, r in rs if "learned_pb" in r["fam"]]
            row = "| %s | %d | %s | +%d / -%d | %s |" % (
                a, sum(r["complete"] for i, r in rs), sum(1 for i, r in rs if verified(r, "P")) if m == "P" else "-",
                g, l, "%.1f (n=%d)" % (statistics.median(lp), len(lp)) if lp else "-")
            if probe:
                pr = [r["probe"] for i, r in rs if r["probe"]]
                yh = sum(1 for i, r in rs if r.get("yield_hit"))
                row += " %s | %s | %s |" % (q([p["cpu"] for p in pr]) if pr else "-", yh if pr else "-",
                                            "%.0f" % statistics.median([p["failed"] for p in pr]) if pr else "-")
            P(row)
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
        if probe:
            easy = [i for i in ids if (i, "off", m) in d and d[(i, "off", m)]["complete"] and d[(i, "off", m)]["t"]
                    and d[(i, "off", m)]["t"] < 20]
            P("\nInstances off solves in under 20 s (%d): the share of the run in the pass, and against off "
              "(instances the arm completes too):\n" % len(easy))
            P("| arm | share of the run in the pass, median [q1, q3] | n both | wall gm | instr gm | nodes gm |")
            P("|---|---|---|---|---|---|")
            for a in [x for x in arms if x not in ("off", "offb")] + ["offb"]:
                sh = [d[(i, a, m)]["probe"]["cpu"] / d[(i, a, m)]["t"] for i in easy if (i, a, m) in d
                      and d[(i, a, m)]["probe"] and d[(i, a, m)]["t"]]
                bc = [(i, d[(i, "off", m)], d[(i, a, m)]) for i in easy if (i, a, m) in d and d[(i, a, m)]["complete"]]
                w, nd, ins, same = ratios(bc)
                P("| %s | %s | %d | %.3f | %.3f | %.3f |" % (a, q(sh), len(bc), gm(w), gm(ins), gm(nd)))
        P("")
    P("## The rule (coordinator, 2026-11-30)\n")
    P("| arm | lost beyond the floor? (N, P) | wall gm [95 %] N | instr gm [95 %] N | wall gm [95 %] P | instr gm [95 %] P | candidate |")
    P("|---|---|---|---|---|---|---|")
    for a in rule_arms:
        v = verdict[a]; ok = True; cells = []; lost = []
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
    P("")


def main(argv):
    out, fzn, la, lb = argv[1:5]
    A, B = ids_of(la), ids_of(lb)
    d = {}
    for i in sorted(set(A) | set(B)):
        sense, objname = R.sense_of(os.path.join(fzn, i + ".baguette.fzn"))
        for a in ("off", "offb", "pw", "pwt", "root", "yld"):
            for m in "NP":
                n = os.path.join(out, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    r = R.load(n, sense, objname)
                    err = open(n + ".stderr", errors="replace").read() if os.path.exists(n + ".stderr") else ""
                    r["yield_hit"] = "yield_hit=true" in err
                    d[(i, a, m)] = r
    P("# D-0300: the campaign\n")
    P("runs done: %d.\n" % len(d))
    rej = [k for k, r in d.items() if r["ver"] == "REJECTED"]
    P("REJECTED proofs: %s. VERIFIED: %d, check timed out or failed: %d.\n" % (
        ", ".join("%s.%s%s" % k for k in rej) or "none", sum(1 for r in d.values() if r["ver"] == "VERIFIED"),
        sum(1 for r in d.values() if r["ver"] == "UNCHECKED")))
    gb = 0
    for f in os.listdir(out):
        if f.endswith(".pbpsize") or f.endswith(".opbsize"):
            t = open(os.path.join(out, f)).read().strip()
            if t.isdigit(): gb += int(t)
    P("Proof written (.pbp + .opb, every one deleted after its check): %.2f TB.\n" % (gb / 1e12))
    part(d, out, A, ["off", "offb", "pw", "pwt"],
         [("offb", "off", "off-b vs off (NOISE)"), ("pw", "off", "slack vs off"), ("pwt", "off", "slack+two vs off"),
          ("pwt", "pw", "slack+two vs slack")],
         "Part A: the learned PB row's wake, BAGUETTE_PB_WAKE=slack (%d instances)" % len(A), ["pw", "pwt"], False)
    part(d, out, B, ["off", "offb", "root", "yld"],
         [("offb", "off", "off-b vs off (NOISE)"), ("root", "off", "root vs off"), ("yld", "off", "yield vs off"),
          ("yld", "root", "yield vs root")],
         "Part B: probing with the yield stop, BAGUETTE_PROBE=yield, K = 300 (%d instances)" % len(B),
         ["root", "yld"], True)


if __name__ == "__main__":
    main(sys.argv)
