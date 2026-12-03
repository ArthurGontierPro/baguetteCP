#!/usr/bin/env python3
"""D-0304 (agent-pbwake): compare5's analyse.py (D-0301, agent-compare), the same rule and measures, for one arm:
BAGUETTE_REIF_ROWS=clauses against off (BAGUETTE_REIF_ROWS=bigm), with an off-b noise floor. Added: the learned PB rows'
runs per node (--stats' `learned_pb` line of off's run) against slack's gain, by bins; rec+two's additivity removed.

    analyse.py HELDOUT.lst CHALLENGE_DIR

The rule (README, D-0301 section 2), the same measures as D-0294: for an arm X against off, in each mode
 (1) net verified complete answers; the floor is |net(offb against off)|;
 (2) on instances both complete: geometric-mean ratio X/off of solve time and of instructions, 95 % bootstrap interval;
 (3) on optimisation instances neither completes: X's share of wins on the best objective; WORSE iff below offb's
     share by more than 0.03;
 (4) exit 5 (heap budget) and rc 137 (memory scope); WORSE iff X's count exceeds off's by more than |offb - off|;
 (5) with proof: VERIFIED / unverified / REJECTED, veripb time and proof size ratios on commonly verified instances;
     WORSE iff a REJECTED proof, or the veripb time interval entirely above 1, or more unverified than off beyond
     |unverified(offb) - unverified(off)|.
 X is a CANDIDATE DEFAULT iff in BOTH modes: (1) net >= -floor; (2) time ratio < 0.97 with its interval's upper end
 below 1; and not WORSE on (3), (4), (5)."""
import os, re, sys, glob, math, random
from collections import Counter, defaultdict
sys.path.insert(0, "/cluster/arthur/baguette-results/compare/tools")
import arms_compare as ac
from analyse import load_run, sense_of

OUT = "/scratch/arthur/reif/ho/out"
FZN = "/scratch/arthur/compare2/fzn"
ARMS = ["off", "offb", "cl", "clr"]
NAMES = {"off": "bigm", "offb": "bigm-b", "cl": "clauses", "clr": "clauses+rung"}
LPB = re.compile(r"^stats: learned_pb\s+(\d+) inst\s+([\d.]+) runs/node", re.M)


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def gm_ci(rs, seed=301):
    if not rs:
        return None
    lg = [math.log(r) for r in rs]
    g = math.exp(sum(lg) / len(lg))
    rnd = random.Random(seed); bs = []
    for _ in range(2000):
        s = [lg[rnd.randrange(len(lg))] for _ in lg]
        bs.append(math.exp(sum(s) / len(s)))
    bs.sort()
    return g, bs[49], bs[1949], len(rs)


def fmt(c):
    return "-" if not c else "%.3f [%.3f, %.3f] n=%d" % c


def main(argv):
    rows = [l.rstrip("\n").split("\t") for l in open(argv[1]) if l.strip() and not l.startswith("#")]
    fam = {r[0]: r[1] for r in rows}
    kind = {}
    for p in glob.glob(os.path.join(argv[2], "20*.lst")):
        for l in open(p):
            if l.startswith("#"): continue
            f = l.rstrip("\n").split("\t")
            if len(f) >= 6: kind[f[0]] = f[5]
    data = {}; extra = {}
    for i in fam:
        sense, objname = sense_of(os.path.join(FZN, i + ".baguette.fzn"))
        for a in ARMS:
            for m in "NP":
                n = os.path.join(OUT, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    data[(i, a, m)] = load_run(n, sense, objname, m == "N")
                    perf = re.search(r"^(\d+),,instructions", rd(n + ".perf"), re.M)
                    rc = rd(n + ".exit").strip()
                    lp = LPB.search(rd(n + ".stderr"))
                    nd = re.search(r"^stats: nodes\s+(\d+)", rd(n + ".stderr"), re.M)
                    extra[(i, a, m)] = dict(ins=int(perf.group(1)) if perf else None,
                                            rc=int(rc) if rc.lstrip("-").isdigit() else None,
                                            lpb=(int(lp.group(1)), float(lp.group(2))) if lp else (0, 0.0),
                                            nodes=int(nd.group(1)) if nd else None)
    ids = {m: sorted(i for i in fam if all((i, a, m) in data for a in ARMS)) for m in "NP"}
    print("runs done %d of %d; instances with the four arms: N %d, P %d" % (len(data), 8 * len(fam), len(ids["N"]), len(ids["P"])))
    print("proof bytes written (.pbp + .opb): %.3f TB" % (sum(r["bytes"] for r in data.values()) / 1e12))
    cand = defaultdict(list); summ = {}
    for m, mode in (("N", "--no-proof"), ("P", "with proof")):
        I = ids[m]
        if not I: continue
        print("\n## %s (%d instances)\n" % (mode, len(I)))
        print("| arm | complete | verified | incumbent only | share vs off | wins/losses | (1) complete +/- | net |")
        print("|---|---|---|---|---|---|---|---|")
        res = {}
        for a in ARMS:
            rs = [data[(i, a, m)] for i in I]
            ca = sum(1 for r in rs if ac.complete(dict(r, trust=True)))
            cv = sum(1 for r in rs if ac.complete(r))
            inc = sum(1 for r in rs if ac.has_value(r) and not ac.complete(r))
            sc = 0.0; w = l = 0; g = []; lo = []
            for i in I:
                x, y = data[(i, "off", m)], data[(i, a, m)]
                v = ac.verdict(x, y); sc += (1 + v) / 2; w += v > 0; l += v < 0
                if ac.complete(y) and not ac.complete(x): g.append(i)
                if ac.complete(x) and not ac.complete(y): lo.append(i)
            res[a] = dict(share=sc / len(I), g=g, lo=lo, net=len(g) - len(lo))
            print("| %s | %d | %s | %d | %.3f | %d+/%d- | +%d/-%d | %+d |" % (NAMES[a], ca, cv if m == "P" else "-", inc,
                  sc / len(I), w, l, len(g), len(lo), len(g) - len(lo)))
        floor = abs(res["offb"]["net"])
        print("\nfloor |net(off-b)| = %d" % floor)
        print("\n(2) both complete: geometric-mean ratio arm/off, 95 %% bootstrap interval\n")
        print("| arm | solve time | instructions |")
        print("|---|---|---|")
        r2 = {}; lt = {}
        for a in ARMS[1:]:
            tr = []; ir = []; lt[a] = {}
            for i in I:
                x, y = data[(i, "off", m)], data[(i, a, m)]
                if ac.complete(x) and ac.complete(y) and x["t"] and y["t"]:
                    q = max(y["t"], 0.05) / max(x["t"], 0.05); tr.append(q); lt[a][i] = math.log(q)
                    ex, ey = extra[(i, "off", m)]["ins"], extra[(i, a, m)]["ins"]
                    if ex and ey: ir.append(ey / ex)
            r2[a] = gm_ci(tr)
            print("| %s | %s | %s |" % (NAMES[a], fmt(r2[a]), fmt(gm_ci(ir))))
        print("\n(2') neither completes: instructions per node, arm/off (added in D-0304, not part of the rule)\n")
        for a in ARMS[1:]:
            ipn = []
            for i in I:
                x, y = data[(i, "off", m)], data[(i, a, m)]
                ex, ey = extra[(i, "off", m)], extra[(i, a, m)]
                if not ac.complete(x) and not ac.complete(y) and ex["ins"] and ey["ins"] and ex["nodes"] and ey["nodes"] \
                        and ex["nodes"] > 1 and ey["nodes"] > 1:
                    ipn.append((ey["ins"] / ey["nodes"]) / (ex["ins"] / ex["nodes"]))
            print("- %s: %s" % (NAMES[a], fmt(gm_ci(ipn))))
        print("\n(3) optimisation instances neither completes: share of wins on the best objective at 300 s\n")
        print("| arm | instances | wins/losses/ties | share |")
        print("|---|---|---|---|")
        r3 = {}
        for a in ARMS[1:]:
            w = l = t = 0
            for i in I:
                x, y = data[(i, "off", m)], data[(i, a, m)]
                if x["obj"] == "-" or ac.complete(x) or ac.complete(y): continue
                v = ac.verdict(x, y); w += v > 0; l += v < 0; t += v == 0
            n = w + l + t
            r3[a] = (w + 0.5 * t) / n if n else 0.5
            print("| %s | %d | %d/%d/%d | %.3f |" % (NAMES[a], n, w, l, t, r3[a]))
        print("\n(4) stops on resources\n")
        print("| arm | exit 5 (heap budget) | rc 137 (memory scope) | outer timeout rc 124 |")
        print("|---|---|---|---|")
        r4 = {}
        for a in ARMS:
            c = Counter(extra[(i, a, m)]["rc"] for i in I)
            r4[a] = c[5] + c[137]
            print("| %s | %d | %d | %d |" % (NAMES[a], c[5], c[137], c[124]))
        r5 = {}; unv = {}
        if m == "P":
            print("\n(5) proofs\n")
            print("| arm | complete answers | VERIFIED | unverified | REJECTED | veripb time ratio | proof size ratio |")
            print("|---|---|---|---|---|---|---|")
            for a in ARMS:
                rs = [data[(i, a, m)] for i in I if ac.complete(dict(data[(i, a, m)], trust=True))]
                c = Counter(r["verdict"] for r in rs)
                unv[a] = len(rs) - c["VERIFIED"] - c["REJECTED"]
                vt = []; sz = []
                if a != "off":
                    for i in I:
                        x, y = data[(i, "off", m)], data[(i, a, m)]
                        if ac.complete(x) and ac.complete(y) and x["vtime"] and y["vtime"]:
                            vt.append(max(y["vtime"], 0.05) / max(x["vtime"], 0.05))
                            if x["bytes"] and y["bytes"]: sz.append(y["bytes"] / x["bytes"])
                r5[a] = dict(rej=c["REJECTED"], vt=gm_ci(vt))
                print("| %s | %d | %d | %d | %d | %s | %s |" % (NAMES[a], len(rs), c["VERIFIED"], unv[a], c["REJECTED"],
                      fmt(r5[a]["vt"]) if a != "off" else "", fmt(gm_ci(sz)) if a != "off" else ""))
        print("\ncomplete answers gained (+) and lost (-) against off:")
        for a in ARMS[1:]:
            d = res[a]
            print("- %s: %s" % (NAMES[a], "; ".join(["+%s (%s, %s)" % (i, fam[i], kind.get(i, "?")) for i in d["g"]] +
                                                   ["-%s (%s, %s)" % (i, fam[i], kind.get(i, "?")) for i in d["lo"]]) or "none"))
        for a in ("cl", "clr"):
            c1 = res[a]["net"] >= -floor
            c2 = bool(r2[a]) and r2[a][0] < 0.97 and r2[a][2] < 1.0
            w3 = r3[a] < r3["offb"] - 0.03
            w4 = r4[a] - r4["off"] > abs(r4["offb"] - r4["off"])
            w5 = False
            if m == "P":
                w5 = r5[a]["rej"] > 0 or (bool(r5[a]["vt"]) and r5[a]["vt"][1] > 1.0) or (unv[a] - unv["off"] > abs(unv["offb"] - unv["off"]))
            ok = c1 and c2 and not (w3 or w4 or w5)
            cand[a].append(ok)
            summ[(a, m)] = (res[a]["net"], r2[a], r3[a])
            print("\nrule, %s, %s: (1) net %+d, floor %d [%s]; (2) time %s [%s]; (3) share %.3f against off-b %.3f [%s]; (4) %d against %d [%s]%s => %s" % (
                NAMES[a], mode, res[a]["net"], floor, "ok" if c1 else "FAILS", fmt(r2[a]), "ok" if c2 else "FAILS", r3[a], r3["offb"],
                "WORSE" if w3 else "ok", r4[a], r4["off"], "WORSE" if w4 else "ok",
                ("; (5) %s" % ("WORSE" if w5 else "ok")) if m == "P" else "", "passes this mode" if ok else "fails this mode"))
        print("\nlearned PB rows, %s: off's learned_pb runs per node (bins) against slack/off: time on instances both "
              "complete, instructions per node on instances neither completes, verdicts" % mode)
        print("\n| off's learned-row runs per node | instances | both complete: time gm | neither: instr/node gm [95 %%] | wins/losses | slack's runs per node, median |")
        print("|---|---|---|---|---|---|")
        bins = [(-1, 0), (0, 10), (10, 100), (100, 1000), (1000, 1e18)]
        for lo_, hi_ in bins:
            J = [i for i in I if lo_ < extra[(i, "off", m)]["lpb"][1] <= hi_] if lo_ >= 0 else \
                [i for i in I if extra[(i, "off", m)]["lpb"][1] == 0]
            tr = []; ipn = []; w = l = 0; sr = []
            for i in J:
                x, y = data[(i, "off", m)], data[(i, "cl", m)]
                ex, ey = extra[(i, "off", m)], extra[(i, "cl", m)]
                v = ac.verdict(x, y); w += v > 0; l += v < 0
                sr.append(ey["lpb"][1])
                if ac.complete(x) and ac.complete(y) and x["t"] and y["t"]:
                    tr.append(max(y["t"], 0.05) / max(x["t"], 0.05))
                elif not ac.complete(x) and not ac.complete(y) and ex["ins"] and ey["ins"] and ex["nodes"] and ey["nodes"] \
                        and ex["nodes"] > 1 and ey["nodes"] > 1:
                    ipn.append((ey["ins"] / ey["nodes"]) / (ex["ins"] / ex["nodes"]))
            sr.sort()
            print("| %s | %d | %s | %s | %d/%d | %s |" % ("0 (no learned row ran)" if lo_ < 0 else "(%g, %g]" % (lo_, hi_) if hi_ < 1e18 else "> %g" % lo_,
                  len(J), fmt(gm_ci(tr)), fmt(gm_ci(ipn)), w, l, "%.1f" % sr[len(sr) // 2] if sr else "-"))
        print("\nfamilies, %s: the five each arm wins most and loses most (sum of verdicts against off, instances)" % mode)
        for a in ARMS[1:]:
            fs = defaultdict(int); fn = Counter()
            for i in I:
                fs[fam[i]] += ac.verdict(data[(i, "off", m)], data[(i, a, m)]); fn[fam[i]] += 1
            top = sorted(fs.items(), key=lambda x: -x[1])[:5]; bot = sorted(fs.items(), key=lambda x: x[1])[:5]
            print("- %s: wins %s; loses %s; families won/lost %d/%d" % (NAMES[a],
                  ", ".join("%s %+d/%d" % (f, v, fn[f]) for f, v in top if v > 0) or "-",
                  ", ".join("%s %+d/%d" % (f, v, fn[f]) for f, v in bot if v < 0) or "-",
                  sum(1 for v in fs.values() if v > 0), sum(1 for v in fs.values() if v < 0)))
    print("\n## The verdict\n")
    for a in ("cl", "clr"):
        print("- %s: %s" % (NAMES[a], "CANDIDATE DEFAULT (both modes pass)" if len(cand[a]) == 2 and all(cand[a]) else "not a candidate"))
    rej = [k for k, r in data.items() if r["verdict"] == "REJECTED"]
    print("\nREJECTED proofs: %s" % (", ".join("%s.%s%s" % k for k in rej) or "none"))


if __name__ == "__main__":
    main(sys.argv)
