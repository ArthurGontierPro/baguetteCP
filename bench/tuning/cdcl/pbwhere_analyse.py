#!/usr/bin/env python3
"""D-0364 (agent-pbwhere): where C' and C'' stand against L on the instances campaign pbcamp's time_bar was computed on.

    pbwhere_analyse.py SETDIR OUT FZN_DIR FAMILIES PBCAMP_OUT

SETDIR holds set-N.ids and set-P.ids (pbwhere_set.py). OUT holds the measurement's runs (pbwhere_jobs.py's arms: the L side
L, S1..S3, C' as K, KS1..KS3, C'' as KL, KLS1..KLS3). The statistics are pbcost4_rule.py's, imported (never copied): per
mode, over that mode's set, cross() gives net_bar (mean completions of the X side less the L side's), share_bar (out of
scope here: the set holds the instances pbcamp's L and C both completed somewhere, so few are left unfinished by both),
time_bar (the geometric mean of t_x / t_l over the 16 cross pairs and every instance both complete, times floored at
0.05 s) with its bootstrap interval resampling instances, stops_bar and the rejected proofs. Beside, on the same set:
pbcamp's C against pbcamp's L (the same numbers as D-0356 section 5 by construction), and the binaries' drift, this
measurement's L side against pbcamp's L side (cross() with pbcamp's L side as the X side, then per node, since
pbcamp's fataepyc-06 half ran here on fataepyc-04) and C' / C'' against pbcamp's C side. Then, per arm side and mode, the instances whose four draws follow ONE trajectory: all four complete with equal
nodes, decisions, conflicts and propagator runs (with proof, also the same proof size); and, among the others, those whose
four objective sequences agree on their common prefix with three solutions or more (suggestive only). Finally the ten
instances carrying the most of each X side's log time_bar, each labelled search or price by the larger of its two
terms (pbqr_timedecomp.py's decomposition: log t = log conflicts + log instructions a conflict + log seconds an
instruction), or machine when the third term is the larger (for an instance whose contribution is negative, the most
negative term names it)."""
import math, os, sys, statistics
from collections import defaultdict

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
os.environ["XARMS"] = "K KS1 KS2 KS3"
import pbcost4_rule as pr  # noqa: E402
import pbqr_timedecomp as ptd  # noqa: E402

an, ac = pr.an, pr.ac
LS = ["L", "S1", "S2", "S3"]
SIDES = {"C'": ["K", "KS1", "KS2", "KS3"], "C''": ["KL", "KLS1", "KLS2", "KLS3"]}
OLD_X = ["C", "CS1", "CS2", "CS3"]


def ids_of(p):
    return [l.split("\t")[0].strip() for l in open(p) if l.strip() and not l.startswith("#")]


def counters(n):
    c = {}
    try:
        for l in open(n + ".counters"):
            f = l.split()
            if len(f) >= 3 and f[0] == "stats:" and f[1] in ("nodes", "decisions", "conflicts", "props"):
                c[f[1]] = f[2]
    except OSError:
        pass
    try:
        c["pbp"] = open(n + ".pbpsize").read().strip()
    except OSError:
        c["pbp"] = ""
    return tuple(sorted(c.items()))


def objs(n):
    try:
        return [l.split()[2] for l in open(n + ".sols") if len(l.split()) >= 3]
    except OSError:
        return []


def fmt(c):
    t = c["ci"]
    return "net_bar %+.2f (X side %s, L side %s), share_bar %.3f, time_bar %s, stops_bar %+.2f, rejected %d" % (
        c["net"], c["comp_x"], c["comp_l"], c["share"],
        "%.3f [%.3f, %.3f] (%d ratios, %d instances)" % t if t else "-", c["stops"], c["rej"])


def main(argv):
    setdir, out, fzn, famp, pbout = argv[1:6]
    fam = {}
    for l in open(famp):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 2: fam[f[0]] = f[1]
    sets = {m: ids_of(os.path.join(setdir, "set-%s.ids" % m)) for m in "NP"}
    node = {}
    for nd in ("07", "04"):
        for l in open(os.path.join(setdir, "pbwhere-%s.jobs" % nd)):
            node[l.split()[0].rsplit(".", 1)[0]] = nd
    every = sorted(set(sets["N"]) | set(sets["P"]))
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in every}
    data, old = {}, {}
    for a in LS + SIDES["C'"] + SIDES["C''"]:
        data.update(pr.load_arm(every, out, sense, a))
    for a in LS + OLD_X:
        for (i, aa, m), r in pr.load_arm(every, pbout, sense, a).items():
            old[(i, "o" + aa, m)] = r
    both = {**data, **old}
    OL, OX = ["o" + a for a in LS], ["o" + a for a in OLD_X]
    instr = {}
    for (i, a, m) in data:
        instr[(i, a, m)] = ptd.instr(os.path.join(out, "%s.%s%s" % (i, a, m)))
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        S = sets[m]
        I = [i for i in S if all((i, a, m) in data for a in LS + SIDES["C'"] + SIDES["C''"])]
        print("\n# %s: %d instances in the set, %d with every run%s" % (mode, len(S), len(I), "" if len(I) == len(S) else " (INCOMPLETE)"))
        if not I:
            continue
        for name, xs in SIDES.items():
            print("  %-4s / L : %s" % (name, fmt(pr.cross(I, data, xs, LS, m))))
        print("  pbcamp C / pbcamp L (binary cc88d20f): %s" % fmt(pr.cross(I, old, OX, OL, m)))
        print("  drift, this L side / pbcamp's L side (the binary and the machine's state together): %s" % fmt(
            pr.cross(I, both, LS, OL, m)))
        tot = eq = 0; li = []; lt = []
        for i in I:
            for a in LS:
                p, q = old[(i, "o" + a, m)], data[(i, a, m)]
                if not (ac.complete(p) and ac.complete(q) and p["t"] and q["t"]): continue
                tot += 1; eq += p["c"].get("conflicts") == q["c"].get("conflicts")
                ip = ptd.instr(os.path.join(pbout, "%s.%s%s" % (i, a, m))); iq = instr[(i, a, m)]
                if ip and iq:
                    li.append(math.log(iq / ip)); lt.append(math.log(max(q["t"], 0.05) / max(p["t"], 0.05)))
        if li:
            print("      the same draw of L in both: %d of %d complete pairs make the same number of conflicts; "
                  "instructions new / old %.3f, time %.3f, so seconds an instruction %.3f" % (
                      eq, tot, math.exp(sum(li) / len(li)), math.exp(sum(lt) / len(lt)),
                      math.exp((sum(lt) - sum(li)) / len(li))))
        for nd, was in (("07", "07"), ("04", "06")):
            J = [i for i in I if node.get(i) == nd]
            if J:
                print("      on the %d instances run on fataepyc-%s (pbcamp: fataepyc-%s): %s" % (
                    len(J), nd, was, fmt(pr.cross(J, both, LS, OL, m))))
        for name, xs in SIDES.items():
            print("  drift, %s side / pbcamp's C side: %s" % (name, fmt(pr.cross(I, both, xs, OX, m))))
        # instances whose completions differ
        for name, xs in SIDES.items():
            mv = []
            for i in I:
                nx = sum(1 for x in xs if ac.complete(data[(i, x, m)])); nl = sum(1 for l in LS if ac.complete(data[(i, l, m)]))
                if nx != nl: mv.append((nx - nl, i, nx, nl))
            print("  %s: completions differ on %d instances (sum %+d):" % (name, len(mv), sum(t[0] for t in mv)), end="")
            print(" " + "; ".join("%s (%s) %d/%d" % (i, fam.get(i, "?"), nx, nl) for d, i, nx, nl in sorted(mv, key=lambda t: (-abs(t[0]), t[1]))[:12]))
        # one trajectory under the four draws
        for name, xs in (("L", LS),) + tuple(SIDES.items()):
            same, pref = [], []
            for i in I:
                ns = [os.path.join(out, "%s.%s%s" % (i, x, m)) for x in xs]
                rs = [data[(i, x, m)] for x in xs]
                if all(ac.complete(r) for r in rs):
                    cs = [counters(n) for n in ns]
                    if cs[0] and all(c == cs[0] for c in cs): same.append(i)
                else:
                    os_ = [objs(n) for n in ns]
                    k = min(len(o) for o in os_)
                    if k >= 3 and all(o[:k] == os_[0][:k] for o in os_): pref.append(i)
            print("  one trajectory under the four draws, %s: %d (all complete, equal counters%s): %s" % (
                name, len(same), " and proof size" if m == "P" else "", " ".join(same)))
            print("      not all complete, equal objective prefixes of 3 or more: %d: %s" % (len(pref), " ".join(pref)))
        # the ten instances carrying the most, search or price
        for name, xs in SIDES.items():
            rat = defaultdict(list)
            N = 0
            for x in xs:
                for l in LS:
                    for i in I:
                        p, q = data[(i, l, m)], data[(i, x, m)]
                        if not (ac.complete(p) and ac.complete(q) and p["t"] and q["t"]): continue
                        N += 1
                        tl, tx = max(p["t"], 0.05), max(q["t"], 0.05)
                        cl, cx = max(p["c"].get("conflicts", 0), 1), max(q["c"].get("conflicts", 0), 1)
                        il, ix = instr[(i, l, m)], instr[(i, x, m)]
                        dt = math.log(tx / tl); dc = math.log(cx / cl)
                        dp = math.log((ix / cx) / (il / cl)) if il and ix else float("nan")
                        rat[i].append((dt, dc, dp, dt - dc - dp, tl, tx, cl, cx))
            print("  %s: the ten instances carrying the most of log time_bar (%.4f over %d ratios):" % (
                name, sum(r[0] for v in rat.values() for r in v) / N if N else 0, N))
            top = sorted(rat.items(), key=lambda kv: -sum(r[0] for r in kv[1]))[:10]
            for i, rs in top:
                ok = [r for r in rs if r[2] == r[2]]
                sc = sum(r[1] for r in ok) / len(ok) if ok else 0
                sp = sum(r[2] for r in ok) / len(ok) if ok else 0
                sm = sum(r[3] for r in ok) / len(ok) if ok else 0
                # an excess (positive contribution) is carried by its largest term, a gain by its most negative
                sg = 1 if sum(r[0] for r in rs) >= 0 else -1
                lab = max((sg * sc, "search"), (sg * sp, "price"), (sg * sm, "machine"))[1]
                print("    %-58s %-22s %2d %+.4f | time %.2f conflicts %.2f price %.2f machine %.2f | %s | t L/X %.1f / %.1f s, confl %d / %d" % (
                    i[:58], fam.get(i, "?")[:22], len(rs), sum(r[0] for r in rs) / N, math.exp(sum(r[0] for r in rs) / len(rs)),
                    math.exp(sc), math.exp(sp), math.exp(sm), lab, statistics.median(r[4] for r in rs),
                    statistics.median(r[5] for r in rs), statistics.median(r[6] for r in rs), statistics.median(r[7] for r in rs)))
            dropt = set(i for i, _ in top)
            rest = [r[0] for i, v in rat.items() if i not in dropt for r in v]
            if rest: print("    time_bar without these ten: %.3f" % math.exp(sum(rest) / len(rest)))


if __name__ == "__main__":
    main(sys.argv)
