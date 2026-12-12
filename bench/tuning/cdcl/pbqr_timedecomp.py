#!/usr/bin/env python3
"""D-0358 (agent-pbqr): where a campaign's time_bar (the geometric mean of time(x) / time(l) over every cross pair and
every instance both complete, pbcost4_rule.py's statistic) comes from, from the campaign's outputs only.

    pbqr_timedecomp.py HELDOUT_IDS FAMILIES OUT FZN_DIR NODE06_OUT [--list N]

The X side is C, CS1, CS2, CS3 (XARMS), the L side L, S1, S2, S3. Over the 16 cross pairs and the instances both
complete in a pair (with proof: VERIFIED), each ratio's log splits exactly as

    log t_x/t_l = log c_x/c_l            (conflicts: the search)
                + log (I_x/c_x)/(I_l/c_l) (instructions a conflict: the price, start-up included)
                + log (t_x/I_x)/(t_l/I_l) (seconds an instruction: the machine, its load, the clock's 10 ms grain)

with I the run's user-space instructions (the .perf file of `perf stat -e instructions:u`), c its conflicts (at least 1)
and t pbcost4_rule.py's time (at least 0.05 s). The mean of the logs over all ratios is log time_bar; an instance's
CONTRIBUTION is the sum of its logs over the ratios it has, divided by the total number of ratios, so that the
contributions add up to log time_bar. Reported: the three terms; the contributions by family and by the L side's time
(the short runs); the instances carrying the most; the runs with no conflict on either side (pure start-up)."""
import math, os, sys, statistics
from collections import defaultdict

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import analyse as an  # noqa: E402

ac = an.ac
XS = os.environ.get("XARMS", "C CS1 CS2 CS3").split()
LS = ["L", "S1", "S2", "S3"]


def instr(n):
    try:
        for l in open(n + ".perf"):
            f = l.strip().split(",")
            if len(f) > 2 and f[2].startswith("instructions") and f[0].isdigit():
                return int(f[0])
    except OSError:
        pass
    return None


def main(argv):
    args = argv[1:]
    nlist = 25
    if "--list" in args:
        k = args.index("--list"); nlist = int(args[k + 1]); del args[k:k + 2]
    ids = [l.strip() for l in open(args[0]) if l.strip() and not l.startswith("#")]
    fam = {}
    for l in open(args[1]):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 2: fam[f[0]] = f[1]
    out, fzn, out06 = args[2], args[3], args[4]
    node = {i: ("06" if os.path.exists(os.path.join(out06, i + ".LN.done")) else "07") for i in ids}
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in ids}
    runs = {}
    for i in ids:
        for a in XS + LS:
            for m in "NP":
                n = os.path.join(out, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    s, o = sense[i]
                    r = an.load_run(n, s, o, m == "N"); r["I"] = instr(n); runs[(i, a, m)] = r
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        rat = []  # (i, dt, dc, dp, dm, tl, tx, cl, cx)
        for x in XS:
            for la in LS:
                for i in ids:
                    p, q = runs.get((i, la, m)), runs.get((i, x, m))
                    if not p or not q or not (ac.complete(p) and ac.complete(q) and p["t"] and q["t"]): continue
                    tl, tx = max(p["t"], 0.05), max(q["t"], 0.05)
                    cl, cx = max(p["c"].get("conflicts", 0), 1), max(q["c"].get("conflicts", 0), 1)
                    il, ix = p["I"], q["I"]
                    dt = math.log(tx / tl); dc = math.log(cx / cl)
                    if il and ix:
                        dp = math.log((ix / cx) / (il / cl)); dm = dt - dc - dp
                    else:
                        dp = float("nan"); dm = float("nan")
                    rat.append((i, dt, dc, dp, dm, tl, tx, cl, cx, il, ix))
        N = len(rat)
        ok = [r for r in rat if r[3] == r[3]]
        print("# %s: %d ratios over %d instances (%d with instruction counts on both sides)" % (
            mode, N, len(set(r[0] for r in rat)), len(ok)))
        g = lambda k, rs: math.exp(sum(r[k] for r in rs) / len(rs)) if rs else float("nan")
        print("  time_bar %.3f = conflicts %.3f x instructions a conflict %.3f x seconds an instruction %.3f  (over the %d)" % (
            g(1, ok), g(2, ok), g(3, ok), g(4, ok), len(ok)))
        print("  instructions ratio (conflicts x price) %.3f" % math.exp(sum(r[2] + r[3] for r in ok) / len(ok)))
        # by node
        for nd in ("06", "07"):
            rs = [r for r in ok if node[r[0]] == nd]
            if rs: print("  node %s: %4d ratios  time %.3f  conflicts %.3f  price %.3f  machine %.3f" % (
                nd, len(rs), g(1, rs), g(2, rs), g(3, rs), g(4, rs)))
        # by the L side's time (mean over its draws of the pair) bins
        print("  by the L run's time:  bin | ratios | share of log time_bar | time conflicts price machine | instr ratio")
        tot = sum(r[1] for r in rat)
        bins = [(0, 1), (1, 10), (10, 60), (60, 301)]
        for lo, hi in bins:
            rs = [r for r in ok if lo <= r[5] < hi]
            if not rs: continue
            print("    [%3d, %3d) s | %4d | %+6.1f %% | %.3f %.3f %.3f %.3f | %.3f" % (
                lo, hi, len(rs), 100 * sum(r[1] for r in rs) / tot if tot else 0, g(1, rs), g(2, rs), g(3, rs), g(4, rs),
                math.exp(sum(r[2] + r[3] for r in rs) / len(rs))))
        z = [r for r in ok if r[7] <= 1 and r[8] <= 1]
        if z: print("  no conflict on either side: %d ratios, time %.3f, instructions %.3f, machine %.3f" % (
            len(z), g(1, z), math.exp(sum(r[3] for r in z) / len(z)), g(4, z)))
        # contribution by family
        byf = defaultdict(list)
        for r in rat: byf[fam.get(r[0], "?")].append(r)
        print("  by family (contribution = sum of the family's log ratios / %d; the total is log time_bar %.4f):" % (N, tot / N))
        print("    family                     inst ratios contrib  | time  confl price  mach | L time med")
        fl = sorted(byf.items(), key=lambda kv: -sum(r[1] for r in kv[1]))
        for f, rs in fl[:nlist]:
            rso = [r for r in rs if r[3] == r[3]]
            print("    %-26s %3d %5d %+.4f | %.3f %.3f %.3f %.3f | %7.2f" % (
                f, len(set(r[0] for r in rs)), len(rs), sum(r[1] for r in rs) / N, g(1, rs), g(2, rso), g(3, rso), g(4, rso),
                statistics.median(r[5] for r in rs)))
        print("    ... the families that pull time_bar DOWN most:")
        for f, rs in fl[-8:]:
            rso = [r for r in rs if r[3] == r[3]]
            print("    %-26s %3d %5d %+.4f | %.3f %.3f %.3f %.3f | %7.2f" % (
                f, len(set(r[0] for r in rs)), len(rs), sum(r[1] for r in rs) / N, g(1, rs), g(2, rso), g(3, rso), g(4, rso),
                statistics.median(r[5] for r in rs)))
        print("  the families by their PRICE part (sum of log price a conflict / %d; total %.4f), then conflicts and machine parts:" % (
            len(ok), sum(r[3] for r in ok) / len(ok)))
        pl = sorted(byf.items(), key=lambda kv: -sum(r[3] for r in kv[1] if r[3] == r[3]))
        for f, rs in pl[:nlist]:
            rso = [r for r in rs if r[3] == r[3]]
            print("    %-26s %3d %5d price %+.4f conflicts %+.4f machine %+.4f | price %.3f" % (
                f, len(set(r[0] for r in rs)), len(rs), sum(r[3] for r in rso) / len(ok), sum(r[2] for r in rso) / len(ok),
                sum(r[4] for r in rso) / len(ok), g(3, rso)))
        for drop in (["is"], ["is", "amaze"]):
            rs = [r for r in ok if fam.get(r[0], "?") not in drop]
            print("  without the families %s: time_bar %.3f = conflicts %.3f x price %.3f x machine %.3f" % (
                "+".join(drop), g(1, rs), g(2, rs), g(3, rs), g(4, rs)))
        byi = defaultdict(list)
        for r in rat: byi[r[0]].append(r)
        il = sorted(byi.items(), key=lambda kv: -sum(r[1] for r in kv[1]))
        print("  instances carrying the most (node, ratios, contribution, time conflicts price machine, L/C time med, L/C confl med):")
        for i, rs in il[:nlist]:
            rso = [r for r in rs if r[3] == r[3]]
            print("    %-56s %s %2d %+.4f | %.2f %.2f %.2f %.2f | %6.2f %6.2f | %8d %8d" % (
                i[:56], node[i], len(rs), sum(r[1] for r in rs) / N, g(1, rs), g(2, rso), g(3, rso), g(4, rso),
                statistics.median(r[5] for r in rs), statistics.median(r[6] for r in rs),
                statistics.median(r[7] for r in rs), statistics.median(r[8] for r in rs)))
        print("  instances pulling DOWN most:")
        for i, rs in il[-10:]:
            rso = [r for r in rs if r[3] == r[3]]
            print("    %-56s %s %2d %+.4f | %.2f %.2f %.2f %.2f | %6.2f %6.2f | %8d %8d" % (
                i[:56], node[i], len(rs), sum(r[1] for r in rs) / N, g(1, rs), g(2, rso), g(3, rso), g(4, rso),
                statistics.median(r[5] for r in rs), statistics.median(r[6] for r in rs),
                statistics.median(r[7] for r in rs), statistics.median(r[8] for r in rs)))
        # time_bar without the top-k instances
        for k in (5, 10, 20):
            drop = set(i for i, _ in il[:k]); rs = [r for r in rat if r[0] not in drop]
            print("  time_bar without the %2d instances carrying the most: %.3f" % (k, g(1, rs)))
        print()


if __name__ == "__main__":
    main(sys.argv)
