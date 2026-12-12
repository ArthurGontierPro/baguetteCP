#!/usr/bin/env python3
"""D-0356 (agent-pbcamp): the decision of campaign `pbcamp`, written before the runs (D-0356 section 3).

    pbcamp_rule.py HELDOUT_IDS OUTSIDE68_IDS CODES_IDS FAMILIES OUT FZN_DIR

The C side is C, CS1, CS2, CS3 (C = Q + BAGUETTE_PB_COUNT_OPEN=on + BAGUETTE_PB_HYBRID=on, Q = BAGUETTE_PB_ONLY=on
BAGUETTE_PB_WAKE=count BAGUETTE_PB_CLAUSE=rowclause BAGUETTE_PB_PROPAGATE_MAX=50, BAGUETTE_SEED unset, 1, 2, 3); the L
side is L, S1, S2, S3 (no switch). The statistics and the floor are pbcost4_rule.py's (D-0347 section 3, D-0348
section 5), imported, never copied: net_bar, share_bar over the 16 cross pairs, time_bar with its bootstrap interval
resampling instances, stops_bar, rejected; the floor nb_M, m_M, sf_M from THIS campaign's four L-side draws on the 400.

In one mode, on the 400 held-out instances:
    BEATS  iff  ((a) share_bar >= 0.5 + m_M and net_bar >= -nb_M, or (a') net_bar > nb_M and share_bar >= 0.5 - m_M)
                and (c) the interval of time_bar does not lie entirely above 1
                and (d) stops_bar <= sf_M and (e) no proof of the C side rejected
    (f)    iff  net_bar on the 337 held-out instances outside the 68 of D-0352 section 4 >= -nb_M (the 400's nb_M)
    PARITY iff  (p1) net_bar >= -nb_M  [(a)'s net half]
                (p2) share_bar >= 0.45  [in place of (a)'s share half]
                (p3) time_bar <= 1.05 and the interval's upper bound <= 1.15  [in place of (c)]
                (p4) (d) and (e)
                (p5) (f)
A codes instance is LOST in a mode iff the L side completes it (VERIFIED with proof) in at least two more of its four
draws than the C side. C becomes the free search's default
    by the rule      iff it BEATS L in both modes, (f) holds in both, and no codes instance is lost;
    by the parity    iff not by the rule, and in EACH mode either it BEATS L there with (f) or PARITY holds there,
                     and no codes instance is lost.
The full report of pbcost4_rule.py (every arm, the paired draws, the instances that differ, the codes) is printed
first for the 400, then the 337's statistics, then the decision."""
import os, sys, statistics

os.environ["XARMS"] = "C CS1 CS2 CS3"
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import pbcost4_rule as pr  # noqa: E402

an, ac = pr.an, pr.ac
XS, LS = pr.XS, pr.LS
MODES = (("N", "without proof"), ("P", "with proof"))


def ids_of(path):
    return [l.split("\t")[0].strip() for l in open(path) if l.strip() and not l.startswith("#")]


def main(argv):
    held_p, out68_p, codes_p, fam_p, out, fzn = argv[1:7]
    print("=" * 100)
    print("pbcost4_rule.py's report on the 400 held-out instances (its 'P' reads as C)")
    print("=" * 100)
    pr.main(["pbcost4_rule.py", held_p, codes_p, fam_p, out, fzn])
    held, out68, codes = ids_of(held_p), ids_of(out68_p), ids_of(codes_p)
    assert set(out68) <= set(held), "the 337 must be held-out instances"
    every = held + codes
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in every}
    data = {}
    for a in XS + LS:
        data.update(pr.load_arm(every, out, sense, a))
    print("\n" + "=" * 100)
    print("THE DECISION (D-0356 section 3, written before the runs)")
    print("=" * 100)
    res, complete = {}, True
    for m, mode in MODES:
        I = [i for i in held if all((i, a, m) in data for a in XS + LS)]
        J = [i for i in out68 if i in set(I)]
        if len(I) < len(held) or len(J) < len(out68):
            complete = False
            print("\n%s: %d of %d held-out and %d of %d outside the 68 have every run: INCOMPLETE" % (
                mode, len(I), len(held), len(J), len(out68)))
        if not I:
            continue
        sp = pr.null(I, data, m)
        sc = 1 / 2 ** 0.5
        nbs = max(abs(x[2]) for x in sp) * sc; ms = max(abs(x[3] - 0.5) for x in sp) * sc
        nb = max(pr.NB_T[m] / 2, nbs); mg = max((pr.M_T[m] - 0.05) / 2, ms) + 0.05; sf = max(pr.SF_T[m] / 2, 0.25)
        c4 = pr.cross(I, data, XS, LS, m)
        c3 = pr.cross(J, data, XS, LS, m)
        ci = c4["ci"]
        a_ = c4["share"] >= 0.5 + mg and c4["net"] >= -nb
        a2 = c4["net"] > nb and c4["share"] >= 0.5 - mg
        c_ = not (ci and ci[1] > 1.0)
        d_ = c4["stops"] <= sf
        e_ = c4["rej"] == 0
        f_ = c3["net"] >= -nb
        beats = (a_ or a2) and c_ and d_ and e_
        p1 = c4["net"] >= -nb
        p2 = c4["share"] >= 0.45
        p3 = bool(ci) and ci[0] <= 1.05 and ci[2] <= 1.15
        p4 = d_ and e_
        parity = p1 and p2 and p3 and p4 and f_
        res[m] = dict(beats=beats, f=f_, parity=parity)
        yn = lambda b: "yes" if b else "NO"
        print("\n# %s (floor from the 400's L-side draws: nb_M %.2f, m_M %.3f, sf_M %.2f)" % (mode, nb, mg, sf))
        for name, c, n in (("the 400", c4, len(I)), ("the 337", c3, len(J))):
            t = c["ci"]
            print("  %s (%d): L side %s (%.2f), C side %s (%.2f); net_bar %+.2f, share_bar %.3f, time_bar %s, "
                  "stops_bar %+.2f, rejected %d" % (
                      name, n, c["comp_l"], statistics.mean(c["comp_l"]), c["comp_x"], statistics.mean(c["comp_x"]),
                      c["net"], c["share"], "%.3f [%.3f, %.3f] (%d ratios, %d instances)" % t if t else "-",
                      c["stops"], c["rej"]))
        print("  (a) %s  (a') %s  (c) %s  (d) %s  (e) %s  => %s" % (
            yn(a_), yn(a2), yn(c_), yn(d_), yn(e_), "BEATS L" if beats else "does not beat L"))
        print("  (f) net_bar on the 337 %+.2f >= -%.2f: %s" % (c3["net"], nb, yn(f_)))
        print("  parity: (p1) net %+.2f >= -%.2f %s; (p2) share %.3f >= 0.45 %s; (p3) time %s <= 1.05, upper %s <= 1.15 %s; "
              "(p4) %s; (p5) %s => %s" % (
                  c4["net"], nb, yn(p1), c4["share"], yn(p2), "%.3f" % ci[0] if ci else "-",
                  "%.3f" % ci[2] if ci else "-", yn(p3), yn(p4), yn(f_), "PARITY" if parity else "no parity"))
    lost = []
    for m, _ in MODES:
        for i in codes:
            if not all((i, a, m) in data for a in XS + LS):
                complete = False; continue
            nx = sum(1 for x in XS if ac.complete(data[(i, x, m)]))
            nl = sum(1 for l in LS if ac.complete(data[(i, l, m)]))
            if nl - nx >= 2:
                lost.append((i, m))
    print("\ncodes lost: %s" % (", ".join("%s (%s)" % x for x in lost) if lost else "none"))
    if not complete or len(res) < 2:
        print("C BECOMES THE DEFAULT: INCOMPLETE (not every run is in)")
        return
    rule = all(res[m]["beats"] and res[m]["f"] for m in "NP") and not lost
    par = (not rule) and all((res[m]["beats"] and res[m]["f"]) or res[m]["parity"] for m in "NP") and not lost
    print("by the rule (beats L in both modes, (f) in both, no codes lost): %s" % ("YES" if rule else "no"))
    print("by the parity clause (each mode: beats with (f), or parity; no codes lost): %s" % ("YES" if par else "no"))
    print("C BECOMES THE DEFAULT: %s" % ("YES, by the rule" if rule else ("YES, by the parity clause" if par else "NO")))


if __name__ == "__main__":
    main(sys.argv)
