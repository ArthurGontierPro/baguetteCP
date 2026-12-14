#!/usr/bin/env python3
"""agent-sparse (D-0392): the decision of campaign `sparse`, written before the runs (D-0392 section 5).

    sparse_rule.py T_IDS D_IDS FAMILIES OUT FZN_DIR [--null]

The off side is L, S1, S2, S3 (BAGUETTE_SEED unset, 1, 2, 3), the on side E, ES1, ES2, ES3 (the same with
BAGUETTE_ELEMENT_SCALE=on), one binary. The statistics are pbcost4_rule.py's (D-0347 section 3), imported, never
copied: net_bar, share_bar over the 16 cross pairs, time_bar with its bootstrap interval resampling instances,
stops_bar, rejected. T is the `is` family (the pilot's), D every other Challenge instance the rewrite fires on.

The floor on D, in a mode, from THIS campaign's four off-side draws on D split two against two (pr.null), scaled to
four against four: nb_M = max(1, splits), m_M = splits + 0.05, sf_M = 0.25.

    D PARITY in a mode iff  (p1) net_bar >= -nb_M
                            (p2) share_bar >= 0.45
                            (p3) time_bar <= 1.05 and its interval's upper bound <= 1.15 (holds when no instance is
                                 complete on both sides: nothing to measure)
                            (p4) stops_bar <= sf_M and no proof of the on side rejected
                 or the on side BEATS the off side there by D-0356's (a) or (a'), (c), (d), (e) with this floor.
    T GAIN               iff  with proof: net_bar >= +3, no T instance LOST (the off side completes it, VERIFIED, in at
                             least two more of its four draws than the on side), no proof of the on side rejected.
    T PARITY without proof iff (p1) with nb_M = 1, (p3), (p4) on T without proof (the share is not asked on T).
The switch becomes the default iff D PARITY holds in both modes, T GAIN, T PARITY without proof, and (outside this
script, D-0392 section 5) the untouched instances are byte-identical with the switch on and no proof is rejected
anywhere. Reported beside, deciding nothing: every arm against L, the paired draws, the instances that differ, by
family."""
import math, os, statistics, sys

os.environ["XARMS"] = "E ES1 ES2 ES3"
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "cdcl"))
import pbcost4_rule as pr  # noqa: E402

an, ac, sr = pr.an, pr.ac, pr.sr
XS, LS = pr.XS, pr.LS
MODES = (("N", "without proof"), ("P", "with proof"))


def ids_of(path):
    return [l.split()[0].strip() for l in open(path) if l.strip() and not l.startswith("#")]


def report(I, data, m, fam, title):
    print("\n## %s, %s, %d instances\n" % (title, dict(MODES)[m], len(I)))
    sr.header(m)
    res = {a: sr.compare(I, data, "L", a, m) for a in XS + LS}
    for a in LS + XS:
        print(sr.row(a, res[a], m))
    print("\npaired, each E draw against its L draw:\n")
    sr.header(m, "its L draw")
    for x, l in pr.PAIRS:
        r = sr.compare(I, {**{(i, "B", m): data[(i, l, m)] for i in I}, **{(i, "A", m): data[(i, x, m)] for i in I}},
                       "B", "A", m)
        print(sr.row("%s vs %s" % (x, l), r, m))
    c = pr.cross(I, data, XS, LS, m)
    ci = c["ci"]
    print("\nTHE MEANS: complete E side %s (mean %.2f), L side %s (mean %.2f)" % (
        c["comp_x"], statistics.mean(c["comp_x"]), c["comp_l"], statistics.mean(c["comp_l"])))
    print("net_bar %+.2f; share_bar %.3f; time_bar %s; stops_bar %+.2f; rejected %d" % (
        c["net"], c["share"], "%.3f [%.3f, %.3f] (%d ratios, %d instances)" % ci if ci else "-", c["stops"], c["rej"]))
    mv = []
    for i in I:
        nx = sum(1 for x in XS if ac.complete(data[(i, x, m)]))
        nl = sum(1 for l in LS if ac.complete(data[(i, l, m)]))
        if nx != nl:
            mv.append((nx - nl, i, nx, nl))
    print("instances whose completions differ (E side / L side out of 4):")
    for d, i, nx, nl in sorted(mv, key=lambda t: (-abs(t[0]), t[1])):
        print("  %+d %s (%s): %d / %d" % (d, i, fam.get(i, "?"), nx, nl))
    return c, mv


def main(argv):
    args = argv[1:]
    only_null = "--null" in args
    if only_null:
        args.remove("--null")
    T, D = ids_of(args[0]), ids_of(args[1])
    fam = {}
    for l in open(args[2]):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 2:
            fam[f[0]] = f[1]
    out, fzn = args[3], args[4]
    every = T + D
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in every}
    data = {}
    for a in XS + LS:
        data.update(pr.load_arm(every, out, sense, a))
    full = lambda S, m: [i for i in S if all((i, a, m) in data for a in XS + LS)]
    verdict = {}
    for m, mode in MODES:
        I = full(D, m)
        print("\n" + "=" * 100 + "\nD, %s: %d of %d instances have every run%s" % (
            mode, len(I), len(D), "" if len(I) == len(D) else " -- INCOMPLETE"))
        if not I:
            continue
        sp = pr.null(I, data, m)
        sc = 1 / math.sqrt(2)
        nbs = max(abs(x[2]) for x in sp) * sc
        ms = max(abs(x[3] - 0.5) for x in sp) * sc
        nb, mg, sf = max(1.0, nbs), ms + 0.05, 0.25
        for a, b, n, s in sp:
            print("  off-side split %s vs %s: net %+.2f, share %.3f" % ("+".join(a), "+".join(b), n, s))
        print("  floor: nb_M %.2f (splits %.2f), m_M %.3f, sf_M %.2f" % (nb, nbs, mg, sf))
        if only_null:
            continue
        c, _ = report(I, data, m, fam, "D")
        ci = c["ci"]
        p1 = c["net"] >= -nb
        p2 = c["share"] >= 0.45
        p3 = (ci is None) or (ci[0] <= 1.05 and ci[2] <= 1.15)
        p4 = c["stops"] <= sf and c["rej"] == 0
        beats = ((c["share"] >= 0.5 + mg and c["net"] >= -nb) or (c["net"] > nb and c["share"] >= 0.5 - mg)) \
            and not (ci and ci[1] > 1.0) and c["stops"] <= sf and c["rej"] == 0
        par = (p1 and p2 and p3 and p4) or beats
        verdict[("D", m)] = par
        print("D %s: (p1) net %+.2f >= -%.2f %s; (p2) share %.3f >= 0.45 %s; (p3) time %s %s; (p4) stops %+.2f <= %.2f, "
              "rejected %d %s; beats %s => %s" % (
                  mode, c["net"], nb, p1, c["share"], p2, "%.3f [%.3f, %.3f]" % ci[:3] if ci else "-", p3, c["stops"],
                  sf, c["rej"], p4, beats, "PARITY" if par else "NO PARITY"))
    if only_null:
        return
    for m, mode in MODES:
        I = full(T, m)
        print("\n" + "=" * 100 + "\nT, %s: %d of %d instances have every run%s" % (
            mode, len(I), len(T), "" if len(I) == len(T) else " -- INCOMPLETE"))
        if not I:
            continue
        c, mv = report(I, data, m, fam, "T")
        ci = c["ci"]
        lost = [i for d, i, nx, nl in mv if nl - nx >= 2]
        if m == "P":
            ok = c["net"] >= 3 and not lost and c["rej"] == 0
            print("T GAIN with proof: net %+.2f >= +3 %s; lost %s; rejected %d => %s" % (
                c["net"], c["net"] >= 3, lost or "none", c["rej"], "GAIN" if ok else "NO GAIN"))
            verdict[("T", m)] = ok
        else:
            p1 = c["net"] >= -1
            p3 = (ci is None) or (ci[0] <= 1.05 and ci[2] <= 1.15)
            p4 = c["stops"] <= 0.25 and c["rej"] == 0
            ok = p1 and p3 and p4
            print("T PARITY without proof: (p1) net %+.2f >= -1 %s; (p3) time %s %s; (p4) stops %+.2f %s => %s" % (
                c["net"], p1, "%.3f [%.3f, %.3f]" % ci[:3] if ci else "-", p3, c["stops"], p4,
                "PARITY" if ok else "NO PARITY"))
            verdict[("T", m)] = ok
    keys = [("D", "N"), ("D", "P"), ("T", "P"), ("T", "N")]
    allok = all(verdict.get(k, False) for k in keys)
    print("\nVERDICTS: %s" % ", ".join("%s %s: %s" % (k[0], k[1], verdict.get(k, "INCOMPLETE")) for k in keys))
    print("THE CAMPAIGN'S PART OF THE RULE HOLDS: %s" % ("YES" if allok else "NO"))


if __name__ == "__main__":
    main(sys.argv)
