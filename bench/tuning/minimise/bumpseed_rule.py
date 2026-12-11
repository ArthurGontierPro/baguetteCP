#!/usr/bin/env python3
"""D-0354 (agent-roadcons): BAGUETTE_BUMP=cut against the default (BAGUETTE_BUMP=learned, with BAGUETTE_MINIMISE=rec),
MEANS over four fresh seeded draws a side, on the 400 held-out instances, with and without proof.

    bumpseed_rule.py IDS FAMILIES OUT FZN_DIR [--null]

The X side is CS7, CS8, CS9, CS10 (BAGUETTE_BUMP=cut and BAGUETTE_SEED=7 to 10), the L side LS7 to LS10
(BAGUETTE_SEED=7 to 10 alone), all in OUT. The statistics are D-0347 section 3's cross means
(bench/tuning/cdcl/recseed_rule.py's cross) over 4 x 4 = 16 cross pairs, read through analyse.py's load_run.

The floor nb4, in each mode, is the larger of nb_T / 2 = 3.5 (D-0345's single-draw floor scaled to four against
four, as D-0347) and the largest |net| of the three two-against-two splits of THIS campaign's four L draws, scaled
by 1/sqrt(2) to four against four (--null prints them). The L draws are the current default, so the floor is
measured in the context of the question (D-0349 section 6 item 1: D-0345's floor was measured under `off`).

The rule, in each mode (D-0354 section 4, written before the runs):
    (a) NON-INFERIORITY of time: the 95th percentile of time_bar's bootstrap (instances resampled with all their
        cross ratios, seed 347, 2 000 resamples: the one-sided 95 % upper bound) is at most 1.05;
    (b) net_bar >= -nb4;
    (c) share_bar >= 0.5;
    (d) no proof of the X side rejected, and stops_bar <= 0;
    (e) no codes instance lost in a majority of draws (the held-out set has none: vacuous, reported).
Reported beside, deciding nothing: D-0349's speed condition (the same bound < 1), each draw against its own seed,
the checker's time ratio where both verify, the two road-cons instances of the set, and the instances whose
completions differ."""
import math, os, statistics, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "../cdcl"))
import analyse as an  # noqa: E402
import seed_rule as sr  # noqa: E402
import recseed_rule as rr  # noqa: E402
import recseed2_rule as r2  # noqa: E402

ac = an.ac
XS = ["CS7", "CS8", "CS9", "CS10"]
LS = ["LS7", "LS8", "LS9", "LS10"]
NB_T = 7
MARGIN = 1.05


def floor4(I, data, m):
    sp = []
    for other in LS[1:]:
        a = [LS[0], other]; b = [s for s in LS[1:] if s != other]
        r = rr.cross(I, data, a, b, m)
        sp.append((a, b, r["net"], r["share"], r["ci"][0] if r["ci"] else None))
    nbs = max(abs(x[2]) for x in sp) / math.sqrt(2)
    return max(NB_T / 2, nbs), sp


def main(argv):
    args = argv[1:]
    only_null = "--null" in args
    if only_null: args.remove("--null")
    ids = [l.split("\t")[0].strip() for l in open(args[0]) if l.strip() and not l.startswith("#")]
    fam = {}
    for l in open(args[1]):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 2: fam[f[0]] = f[1]
    out, fzn = args[2], args[3]
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in ids}
    data = {}
    for a in XS + LS:
        data.update(rr.load_arm(ids, out, fzn, a, sense))
    codes = [i for i in ids if "codes" in i.lower() or "codes" in fam.get(i, "").lower()]
    verdicts = {}
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        I = [i for i in ids if all((i, a, m) in data for a in XS + LS)]
        if len(I) < len(ids):
            print("\n%s: %d of %d instances have every run: INCOMPLETE" % (mode, len(I), len(ids)))
            if not I: continue
        nb4, sp = floor4(I, data, m)
        print("\n# %s, %d instances\n" % (mode, len(I)))
        print("floor: the L draws' 2-against-2 splits, nets %s, scaled %s; nb_T/2 %.2f; nb4 %.2f" % (
            " ".join("%+.2f" % x[2] for x in sp), " ".join("%.2f" % (abs(x[2]) / math.sqrt(2)) for x in sp),
            NB_T / 2, nb4))
        print("       (their shares %s, time_bar %s, deciding nothing)" % (
            " ".join("%.3f" % x[3] for x in sp), " ".join("%.3f" % x[4] if x[4] else "-" for x in sp)))
        if only_null:
            continue
        print("\neach draw against its own seed (deciding nothing):\n")
        sr.header(m, "its seed")
        for x, l in zip(XS, LS):
            r = sr.compare(I, {**{(i, "B", m): data[(i, l, m)] for i in I}, **{(i, "A", m): data[(i, x, m)] for i in I}}, "B", "A", m)
            print(sr.row("%s vs %s" % (x, l), r, m))
        c = rr.cross(I, data, XS, LS, m)
        ci = c["ci"]
        print("\nTHE MEANS: complete X side %s (mean %.2f), L side %s (mean %.2f)" % (
            c["comp_x"], statistics.mean(c["comp_x"]), c["comp_l"], statistics.mean(c["comp_l"])))
        print("net_bar %+.2f; share_bar %.3f (16 pairs: %s); time_bar %s; stops_bar %+.2f; rejected %d" % (
            c["net"], c["share"], " ".join("%.3f" % s for s in c["shares"]),
            "%.3f [%.3f, %.3f] (%d ratios, %d instances)" % ci if ci else "-", c["stops"], c["rej"]))
        lost_codes = [i for i in codes if sum(1 for x in XS if not ac.complete(data[(i, x, m)])) > len(XS) / 2 and
                      sum(1 for l in LS if ac.complete(data[(i, l, m)])) > len(LS) / 2]
        b95 = r2.p95(I, data, XS, LS, m)
        ca = b95 is not None and b95 <= MARGIN
        cb = c["net"] >= -nb4
        cc = c["share"] >= 0.5
        cd = c["rej"] == 0 and c["stops"] <= 0
        ce = not lost_codes
        ok = ca and cb and cc and cd and ce
        verdicts[m] = ok
        print("RULE: (a) time_bar %s, one-sided bound (95th percentile) %s <= %.2f: %s; (b) net %+.2f >= -%.2f: %s; "
              "(c) share %.3f >= 0.5: %s; (d) rejected %d, stops %+.2f <= 0: %s; (e) codes instances %d, lost in a "
              "majority of draws %s: %s => %s" % (
                  "%.3f" % ci[0] if ci else "-", "%.3f" % b95 if b95 else "-", MARGIN, "yes" if ca else "NO",
                  c["net"], nb4, "yes" if cb else "NO", c["share"], "yes" if cc else "NO", c["rej"], c["stops"],
                  "yes" if cd else "NO", len(codes), ", ".join(lost_codes) or "none", "yes" if ce else "NO",
                  "PASSES" if ok else "FAILS"))
        print("beside: D-0349's speed condition, the same bound < 1: %s" % (
            "yes" if b95 is not None and b95 < 1 else "no"))
        if m == "P":
            lr = []
            for i in I:
                for x in XS:
                    for l in LS:
                        if data[(i, x, m)]["verdict"] == "VERIFIED" and data[(i, l, m)]["verdict"] == "VERIFIED":
                            vx, vl = r2.vtime(out, i, x, m), r2.vtime(out, i, l, m)
                            if vx and vl: lr.append(math.log(max(vx, 0.05) / max(vl, 0.05)))
            tcheck = {a: sum(1 for i in I if data[(i, a, m)]["verdict"] == "TIMEOUT-CHECK") for a in XS + LS}
            if lr:
                print("beside: checker time ratio X/L over cross pairs both VERIFIED: %.3f (%d ratios); checks over 3 600 s %s" % (
                    math.exp(sum(lr) / len(lr)), len(lr), tcheck))
        for i in I:
            if "road-cons" in i:
                print("beside: %s X %s / L %s" % (i, " ".join("%s" % ("%.1f" % data[(i, x, m)]["t"] if ac.complete(data[(i, x, m)]) else "-") for x in XS),
                                                 " ".join("%s" % ("%.1f" % data[(i, l, m)]["t"] if ac.complete(data[(i, l, m)]) else "-") for l in LS)))
        mv = []
        for i in I:
            nx = sum(1 for x in XS if ac.complete(data[(i, x, m)])); nl = sum(1 for l in LS if ac.complete(data[(i, l, m)]))
            if nx != nl: mv.append((nx - nl, i, nx, nl))
        print("\ninstances whose completions differ (X side / L side out of 4), the largest differences first:")
        for dlt, i, nx, nl in sorted(mv, key=lambda t: (-abs(t[0]), t[1]))[:30]:
            print("  %+d %s (%s): %d / %d" % (dlt, i, fam.get(i, "?"), nx, nl))
        print("  %d instances; sum of differences %+d (= 4 net_bar)" % (len(mv), sum(t[0] for t in mv)))
    print("")
    if not only_null:
        both = len(verdicts) == 2 and all(verdicts.values())
        print("cut PASSES IN BOTH MODES: %s" % ("YES" if both else ("NO" if len(verdicts) == 2 else "INCOMPLETE")))


if __name__ == "__main__":
    main(sys.argv)
