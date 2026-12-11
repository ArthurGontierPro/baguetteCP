#!/usr/bin/env python3
"""D-0349 (agent-recseed): the confirmatory campaign of BAGUETTE_MINIMISE=rec on FRESH seeds, and the rule for a
candidate whose gain is speed.

    recseed2_rule.py IDS FAMILIES OUT FZN_DIR --seedout OUT_D0345 [--null]

The X side is MS4, MS5, MS6 (rec and BAGUETTE_SEED=4, 5, 6), the L side LS4, LS5, LS6 (BAGUETTE_SEED=4, 5, 6 alone),
all in OUT. No run of D-0345 or D-0347 enters the verdict: OUT_D0345 is read only for the floor (--null prints it),
which was fixed in D-0349 section 3 before the runs. The statistics are recseed_rule.py's cross means (D-0347
section 3) over 3 x 3 = 9 cross pairs.

The rule, in each mode (D-0349 section 3):
    (a) the ONE-SIDED test of time_bar: the 95th percentile of its bootstrap (the upper bound of a two-sided 90 %
        interval) lies below 1 (the orchestrator's amendment, D-0349 section 3, before any run);
    (b) net_bar >= -nb3, nb3 the floor of three draws against three;
    (c) share_bar >= 0.5;
    (d) no proof of the X side rejected, and stops_bar <= 0 (no more stops than the L side);
    (e) no codes instance lost in a majority of draws (the held-out set has none: vacuous, reported).
Reported beside, deciding nothing: each draw against its own seed, the checker's time ratio where both verify, the
instances whose completions differ, and the checks over 3 600 s."""
import math, os, random, statistics, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import analyse as an  # noqa: E402
import seed_rule as sr  # noqa: E402
import recseed_rule as rr  # noqa: E402

ac = an.ac
XS = ["MS4", "MS5", "MS6"]
LS = ["LS4", "LS5", "LS6"]
NB_T = {"N": 7, "P": 7}
SCALE3 = math.sqrt(2 / 3)  # a 2-against-2 mean net (sd sigma) to 3 against 3 (sd sigma * sqrt(2/3))


def floor3(ids, old, fzn, sense):
    d = {}
    for a in ["L", "S1", "S2", "S3"]:
        d.update(rr.load_arm(ids, old, fzn, a, sense))
    out = {}
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        I = [i for i in ids if all((i, a, m) in d for a in ["L", "S1", "S2", "S3"])]
        sp = rr.null(I, d, m)
        nbs = max(abs(x[2]) for x in sp) * SCALE3
        nb = max(NB_T[m] / math.sqrt(3), nbs)
        out[m] = nb
        print("%s: splits' nets %s scaled to 3 vs 3: %s; nb_T/sqrt(3) %.2f; nb3 %.2f" % (
            mode, " ".join("%+.2f" % x[2] for x in sp), " ".join("%.2f" % (abs(x[2]) * SCALE3) for x in sp),
            NB_T[m] / math.sqrt(3), nb))
    return out


def p95(ids, data, xs, ls, m):
    """the one-sided bound of (a): recseed_rule.cross's bootstrap (instances resampled with all their cross ratios,
    the same seed 347), its 95th percentile"""
    per = {}
    for i in ids:
        for x in xs:
            for l in ls:
                p, q = data[(i, l, m)], data[(i, x, m)]
                if ac.complete(p) and ac.complete(q) and p["t"] and q["t"]:
                    per.setdefault(i, []).append(math.log(max(q["t"], 0.05) / max(p["t"], 0.05)))
    k = sorted(per)
    if not k:
        return None
    rnd = random.Random(347); bs = []
    for _ in range(2000):
        s = n = 0
        for _k in k:
            v = per[k[rnd.randrange(len(k))]]; s += sum(v); n += len(v)
        bs.append(math.exp(s / n))
    bs.sort()
    return bs[1899]


def vtime(out, i, a, m):
    try:
        t = open(os.path.join(out, "%s.%s%s.vtime" % (i, a, m))).read().split()
        return float(t[t.index("VTIME") + 1])
    except (OSError, ValueError, IndexError):
        return None


def main(argv):
    args = argv[1:]
    k = args.index("--seedout"); old = args[k + 1]; del args[k:k + 2]
    only_null = "--null" in args
    if only_null: args.remove("--null")
    ids = [l.strip() for l in open(args[0]) if l.strip() and not l.startswith("#")]
    fam = {}
    for l in open(args[1]):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 2: fam[f[0]] = f[1]
    out, fzn = args[2], args[3]
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in ids}
    nb3 = floor3(ids, old, fzn, sense)
    if only_null:
        return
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
        print("\n# %s, %d instances\n" % (mode, len(I)))
        print("each draw against its own seed (deciding nothing):\n")
        sr.header(m, "its seed")
        for x, l in zip(XS, LS):
            r = sr.compare(I, {**{(i, "B", m): data[(i, l, m)] for i in I}, **{(i, "A", m): data[(i, x, m)] for i in I}}, "B", "A", m)
            print(sr.row("%s vs %s" % (x, l), r, m))
        print("\nevery arm against LS4 (deciding nothing):\n")
        sr.header(m, "LS4")
        for a in LS + XS:
            print(sr.row(a, sr.compare(I, data, "LS4", a, m), m))
        c = rr.cross(I, data, XS, LS, m)
        ci = c["ci"]
        print("\nTHE MEANS: complete X side %s (mean %.2f), L side %s (mean %.2f)" % (
            c["comp_x"], statistics.mean(c["comp_x"]), c["comp_l"], statistics.mean(c["comp_l"])))
        print("net_bar %+.2f; share_bar %.3f (9 pairs: %s); time_bar %s; stops_bar %+.2f; rejected %d" % (
            c["net"], c["share"], " ".join("%.3f" % s for s in c["shares"]),
            "%.3f [%.3f, %.3f] (%d ratios, %d instances)" % ci if ci else "-", c["stops"], c["rej"]))
        lost_codes = [i for i in codes if sum(1 for x in XS if ac.complete(data[(i, x, m)])) <
                      sum(1 for l in LS if ac.complete(data[(i, l, m)])) and
                      sum(1 for x in XS if not ac.complete(data[(i, x, m)])) >= 2 and
                      sum(1 for l in LS if ac.complete(data[(i, l, m)])) >= 2]
        b95 = p95(I, data, XS, LS, m)
        ca = b95 is not None and b95 < 1.0
        cb = c["net"] >= -nb3[m]
        cc = c["share"] >= 0.5
        cd = c["rej"] == 0 and c["stops"] <= 0
        ce = not lost_codes
        ok = ca and cb and cc and cd and ce
        verdicts[m] = ok
        print("RULE: (a) time_bar %s, one-sided bound (95th percentile) %s < 1: %s; (b) net %+.2f >= -%.2f: %s; (c) share %.3f >= 0.5: %s; "
              "(d) rejected %d, stops %+.2f <= 0: %s; (e) codes instances %d, lost in a majority of draws %s: %s => %s" % (
                  "%.3f" % ci[0] if ci else "-", "%.3f" % b95 if b95 else "-", "yes" if ca else "NO", c["net"], nb3[m], "yes" if cb else "NO",
                  c["share"], "yes" if cc else "NO", c["rej"], c["stops"], "yes" if cd else "NO", len(codes),
                  ", ".join(lost_codes) or "none", "yes" if ce else "NO", "PASSES" if ok else "FAILS"))
        tcheck = {a: sum(1 for i in I if data[(i, a, m)]["verdict"] == "TIMEOUT-CHECK") for a in XS + LS}
        if m == "P":
            lr = []
            for i in I:
                for x in XS:
                    for l in LS:
                        if data[(i, x, m)]["verdict"] == "VERIFIED" and data[(i, l, m)]["verdict"] == "VERIFIED":
                            vx, vl = vtime(out, i, x, m), vtime(out, i, l, m)
                            if vx and vl: lr.append(math.log(max(vx, 0.05) / max(vl, 0.05)))
            if lr:
                print("beside: checker time ratio X/L over cross pairs both VERIFIED: %.3f (%d ratios); checks over 3 600 s %s" % (
                    math.exp(sum(lr) / len(lr)), len(lr), tcheck))
        mv = []
        for i in I:
            nx = sum(1 for x in XS if ac.complete(data[(i, x, m)])); nl = sum(1 for l in LS if ac.complete(data[(i, l, m)]))
            if nx != nl: mv.append((nx - nl, i, nx, nl))
        print("\ninstances whose completions differ (X side / L side out of 3), the largest differences first:")
        for dlt, i, nx, nl in sorted(mv, key=lambda t: (-abs(t[0]), t[1]))[:30]:
            print("  %+d %s (%s): %d / %d" % (dlt, i, fam.get(i, "?"), nx, nl))
        print("  %d instances; sum of differences %+d (= 3 net_bar)" % (len(mv), sum(t[0] for t in mv)))
    print("")
    both = len(verdicts) == 2 and all(verdicts.values())
    print("rec PASSES IN BOTH MODES: %s" % ("YES" if both else ("NO" if len(verdicts) == 2 else "INCOMPLETE")))


if __name__ == "__main__":
    main(sys.argv)
