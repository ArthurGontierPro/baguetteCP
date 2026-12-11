#!/usr/bin/env python3
"""D-0347 (agent-recseed): BAGUETTE_MINIMISE=rec against the default, MEANS over four draws of each side.

    recseed_rule.py IDS FAMILIES OUT_NEW FZN_DIR --seedout OUT_D0345 [--null]

The X side is M, MS1, MS2, MS3 (BAGUETTE_MINIMISE=rec, with BAGUETTE_SEED unset, 1, 2, 3); the L side is L (the
default, run again in this campaign as its control) and S1, S2, S3 (BAGUETTE_SEED=1, 2, 3), read from OUT_NEW when
they are there (rerun) and from D-0345's OUT_D0345 otherwise (reused). The runs are read through analyse.py's own
load_run and arms_compare, so complete, has_value and verdict are those D-0339, D-0343 and D-0345 read.

The statistics, in one mode, written in D-0347 section 3 before the runs:
    net_bar   = mean complete(X side) - mean complete(L side)  (= the mean of the 16 cross nets x vs l)
    share_bar = the mean over the 16 cross pairs (x, l) of share(x vs l), each pair's share D-0339's
    time_bar  = the geometric mean of time(x) / time(l) over every cross pair and every instance both complete,
                with a 95 % bootstrap interval that resamples INSTANCES (each with all its ratios)
    stops_bar = mean stops(X side) - mean stops(L side);  rejected = rejected proofs of the X side
The floor: nb_M = nb_T / 2, m_M = (m_T - 0.05) / 2 + 0.05, sf_M = max(sf_T / 2, 0.25), D-0345's floor scaled to a
mean of four draws against a mean of four, raised to the spread of the 2-against-2 splits of D-0345's four default
draws scaled to 4 against 4 when that is larger (--null prints them). X BEATS L in a mode iff
    (a) share_bar >= 0.5 + m_M and net_bar >= -nb_M, or (a') net_bar > nb_M and share_bar >= 0.5 - m_M;
    (c) the interval of time_bar does not lie entirely above 1; (d) stops_bar <= sf_M; (e) no proof of X rejected.
Reported beside, deciding nothing: the four paired comparisons (M vs L, MSk vs Sk), D-0345's single-draw rule on M
vs L, and the net on and off D-0345's fragile set F."""
import math, os, random, sys, statistics
from collections import defaultdict

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import analyse as an  # noqa: E402
import seed_rule as sr  # noqa: E402  (compare, verdict, fmt_run)

ac = an.ac
XS = ["M", "MS1", "MS2", "MS3"]
LS = ["L", "S1", "S2", "S3"]
PAIRS = list(zip(XS, LS))
# D-0345 section 5: the trajectory floor and the timing floor, per mode
NB_T = {"N": 7, "P": 7}
M_T = {"N": 0.121, "P": 0.126}
SF_T = {"N": 0, "P": 0}
TIMING = {"N": (1, 0.055), "P": (1, 0.063)}


def load_arm(ids, out, fzn, a, sense):
    d = {}
    for i in ids:
        for m in "NP":
            n = os.path.join(out, "%s.%s%s" % (i, a, m))
            if os.path.exists(n + ".done"):
                s, o = sense[i]
                d[(i, a, m)] = an.load_run(n, s, o, m == "N")
    return d


def cross(ids, data, xs, ls, m):
    """the means over every pair (x in xs, l in ls)"""
    comp = lambda a: sum(1 for i in ids if ac.complete(data[(i, a, m)]))
    net = statistics.mean(comp(x) for x in xs) - statistics.mean(comp(l) for l in ls)
    shares, per_inst = [], defaultdict(list)
    for x in xs:
        for l in ls:
            r = sr.compare(ids, {**{(i, "B", m): data[(i, l, m)] for i in ids}, **{(i, "A", m): data[(i, x, m)] for i in ids}},
                           "B", "A", m)
            shares.append(r["share"])
            for i in ids:
                p, q = data[(i, l, m)], data[(i, x, m)]
                if ac.complete(p) and ac.complete(q) and p["t"] and q["t"]:
                    per_inst[i].append(math.log(max(q["t"], 0.05) / max(p["t"], 0.05)))
    stops = lambda a: sum(1 for i in ids if data[(i, a, m)]["rc"] in (5, 137))
    rej = sum(1 for x in xs for i in ids if data[(i, x, m)]["verdict"] == "REJECTED")
    keys = sorted(per_inst)
    allr = [v for k in keys for v in per_inst[k]]
    ci = None
    if allr:
        g = math.exp(sum(allr) / len(allr)); rnd = random.Random(347); bs = []
        for _ in range(2000):
            s = n = 0
            for _k in keys:
                v = per_inst[keys[rnd.randrange(len(keys))]]; s += sum(v); n += len(v)
            bs.append(math.exp(s / n))
        bs.sort(); ci = (g, bs[49], bs[1949], len(allr), len(keys))
    return dict(net=net, share=statistics.mean(shares), shares=shares, ci=ci,
                stops=statistics.mean(stops(x) for x in xs) - statistics.mean(stops(l) for l in ls),
                rej=rej, comp_x=[comp(x) for x in xs], comp_l=[comp(l) for l in ls])


def null(ids, data, m):
    """D-0345's four default draws L, S1, S2, S3 split two against two; scaled by 1/sqrt(2) to four against four"""
    out = []
    for other in ["S1", "S2", "S3"]:
        a = ["L", other]; b = [s for s in ["S1", "S2", "S3"] if s != other]
        r = cross(ids, data, a, b, m)
        out.append((a, b, r["net"], r["share"]))
    return out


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
    new, fzn = args[2], args[3]
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in ids}
    old_d = {}
    for a in ["L", "Lb", "S1", "S2", "S3"]:
        old_d.update(load_arm(ids, old, fzn, a, sense))
    floor = {}
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        L = [i for i in ids if all((i, a, m) in old_d for a in LS)]
        sp = null(L, old_d, m)
        sc = 1 / math.sqrt(2)
        nbs = max(abs(x[2]) for x in sp) * sc; ms = max(abs(x[3] - 0.5) for x in sp) * sc
        nb = max(NB_T[m] / 2, nbs); mg = max((M_T[m] - 0.05) / 2, ms) + 0.05; sf = max(SF_T[m] / 2, 0.25)
        floor[m] = (nb, mg, sf)
        print("## %s: D-0345's four default draws split two against two (%d instances)" % (mode, len(L)))
        for a, b, n, s in sp:
            print("  %s vs %s: net %+.2f, share %.3f  (scaled to 4 vs 4: net %.2f, |share-0.5| %.3f)" % (
                "+".join(a), "+".join(b), n, s, abs(n) * sc, abs(s - 0.5) * sc))
        comps = [sum(1 for i in L if ac.complete(old_d[(i, a, m)])) for a in LS]
        sd = statistics.stdev(comps)
        print("  complete per draw %s, sd %.2f, so a 4-against-4 mean net has sd about %.2f" % (comps, sd, sd / math.sqrt(2)))
        print("  floor on means: nb_M %.2f (D-0345 nb_T/2 %.2f, splits %.2f), m_M %.3f (D-0345 %.3f, splits %.3f), sf_M %.2f\n" % (
            nb, NB_T[m] / 2, nbs, mg, (M_T[m] - 0.05) / 2 + 0.05, ms + 0.05, sf))
    if only_null:
        return
    data = dict(old_d)
    reused = {}
    for a in XS + LS:
        d = load_arm(ids, new, fzn, a, sense)
        if d or a not in ("S1", "S2", "S3"):
            for kk in [kk for kk in data if kk[1] == a]: del data[kk]
            data.update(d); reused[a] = False
        else:
            reused[a] = True
    print("L side: %s" % ", ".join("%s %s" % (a, "reused from D-0345" if reused.get(a) else "this campaign") for a in LS))
    verdicts = {}
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        I = [i for i in ids if all((i, a, m) in data for a in XS + LS)]
        if len(I) < len(ids):
            print("\n%s: %d of %d instances have every run; INCOMPLETE" % (mode, len(I), len(ids)))
            if not I: continue
        print("\n# %s, %d instances\n" % (mode, len(I)))
        # same context: this campaign's L against D-0345's L (the timing floor of D-0345 section 5)
        if not reused.get("L"):
            r = sr.compare(I, data, "L", "L", m, data_b=old_d)
            nb0, m0 = TIMING[m]
            same = abs(r["net"]) <= nb0 and abs(r["share"] - 0.5) <= m0
            print("this L against D-0345's L: net %+d, share %.3f, time %s; within D-0345's timing floor (|net| <= %d, |share-0.5| <= %.3f): %s" % (
                r["net"], r["share"], "%.3f [%.3f, %.3f] n=%d" % r["ci"] if r["ci"] else "-", nb0, m0, "YES" if same else "NO"))
            print("    gained %s; lost %s" % (", ".join(r["g"]) or "-", ", ".join(r["lo"]) or "-"))
        print("\npaired, each X draw against its L draw (deciding nothing):\n")
        sr.header(m, "its L draw")
        for x, l in PAIRS:
            r = sr.compare(I, {**{(i, "B", m): data[(i, l, m)] for i in I}, **{(i, "A", m): data[(i, x, m)] for i in I}}, "B", "A", m)
            print(sr.row("%s vs %s" % (x, l), r, m))
        print("\nevery arm against L (deciding nothing):\n")
        sr.header(m)
        res = {a: sr.compare(I, data, "L", a, m) for a in XS + LS}
        for a in LS + XS:
            print(sr.row(a, res[a], m))
        ok1, t1 = sr.verdict(res["M"], res["L"]["stops"], NB_T[m], M_T[m], SF_T[m])
        print("\nD-0345's single-draw rule on M vs L (deciding nothing): %s" % t1)
        c = cross(I, data, XS, LS, m)
        nb, mg, sf = floor[m]
        print("\nTHE MEANS: complete X side %s (mean %.2f), L side %s (mean %.2f)" % (
            c["comp_x"], statistics.mean(c["comp_x"]), c["comp_l"], statistics.mean(c["comp_l"])))
        ci = c["ci"]
        print("net_bar %+.2f; share_bar %.3f (16 pairs: %s); time_bar %s; stops_bar %+.2f; rejected %d" % (
            c["net"], c["share"], " ".join("%.3f" % s for s in c["shares"]),
            "%.3f [%.3f, %.3f] (%d ratios, %d instances)" % ci if ci else "-", c["stops"], c["rej"]))
        ca = c["share"] >= 0.5 + mg and c["net"] >= -nb
        ca2 = c["net"] > nb and c["share"] >= 0.5 - mg
        cc = not (ci and ci[1] > 1.0)
        cd = c["stops"] <= sf
        ce = c["rej"] == 0
        okm = (ca or ca2) and cc and cd and ce
        verdicts[m] = okm
        print("RULE ON MEANS: (a) share %.3f >= %.3f and net %+.2f >= -%.2f: %s; (a') net %+.2f > %.2f and share %.3f >= %.3f: %s; "
              "(c) time %s; (d) stops %+.2f <= %.2f: %s; (e) rejected %d: %s => %s" % (
                  c["share"], 0.5 + mg, c["net"], nb, "yes" if ca else "no", c["net"], nb, c["share"], 0.5 - mg,
                  "yes" if ca2 else "no", "ok" if cc else "ENTIRELY ABOVE 1", c["stops"], sf, "ok" if cd else "NO",
                  c["rej"], "ok" if ce else "NO", "BEATS L" if okm else "does not beat L"))
        # beside: the instances the X side and the L side complete a different number of times
        mv = []
        for i in I:
            nx = sum(1 for x in XS if ac.complete(data[(i, x, m)])); nl = sum(1 for l in LS if ac.complete(data[(i, l, m)]))
            if nx != nl: mv.append((nx - nl, i, nx, nl))
        mv.sort()
        print("\ninstances whose completions differ (X side / L side out of 4), the largest differences first:")
        for dlt, i, nx, nl in sorted(mv, key=lambda t: (-abs(t[0]), t[1]))[:30]:
            print("  %+d %s (%s): %d / %d" % (dlt, i, fam.get(i, "?"), nx, nl))
        print("  %d instances; sum of differences %+d (= 4 net_bar)" % (len(mv), sum(t[0] for t in mv)))
    print("")
    both = len(verdicts) == 2 and all(verdicts.values())
    print("rec BEATS L IN BOTH MODES on means: %s" % ("YES" if both else ("NO" if len(verdicts) == 2 else "INCOMPLETE")))


if __name__ == "__main__":
    main(sys.argv)
