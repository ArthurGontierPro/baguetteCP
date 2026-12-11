#!/usr/bin/env python3
"""D-0348 (agent-pbcost4): the single PB analysis (P) against the CDCL loop with clauses (L, the default), MEANS over
four draws of each side, D-0347's rule on means with its floor measured in this campaign.

    pbcost4_rule.py HELDOUT_IDS CODES_IDS FAMILIES OUT FZN_DIR [--null]

The P side is P, PS1, PS2, PS3 (BAGUETTE_PB_ONLY=on BAGUETTE_PB_WAKE=count BAGUETTE_PB_CLAUSE=rowclause, with
BAGUETTE_SEED unset, 1, 2, 3); the L side is L, S1, S2, S3 (no switch, with BAGUETTE_SEED unset, 1, 2, 3). Every arm
is run in this campaign (OUT, the union of the three nodes' out/ directories). The runs are read through analyse.py's
own load_run and seed_rule.py's compare, so complete, has_value and verdict are those D-0339 to D-0347 read.

The statistics, in one mode, over the 400 held-out instances (D-0347 section 3, written before the runs):
    net_bar   = mean complete(P side) - mean complete(L side)  (= the mean of the 16 cross nets)
    share_bar = the mean over the 16 cross pairs (x, l) of share(x vs l), each pair's share D-0339's
    time_bar  = the geometric mean of time(x) / time(l) over every cross pair and every instance both complete,
                with a 95 % bootstrap interval that resamples INSTANCES (each with all its ratios)
    stops_bar = mean stops(P side) - mean stops(L side);  rejected = rejected proofs of the P side
The floor (D-0348 section 5): D-0347's formula with the 2-against-2 splits taken from THIS campaign's four L-side
draws: nb_M = max(nb_T / 2, splits), m_M = max((m_T - 0.05) / 2, splits) + 0.05, sf_M = max(sf_T / 2, 0.25), with
D-0345's nb_T 7, m_T 0.121 / 0.126, sf_T 0. P BEATS L in a mode iff
    (a) share_bar >= 0.5 + m_M and net_bar >= -nb_M, or (a') net_bar > nb_M and share_bar >= 0.5 - m_M;
    (c) the interval of time_bar does not lie entirely above 1; (d) stops_bar <= sf_M; (e) no proof of P rejected.
The codes (D-0338 point (iii), read on draws): a codes instance is LOST by P in a mode iff the L side completes it
(VERIFIED with proof) in at least two more of its four draws than the P side does; a difference of one draw is
listed and decides nothing. P becomes the default iff it beats L in both modes and loses no codes instance.
Reported beside, deciding nothing: every arm against L, the four paired comparisons (P vs L, PSk vs Sk), D-0346's
single-draw rule on P vs L, the instances whose completions differ between the sides, costas 14."""
import math, os, random, sys, statistics
from collections import defaultdict

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import analyse as an  # noqa: E402
import seed_rule as sr  # noqa: E402  (compare, row, header)

ac = an.ac
XS = os.environ.get("XARMS", "P PS1 PS2 PS3").split()  # D-0352 reads Q QS1 QS2 QS3
LS = ["L", "S1", "S2", "S3"]
PAIRS = list(zip(XS, LS))
NB_T = {"N": 7, "P": 7}
M_T = {"N": 0.121, "P": 0.126}
SF_T = {"N": 0, "P": 0}


def load_arm(ids, out, sense, a):
    d = {}
    for i in ids:
        for m in "NP":
            n = os.path.join(out, "%s.%s%s" % (i, a, m))
            if os.path.exists(n + ".done"):
                s, o = sense[i]
                d[(i, a, m)] = an.load_run(n, s, o, m == "N")
    return d


def cross(ids, data, xs, ls, m):
    comp = lambda a: sum(1 for i in ids if ac.complete(data[(i, a, m)]))
    net = statistics.mean(comp(x) for x in xs) - statistics.mean(comp(l) for l in ls)
    shares, per_inst = [], defaultdict(list)
    for x in xs:
        for l in ls:
            r = sr.compare(ids, {**{(i, "B", m): data[(i, l, m)] for i in ids},
                                 **{(i, "A", m): data[(i, x, m)] for i in ids}}, "B", "A", m)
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
        g = math.exp(sum(allr) / len(allr)); rnd = random.Random(348); bs = []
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
    """this campaign's four L-side draws split two against two, scaled by 1/sqrt(2) to four against four"""
    out = []
    for other in ["S1", "S2", "S3"]:
        a = ["L", other]; b = [s for s in ["S1", "S2", "S3"] if s != other]
        r = cross(ids, data, a, b, m)
        out.append((a, b, r["net"], r["share"]))
    return out


def main(argv):
    args = argv[1:]
    only_null = "--null" in args
    if only_null: args.remove("--null")
    held = [l.split("\t")[0].strip() for l in open(args[0]) if l.strip() and not l.startswith("#")]
    codes = [l.split("\t")[0].strip() for l in open(args[1]) if l.strip() and not l.startswith("#")]
    fam = {}
    for l in open(args[2]):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 2: fam[f[0]] = f[1]
    out, fzn = args[3], args[4]
    extra = ["2011_costas-array_14"] if os.path.exists(os.path.join(fzn, "2011_costas-array_14.baguette.fzn")) else []
    every = held + codes + extra
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in every}
    data = {}
    for a in XS + LS:
        data.update(load_arm(every, out, sense, a))
    verdicts, floor = {}, {}
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        I = [i for i in held if all((i, a, m) in data for a in XS + LS)]
        if not I:
            print("%s: no instance has every run" % mode); continue
        if len(I) < len(held):
            print("\n%s: %d of %d held-out instances have every run; INCOMPLETE" % (mode, len(I), len(held)))
        sp = null(I, data, m)
        sc = 1 / math.sqrt(2)
        nbs = max(abs(x[2]) for x in sp) * sc; ms = max(abs(x[3] - 0.5) for x in sp) * sc
        nb = max(NB_T[m] / 2, nbs); mg = max((M_T[m] - 0.05) / 2, ms) + 0.05; sf = max(SF_T[m] / 2, 0.25)
        floor[m] = (nb, mg, sf)
        print("\n# %s, %d held-out instances\n" % (mode, len(I)))
        print("this campaign's four L-side draws split two against two:")
        for a, b, n, s in sp:
            print("  %s vs %s: net %+.2f, share %.3f  (scaled to 4 vs 4: net %.2f, |share-0.5| %.3f)" % (
                "+".join(a), "+".join(b), n, s, abs(n) * sc, abs(s - 0.5) * sc))
        comps = [sum(1 for i in I if ac.complete(data[(i, a, m)])) for a in LS]
        print("  complete per L draw %s, sd %.2f" % (comps, statistics.stdev(comps)))
        print("  floor on means: nb_M %.2f (nb_T/2 %.2f, splits %.2f), m_M %.3f (from nb_T %.3f, splits %.3f), sf_M %.2f" % (
            nb, NB_T[m] / 2, nbs, mg, (M_T[m] - 0.05) / 2 + 0.05, ms + 0.05, sf))
        if only_null: continue
        print("\nevery arm against L (deciding nothing):\n")
        sr.header(m)
        res = {a: sr.compare(I, data, "L", a, m) for a in XS + LS}
        for a in LS + XS:
            print(sr.row(a, res[a], m))
        print("\npaired, each P draw against its L draw (deciding nothing):\n")
        sr.header(m, "its L draw")
        for x, l in PAIRS:
            r = sr.compare(I, {**{(i, "B", m): data[(i, l, m)] for i in I}, **{(i, "A", m): data[(i, x, m)] for i in I}}, "B", "A", m)
            print(sr.row("%s vs %s" % (x, l), r, m))
        c = cross(I, data, XS, LS, m)
        print("\nTHE MEANS: complete P side %s (mean %.2f), L side %s (mean %.2f)" % (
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
        mv = []
        for i in I:
            nx = sum(1 for x in XS if ac.complete(data[(i, x, m)])); nl = sum(1 for l in LS if ac.complete(data[(i, l, m)]))
            if nx != nl: mv.append((nx - nl, i, nx, nl))
        print("\ninstances whose completions differ (P side / L side out of 4), the largest differences first:")
        for dlt, i, nx, nl in sorted(mv, key=lambda t: (-abs(t[0]), t[1]))[:40]:
            print("  %+d %s (%s): %d / %d" % (dlt, i, fam.get(i, "?"), nx, nl))
        print("  %d instances; sum of differences %+d (= 4 net_bar)" % (len(mv), sum(t[0] for t in mv)))
    if only_null:
        return
    # the codes, point (iii), and costas 14, beside
    lost = []
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        print("\n# the codes and costas 14, %s (P side / L side completions out of 4, median times)\n" % mode)
        for i in codes + extra:
            if not all((i, a, m) in data for a in XS + LS):
                print("  %s: INCOMPLETE" % i); continue
            nx = sum(1 for x in XS if ac.complete(data[(i, x, m)])); nl = sum(1 for l in LS if ac.complete(data[(i, l, m)]))
            tx = [data[(i, x, m)]["t"] for x in XS if ac.complete(data[(i, x, m)])]
            tl = [data[(i, l, m)]["t"] for l in LS if ac.complete(data[(i, l, m)])]
            flag = ""
            if i in codes and nl - nx >= 2:
                flag = "  LOST (rule iii)"; lost.append((i, m))
            elif nl != nx:
                flag = "  (differs by %+d, a draw)" % (nx - nl) if abs(nx - nl) == 1 else "  (P gains %+d)" % (nx - nl)
            print("  %-34s P %d/4 %s  L %d/4 %s%s" % (i, nx, "%.0fs" % statistics.median(tx) if tx else "-",
                                                     nl, "%.0fs" % statistics.median(tl) if tl else "-", flag))
    print("")
    both = len(verdicts) == 2 and all(verdicts.values())
    print("P BEATS L IN BOTH MODES on means: %s" % ("YES" if both else ("NO" if len(verdicts) == 2 else "INCOMPLETE")))
    print("codes lost (rule iii): %s" % (", ".join("%s (%s)" % x for x in lost) if lost else "none"))
    print("P BECOMES THE DEFAULT: %s" % ("YES" if both and not lost else "NO"))


if __name__ == "__main__":
    main(sys.argv)
