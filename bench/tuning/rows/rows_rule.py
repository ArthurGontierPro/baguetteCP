#!/usr/bin/env python3
"""D-0359 (agent-richrows) step 2: does a family's row pay under `C` (D-0356)? Means over four seeded draws of each
side, D-0347's rule on means, with the floor measured on the family's own instances from this campaign's C side.

    rows_rule.py IDS_DIR OUT FZN_DIR FAMILIES_TSV [FAMILY ...]

IDS_DIR/FAMILY.ids lists the instances that hold the family (rows_jobs.py's input); OUT is the union of the nodes'
out/ directories; FAMILIES_TSV maps an instance to its problem class (pbcamp's families.tsv). costas 14 is read
beside, never in a verdict. For each family, in one mode, over its held-out instances I:

    the ROW side R and the side WITHOUT it N:
        alldiff     R = A AS1 AS2 AS3 (C + BAGUETTE_ALLDIFF_ROW=tight),  N = C CS1 CS2 CS3
        gcc         R = G GS1 GS2 GS3 (C + BAGUETTE_GCC_ROW=tight),      N = C side
        cumulative  R = C side (its row is on under C),                  N = K KS1 KS2 KS3 (C + BAGUETTE_CUMULATIVE_ROW=off)
        element     R = E ES1 ES2 ES3 (C + BAGUETTE_ELEMENT_ROW=on),     N = C side
    net_bar, share_bar, time_bar [95 %], stops_bar, rejected: pbcost4_rule.cross(I, data, R, N, m), unchanged;
    THE FLOOR, from the four C draws on I alone (D-0345's trajectory floor, then D-0347's formula on means):
        nb_T = max(max_k |net(CSk vs C)|, 1), m_T = max_k |share(CSk vs C) - 0.5| + 0.05,
        sf_T = max_k |stops(CSk) - stops(C)|, k = 1, 2, 3 (seed_rule.compare, single draws);
        the 2-against-2 splits of the C side ({C, CSk} against the other two), scaled by 1/sqrt(2);
        nb_M = max(nb_T / 2, splits' |net|), m_M = max((m_T - 0.05) / 2, splits' |share - 0.5|) + 0.05,
        sf_M = max(sf_T / 2, 0.25).
    R PASSES in the mode iff (a) share_bar >= 0.5 + m_M and net_bar >= -nb_M, or (a') net_bar > nb_M and
    share_bar >= 0.5 - m_M; (c) the interval of time_bar does not lie entirely above 1; (d) stops_bar <= sf_M;
    (e) no proof of either side is rejected.
The family's row PAYS iff R passes in both modes. For cumulative the converse is read too (N against R, the same
items): if N passes in both modes, the row COSTS under C. Reported beside, deciding nothing: costas 14, the instances
whose completions differ between the sides with their class, every draw's completions."""
import math, os, statistics, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "cdcl"))
import analyse as an  # noqa: E402
import seed_rule as sr  # noqa: E402
import pbcost4_rule as pr  # noqa: E402  (load_arm, cross: never a copy)

ac = an.ac
CS = ["C", "CS1", "CS2", "CS3"]
SIDE = lambda L: [L, L + "S1", L + "S2", L + "S3"]
FAM = {"alldiff": (SIDE("A"), CS), "gcc": (SIDE("G"), CS), "cumulative": (CS, SIDE("K")),
       "element": (SIDE("E"), CS)}
EXTRA = "2011_costas-array_14"


def floor(I, data, m):
    singles = [sr.compare(I, data, "C", a, m) for a in CS[1:]]
    st0 = sum(1 for i in I if data[(i, "C", m)]["rc"] in (5, 137))
    nb_t = max(max(abs(r["net"]) for r in singles), 1)
    m_t = max(abs(r["share"] - 0.5) for r in singles) + 0.05
    sf_t = max(abs(r["stops"] - st0) for r in singles)
    sp = []
    for other in CS[1:]:
        a = ["C", other]; b = [s for s in CS[1:] if s != other]
        r = pr.cross(I, data, a, b, m)
        sp.append((a, b, r["net"], r["share"]))
    sc = 1 / math.sqrt(2)
    nbs = max(abs(x[2]) for x in sp) * sc
    ms = max(abs(x[3] - 0.5) for x in sp) * sc
    return dict(singles=singles, nb_t=nb_t, m_t=m_t, sf_t=sf_t, splits=sp, nbs=nbs, ms=ms,
                nb=max(nb_t / 2, nbs), mg=max((m_t - 0.05) / 2, ms) + 0.05, sf=max(sf_t / 2, 0.25))


def judge(I, data, R, N, m, f):
    c = pr.cross(I, data, R, N, m)
    rej_n = sum(1 for a in N for i in I if data[(i, a, m)]["verdict"] == "REJECTED")
    ci = c["ci"]
    ca = c["share"] >= 0.5 + f["mg"] and c["net"] >= -f["nb"]
    ca2 = c["net"] > f["nb"] and c["share"] >= 0.5 - f["mg"]
    cc = not (ci and ci[1] > 1.0)
    cd = c["stops"] <= f["sf"]
    ce = c["rej"] == 0 and rej_n == 0
    return c, rej_n, (ca, ca2, cc, cd, ce), (ca or ca2) and cc and cd and ce


def main(argv):
    idsdir, out, fzn, famtsv = argv[1:5]
    fams = argv[5:] or ["alldiff", "gcc", "cumulative"]
    cls = {}
    for l in open(famtsv):
        x = l.rstrip("\n").split("\t")
        if len(x) >= 2: cls[x[0]] = x[1]
    pays = {}
    for fam in fams:
        R, N = FAM[fam]
        ids = [l.strip() for l in open(os.path.join(idsdir, fam + ".ids")) if l.strip() and not l.startswith("#")]
        held = [i for i in ids if i != EXTRA]
        every = ids
        sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in every}
        data = {}
        for a in sorted(set(R + N)):
            data.update(pr.load_arm(every, out, sense, a))
        print("\n" + "=" * 100 + "\n%s: %d held-out instances; R = %s, N = %s" % (fam, len(held), " ".join(R), " ".join(N)))
        ok = {}
        for m, mode in (("N", "without proof"), ("P", "with proof")):
            I = [i for i in held if all((i, a, m) in data for a in set(R + N))]
            if len(I) < len(held):
                print("\n%s: %d of %d instances have every run; INCOMPLETE" % (mode, len(I), len(held)))
            if not I:
                continue
            f = floor(I, data, m)
            print("\n# %s, %s, %d instances\n" % (fam, mode, len(I)))
            print("the floor, from the C side on these instances:")
            for a, r in zip(CS[1:], f["singles"]):
                print("  %s vs C: net %+d, share %.3f, stops %d" % (a, r["net"], r["share"], r["stops"]))
            for a, b, n, s in f["splits"]:
                print("  %s vs %s: net %+.2f, share %.3f" % ("+".join(a), "+".join(b), n, s))
            print("  nb_T %d, m_T %.3f, sf_T %d; splits scaled: net %.2f, |share-0.5| %.3f" % (
                f["nb_t"], f["m_t"], f["sf_t"], f["nbs"], f["ms"]))
            print("  FLOOR nb_M %.2f, m_M %.3f, sf_M %.2f" % (f["nb"], f["mg"], f["sf"]))
            print("\nevery arm against C (single draws, deciding nothing):\n")
            sr.header(m, "C")
            for a in sorted(set(R + N), key=lambda a: (a not in CS, a)):
                print(sr.row(a, sr.compare(I, data, "C", a, m), m))
            c, rej_n, items, okm = judge(I, data, R, N, m, f)
            ci = c["ci"]
            print("\nTHE MEANS: complete R %s (mean %.2f), N %s (mean %.2f)" % (
                c["comp_x"], statistics.mean(c["comp_x"]), c["comp_l"], statistics.mean(c["comp_l"])))
            print("net_bar %+.2f; share_bar %.3f; time_bar %s; stops_bar %+.2f; rejected R %d, N %d" % (
                c["net"], c["share"], "%.3f [%.3f, %.3f] (%d ratios, %d instances)" % ci if ci else "-",
                c["stops"], c["rej"], rej_n))
            ca, ca2, cc, cd, ce = items
            print("RULE: (a) share %.3f >= %.3f and net %+.2f >= -%.2f: %s; (a') net %+.2f > %.2f and share %.3f >= %.3f: %s; "
                  "(c) time %s; (d) stops %+.2f <= %.2f: %s; (e) rejected: %s => %s" % (
                      c["share"], 0.5 + f["mg"], c["net"], f["nb"], "yes" if ca else "no", c["net"], f["nb"],
                      c["share"], 0.5 - f["mg"], "yes" if ca2 else "no", "ok" if cc else "ENTIRELY ABOVE 1",
                      c["stops"], f["sf"], "ok" if cd else "NO", "ok" if ce else "NO",
                      "R PASSES" if okm else "R does not pass"))
            ok[m] = okm
            if fam == "cumulative":
                c2, _, _, ok2 = judge(I, data, N, R, m, f)
                print("CONVERSE (N against R): net_bar %+.2f, share_bar %.3f => %s" % (
                    c2["net"], c2["share"], "N PASSES (the row costs)" if ok2 else "N does not pass"))
                ok["rev" + m] = ok2
            mv = []
            for i in I:
                nr = sum(1 for a in R if ac.complete(data[(i, a, m)])); nn = sum(1 for a in N if ac.complete(data[(i, a, m)]))
                if nr != nn: mv.append((nr - nn, i, nr, nn))
            print("\ninstances whose completions differ (R / N out of 4):")
            for d, i, nr, nn in sorted(mv, key=lambda t: (-abs(t[0]), t[1])):
                print("  %+d %s (%s): %d / %d" % (d, i, cls.get(i, "?"), nr, nn))
            print("  %d instances; sum %+d (= 4 net_bar)" % (len(mv), sum(t[0] for t in mv)))
            if EXTRA in ids and all((EXTRA, a, m) in data for a in set(R + N)):
                nr = [ac.complete(data[(EXTRA, a, m)]) for a in R]; nn = [ac.complete(data[(EXTRA, a, m)]) for a in N]
                print("costas 14 beside: R %d/4, N %d/4" % (sum(nr), sum(nn)))
        both = ok.get("N") and ok.get("P")
        pays[fam] = both
        line = "%s: THE ROW %s" % (fam, "PAYS (R passes in both modes)" if both else "does not pay")
        if fam == "cumulative":
            line += "; the converse: %s" % ("THE ROW COSTS (N passes in both modes)" if ok.get("revN") and ok.get("revP") else "no cost shown")
        print("\n" + line)
    print("\nSUMMARY: " + "; ".join("%s %s" % (f, "PAYS" if v else "no") for f, v in pays.items()))
    print("ROWS PAY (at least one family): %s" % ("YES" if any(pays.values()) else "NO"))


if __name__ == "__main__":
    main(sys.argv)
