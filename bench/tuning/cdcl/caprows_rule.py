#!/usr/bin/env python3
"""D-0377 (agent-caprows): stage A's decision of the seeded campaign `caprows`, written before the runs (D-0377
section 4): for ONE candidate, D-0359 section 4's family rule as D-0368 section 3 applied it, then the gate to stage B.

    caprows_rule.py NAME IDS_DIR OUT FZN_DIR FAMILIES_TSV

R = the candidate's side NAME, NAMES1, NAMES2, NAMES3; N = the default side L, S1, S2, S3. The statistics and the rule
are rows_rule.py's (`floor` and `judge`, imported, never copied), over each family's held-out instances (IDS_DIR/
FAMILY.ids, costas 14 beside), then over their union (IDS_DIR/union.ids less costas 14) for the gate. rows_rule.py
names the side whose four draws give the floor C, CS1, CS2, CS3, so the default side's runs are read under those
names as well (aliases in the data, the files are L*). The gate opens in a mode iff on the union R passes (a) or (a'),
(c), (d), (e), or the parity items (p1) net_bar >= -nb_M, (p2) share_bar >= 0.45, (p3) time_bar <= 1.05 and its
interval's upper bound <= 1.15, (p4) (d) and (e); it opens iff it opens in both modes."""
import os
import statistics
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.path.insert(0, os.path.join(here, "..", "rows"))
import analyse as an  # noqa: E402
import pbcost4_rule as pr  # noqa: E402
import rows_rule as rr  # noqa: E402
import seed_rule as sr  # noqa: E402

ac = an.ac
DEF = ["L", "S1", "S2", "S3"]
ALIAS = dict(zip(DEF, rr.CS))  # L -> C, S1 -> CS1, ...
EXTRA = rr.EXTRA


def load(ids, out, fzn, arms):
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in ids}
    data = {}
    for a in arms:
        data.update(pr.load_arm(ids, out, sense, a))
    for (i, a, m), r in list(data.items()):
        if a in ALIAS:
            data[(i, ALIAS[a], m)] = r
    return data


def verdict(name, I, data, R, N, m, gate):
    f = rr.floor(I, data, m)
    c, rej_n, (ca, ca2, cc, cd, ce), okm = rr.judge(I, data, R, N, m, f)
    ci = c["ci"]
    print("  floor nb_M %.2f, m_M %.3f, sf_M %.2f (nb_T %d, m_T %.3f, sf_T %d)" % (
        f["nb"], f["mg"], f["sf"], f["nb_t"], f["m_t"], f["sf_t"]))
    print("  complete R %s (mean %.2f), N %s (mean %.2f)" % (
        c["comp_x"], statistics.mean(c["comp_x"]), c["comp_l"], statistics.mean(c["comp_l"])))
    print("  net_bar %+.2f; share_bar %.3f; time_bar %s; stops_bar %+.2f; rejected R %d, N %d" % (
        c["net"], c["share"], "%.3f [%.3f, %.3f] (%d ratios, %d instances)" % ci if ci else "-", c["stops"], c["rej"],
        rej_n))
    print("  RULE: (a) %s, (a') %s, (c) %s, (d) %s, (e) %s => %s" % tuple(
        ["yes" if x else "no" for x in (ca, ca2, cc, cd, ce)] + ["R PASSES" if okm else "R does not pass"]))
    if not gate:
        return okm
    p1 = c["net"] >= -f["nb"]
    p2 = c["share"] >= 0.45
    p3 = bool(ci) and ci[0] <= 1.05 and ci[2] <= 1.15
    p4 = cd and ce
    par = p1 and p2 and p3 and p4
    print("  PARITY: (p1) %s, (p2) %s, (p3) %s, (p4) %s => %s" % tuple(
        ["yes" if x else "no" for x in (p1, p2, p3, p4)] + ["at parity" if par else "not at parity"]))
    return okm or par


def main():
    name, idsdir, out, fzn, famtsv = sys.argv[1:6]
    R = [name] + ["%sS%d" % (name, k) for k in (1, 2, 3)]
    N = rr.CS  # the default side, read through its aliases
    print("D-0377 campaign caprows, stage A, candidate %s: R = %s, N = the default %s (read as %s)" % (
        name, " ".join(R), " ".join(DEF), " ".join(N)))
    union = [l.strip() for l in open(os.path.join(idsdir, "union.ids")) if l.strip() and not l.startswith("#")]
    data = load(union, out, fzn, R + DEF)
    pays = {}
    for fam in ("alldiff", "cumulative", "element"):
        ids = [l.strip() for l in open(os.path.join(idsdir, fam + ".ids")) if l.strip() and not l.startswith("#")]
        held = [i for i in ids if i != EXTRA]
        ok = {}
        for m, mode in (("N", "without proof"), ("P", "with proof")):
            I = [i for i in held if all((i, a, m) in data for a in R + N)]
            print("\n# %s, %s, %d of %d held-out instances" % (fam, mode, len(I), len(held)))
            if len(I) < len(held) or not I:
                print("  INCOMPLETE: no verdict")
                continue
            ok[m] = verdict(name, I, data, R, N, m, False)
            if EXTRA in ids and all((EXTRA, a, m) in data for a in R + N):
                print("  costas 14 beside: R %d/4, N %d/4" % (sum(ac.complete(data[(EXTRA, a, m)]) for a in R),
                                                            sum(ac.complete(data[(EXTRA, a, m)]) for a in N)))
        pays[fam] = bool(ok.get("N") and ok.get("P"))
        print("%s: %s %s" % (fam, name, "PAYS (R passes in both modes)" if pays[fam] else "does not pay"))
    held = [i for i in union if i != EXTRA]
    gate = {}
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        I = [i for i in held if all((i, a, m) in data for a in R + N)]
        print("\n# THE GATE, the union, %s, %d of %d held-out instances" % (mode, len(I), len(held)))
        if len(I) < len(held):
            print("  INCOMPLETE: no verdict")
            continue
        gate[m] = verdict(name, I, data, R, N, m, True)
        print("  every arm against the default (single draws, deciding nothing):")
        sr.header(m, "C")
        for a in N + R:
            print(sr.row(a, sr.compare(I, data, "C", a, m), m))
    opened = bool(gate.get("N") and gate.get("P"))
    print("\n%s: pays on %s; THE GATE %s" % (name, ", ".join(f for f in pays if pays[f]) or "no family",
                                           "OPENS (stage B runs for it)" if opened else "stays shut"))


main()
