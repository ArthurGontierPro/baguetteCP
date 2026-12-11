#!/usr/bin/env python3
"""D-0352 (agent-pbcost4): where the single PB analysis (P) gains and loses answers against the clause loop (L), PRICE
or SEARCH, instance by instance, from a campaign's runs.

    pbcost6_decomp.py IDS FAMILIES OUT FZN_DIR PAIRS [--list]

PAIRS is a comma-separated list of P-arm:L-arm pairs (pbcost4: P:L,PS1:S1,PS2:S2,PS3:S3). For every pair, mode and
instance whose completion differs (with proof: a VERIFIED answer), the LOSER is the arm without the answer and the
WINNER the arm with it. The class:
    stop    the loser stopped early (heap or memory refusal, exit 2, 3, 5 or 137);
    check   with proof, the loser has a complete answer whose proof is not VERIFIED (a check over 3 600 s or an error);
    search  the loser ran to its limit and made at least as many conflicts as the winner needed for its answer: the
            loser's search needs more conflicts, whatever its price;
    price   the loser ran to its limit with fewer conflicts than the winner needed: at the winner's price a conflict it
            would have reached them (the winner's rate times the loser's time is at least the winner's count, since the
            winner finished first), so the price a conflict is what is missing, unless its search would also have needed
            more (which these runs cannot see).
Each line gives the conflicts of both arms, their times, and the price ratio (time a conflict, loser over winner).
Per mode and class: losses of P, gains of P, and the net they explain."""
import os, sys, statistics
from collections import defaultdict

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import analyse as an  # noqa: E402

ac = an.ac


def main(argv):
    args = argv[1:]
    listing = "--list" in args
    if listing: args.remove("--list")
    ids = [l.split("\t")[0].strip() for l in open(args[0]) if l.strip() and not l.startswith("#")]
    fam = {}
    for l in open(args[1]):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 2: fam[f[0]] = f[1]
    out, fzn = args[2], args[3]
    pairs = [tuple(p.split(":")) for p in args[4].split(",")]
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in ids}

    def run(i, a, m):
        n = os.path.join(out, "%s.%s%s" % (i, a, m))
        if not os.path.exists(n + ".done"): return None
        s, o = sense[i]
        return an.load_run(n, s, o, m == "N")

    tally = {m: defaultdict(lambda: [0, 0]) for m in "NP"}
    rows = []
    for m in "NP":
        for pa, la in pairs:
            for i in ids:
                p, l = run(i, pa, m), run(i, la, m)
                if p is None or l is None: continue
                cp, cl = ac.complete(p), ac.complete(l)
                if cp == cl: continue
                win, lose, gained = (p, l, True) if cp else (l, p, False)
                if lose["rc"] in (2, 3, 5, 137) or lose["status"] == "REFUSED":
                    cls = "stop"
                elif m == "P" and lose["status"] in ("OPT", "UNSAT", "SAT") and lose["verdict"] not in ("-", "VERIFIED") \
                        and (lose["status"] != "SAT" or sense[i][0] == "-"):
                    cls = "check"
                else:
                    cw, cx = win["c"].get("conflicts", 0), lose["c"].get("conflicts", 0)
                    cls = "search" if cx >= cw else "price"
                cw, cx = win["c"].get("conflicts", 0), lose["c"].get("conflicts", 0)
                tw, tx = win["t"] or 0, lose["t"] or 0
                pr = ((tx / cx) / (tw / cw)) if cw and cx and tw else float("nan")
                tally[m][cls][1 if gained else 0] += 1
                rows.append((m, pa, i, fam.get(i, "?"), "gain" if gained else "loss", cls, cw, tw, cx, tx, pr))
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        print("# %s, pairs %s" % (mode, ", ".join("%s vs %s" % p for p in pairs)))
        tl = sum(v[0] for v in tally[m].values()); tg = sum(v[1] for v in tally[m].values())
        print("  all: P loses %d, gains %d, net %+d (over %d draws: mean net %+.2f)" % (tl, tg, tg - tl, len(pairs), (tg - tl) / len(pairs)))
        for cls in ("price", "search", "check", "stop"):
            lo, ga = tally[m][cls]
            print("  %-7s losses %3d  gains %3d  net %+4d  (share of the losses %.0f %%)" % (
                cls, lo, ga, ga - lo, 100.0 * lo / tl if tl else 0))
        prs = [r[10] for r in rows if r[0] == m and r[4] == "loss" and r[5] == "price" and r[10] == r[10]]
        if prs: print("  price losses: the loser's time a conflict over the winner's, median %.2f, quartiles %.2f %.2f" % (
            statistics.median(prs), *statistics.quantiles(prs, n=4)[::2]))
        print()
    if listing:
        print("mode pair instance family gain/loss class | winner conflicts time | loser conflicts time | price ratio")
        for r in sorted(rows, key=lambda r: (r[0], r[4], r[5], r[2], r[1])):
            print("%s %-4s %-58s %-24s %-4s %-6s | %8d %6.1f | %8d %6.1f | %5.2f" % r)


if __name__ == "__main__":
    main(sys.argv)
