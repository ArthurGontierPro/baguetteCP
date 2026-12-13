#!/usr/bin/env python3
"""D-0371 (agent-relearn): the pilot's table and its choice of candidates, written before the pilot ran (D-0371
section 3). One draw (BAGUETTE_SEED unset), both modes, 300 s, the arms against K (`C'`, no setting) over the pilot's
instances, through seed_rule.py's compare (net, share, time where both complete, stops, rejected):
    eligible(X) iff in both modes not (net < 0 and share < 0.5), in at least one mode net > 0 or share > 0.55,
                and time <= 1.10 in both modes (an arm with no ratio in a mode fails that test);
    candidates  = the at most two eligible arms with the largest net summed over the modes, ties by the larger mean
                  share, then by the smaller mean time.
Beside it, deciding nothing: the instances each arm gains and loses, and per arm the conflicts the clause path learned.
    relearn_pilot.py IDS OUT FZN_DIR ARM [ARM ...]"""
import os, sys, statistics

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import seed_rule as sr  # noqa: E402

ids_p, out, fzn = sys.argv[1:4]
arms = sys.argv[4:]
ids = [l.split("\t")[0].strip() for l in open(ids_p) if l.strip() and not l.startswith("#")]
data = sr.load(ids, out, fzn, ["K"] + arms)
I = [i for i in ids if all((i, a, m) in data for a in ["K"] + arms for m in "NP")]
print("pilot: %d of %d instances have every run" % (len(I), len(ids)))
res = {}
for m, mode in (("N", "without proof"), ("P", "with proof")):
    print("\n## %s, against K, %d instances" % (mode, len(I)))
    base = sr.compare(I, data, "K", "K", m)
    print("K: complete %d, stops %d" % (base["comp"], base["stops"]))
    sr.header(m, "K")
    for a in arms:
        r = sr.compare(I, data, "K", a, m)
        res[(a, m)] = r
        print(sr.row(a, r, m))
    for a in arms:
        r = res[(a, m)]
        print("  %s gains %s; loses %s" % (a, " ".join(r["g"]) or "-", " ".join(r["lo"]) or "-"))
print("\n## the choice (D-0371 section 3)")
elig = []
for a in arms:
    rn, rp = res[(a, "N")], res[(a, "P")]
    worse = any(r["net"] < 0 and r["share"] < 0.5 for r in (rn, rp))
    better = any(r["net"] > 0 or r["share"] > 0.55 for r in (rn, rp))
    tim = all(r["ci"] and r["ci"][0] <= 1.10 for r in (rn, rp))
    ok = (not worse) and better and tim
    t = lambda r: "%.3f" % r["ci"][0] if r["ci"] else "-"
    print("%s: net %+d / %+d, share %.3f / %.3f, time %s / %s; worse on both counts in a mode %s, better in one %s, "
          "time <= 1.10 %s => %s" % (a, rn["net"], rp["net"], rn["share"], rp["share"], t(rn), t(rp),
                                     "YES" if worse else "no", "yes" if better else "NO", "yes" if tim else "NO",
                                     "ELIGIBLE" if ok else "not eligible"))
    if ok:
        elig.append((-(rn["net"] + rp["net"]), -(rn["share"] + rp["share"]) / 2,
                     statistics.mean([rn["ci"][0], rp["ci"][0]]), a))
elig.sort()
cands = [e[3] for e in elig[:2]]
print("candidates: %s" % (" ".join(cands) if cands else "none (no campaign)"))
