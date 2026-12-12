#!/usr/bin/env python3
"""D-0365 (agent-pbcamp2): the decision of campaign `pbcamp2`, written before the runs (D-0365 section 3).

    pbcamp2_rule.py HELDOUT_IDS OUTSIDE68_IDS CODES_IDS FAMILIES OUT FZN_DIR [ALL_IDS]

The rule is D-0356 section 3's word for word with C' for C, so this script RUNS pbcamp_rule.py's decision (imported, never
copied) with the C' side as the X side: C' as K, KS1, KS2, KS3 (C' = C + BAGUETTE_PB_MAX_TERMS=50, D-0358), the L side L,
S1, S2, S3. In pbcamp_rule.py's printout "C" reads as C'. pbcost4_rule.py fixes its X arms from XARMS at its first
import; it is imported here first, so pbcamp_rule.py's own assignment of XARMS (to its C arms) comes after the fact and
changes nothing, which the assertion below checks. PBCAMP2_XARMS overrides the X arms, for the check before the runs
(pbcamp's outputs with "C CS1 CS2 CS3" reproduce D-0356 section 5).

Reported beside, deciding nothing (with ALL_IDS): per side and mode, the instances whose four draws follow ONE trajectory,
D-0364 section 5's test read through pbwhere_analyse.py's counters() and objs() (imported): all four complete with equal
nodes, decisions, conflicts and propagator runs (with proof, also the same proof size); and, among the others, those
whose four objective sequences agree on a common prefix of three solutions or more (suggestive only)."""
import os, sys

XARMS = os.environ.get("PBCAMP2_XARMS", "K KS1 KS2 KS3")
os.environ["XARMS"] = XARMS
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import pbcost4_rule as pr  # noqa: E402  (first: its XS is XARMS)
import pbcamp_rule as rule  # noqa: E402  (its XARMS assignment comes after pbcost4_rule's import, so it changes nothing)
import pbwhere_analyse as pw  # noqa: E402  (counters, objs; its XARMS assignment changes nothing either)

assert pr.XS == rule.XS == XARMS.split(), (pr.XS, rule.XS, XARMS)


def seeds(all_p, out, fzn):
    every = rule.ids_of(all_p)
    sense = {i: pr.an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in every}
    data = {}
    for a in pr.XS + pr.LS:
        data.update(pr.load_arm(every, out, sense, a))
    print("\n" + "=" * 100)
    print("BESIDE, DECIDING NOTHING: the instances whose four draws follow one trajectory (D-0364 section 5's test), all %d"
          % len(every))
    print("=" * 100)
    for m, mode in rule.MODES:
        for name, xs in (("L", pr.LS), ("C'", pr.XS)):
            same, pref = [], []
            for i in every:
                if not all((i, x, m) in data for x in xs):
                    continue
                ns = [os.path.join(out, "%s.%s%s" % (i, x, m)) for x in xs]
                if all(pr.ac.complete(data[(i, x, m)]) for x in xs):
                    cs = [pw.counters(n) for n in ns]
                    if cs[0] and all(c == cs[0] for c in cs):
                        same.append(i)
                else:
                    os_ = [pw.objs(n) for n in ns]
                    k = min(len(o) for o in os_)
                    if k >= 3 and all(o[:k] == os_[0][:k] for o in os_):
                        pref.append(i)
            print("%s, %s side: one trajectory %d (all complete, equal counters%s): %s" % (
                mode, name, len(same), " and proof size" if m == "P" else "", " ".join(same)))
            print("    not all complete, equal objective prefixes of 3 or more: %d: %s" % (len(pref), " ".join(pref)))


if __name__ == "__main__":
    rule.main(sys.argv[:7])
    if len(sys.argv) > 7:
        seeds(sys.argv[7], sys.argv[5], sys.argv[6])
