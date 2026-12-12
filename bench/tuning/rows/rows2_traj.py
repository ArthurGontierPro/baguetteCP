#!/usr/bin/env python3
"""D-0368 (agent-rows2), beside the rule and deciding nothing: per family, side and mode, the held-out instances whose
four draws follow ONE trajectory (D-0364 section 5's test, through pbwhere_analyse.py's counters(), imported): all four
complete with equal nodes, decisions, conflicts and propagator runs (with proof, also the same proof size). They weigh
as four draws in the rule and are one.

    rows2_traj.py IDS_DIR OUT FZN_DIR [FAMILY ...]"""
import os, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "cdcl"))
import pbcost4_rule as pr  # noqa: E402
import pbwhere_analyse as pw  # noqa: E402
import rows_rule as rr  # noqa: E402  (FAM: each family's R and N sides)


def main(argv):
    idsdir, out, fzn = argv[1:4]
    for fam in argv[4:] or ["alldiff", "cumulative", "element"]:
        R, N = rr.FAM[fam]
        ids = [l.strip() for l in open(os.path.join(idsdir, fam + ".ids")) if l.strip() and not l.startswith("#")]
        held = [i for i in ids if i != rr.EXTRA]
        sense = {i: pr.an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in held}
        data = {}
        for a in set(R + N):
            data.update(pr.load_arm(held, out, sense, a))
        for m in "NP":
            for lab, xs in (("R", R), ("N", N)):
                same = []
                for i in held:
                    if all((i, x, m) in data for x in xs) and all(pr.ac.complete(data[(i, x, m)]) for x in xs):
                        cs = [pw.counters(os.path.join(out, "%s.%s%s" % (i, x, m))) for x in xs]
                        if cs[0] and all(c == cs[0] for c in cs):
                            same.append(i)
                print("%s %s %s=%s: one trajectory %d: %s" % (fam, "without proof" if m == "N" else "with proof",
                                                              lab, xs[0], len(same), " ".join(same)))


if __name__ == "__main__":
    main(sys.argv)
