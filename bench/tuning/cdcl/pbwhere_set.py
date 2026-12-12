#!/usr/bin/env python3
"""D-0364 (agent-pbwhere): the instances campaign pbcamp's time_bar was computed on (D-0356 section 5), per mode.

    pbwhere_set.py HELDOUT_IDS OUT FZN_DIR OUTDIR

time_bar (pbcost4_rule.py's cross) takes the ratios of every cross pair (x on the C side C, CS1..CS3, l on the L side
L, S1..S3) whose two runs are complete (with proof: VERIFIED) and carry a time. An instance enters iff at least one of
its 16 pairs does, that is iff at least one C-side draw and at least one L-side draw complete it. Writes OUTDIR/set-N.ids
and OUTDIR/set-P.ids (the held-out ids, in heldout order) and prints the counts and pbcamp's time_bar on them."""
import os, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
os.environ.setdefault("XARMS", "C CS1 CS2 CS3")
import pbcost4_rule as pr  # noqa: E402

an, ac = pr.an, pr.ac


def main(argv):
    held_p, out, fzn, od = argv[1:5]
    held = [l.split("\t")[0].strip() for l in open(held_p) if l.strip() and not l.startswith("#")]
    sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in held}
    data = {}
    for a in pr.XS + pr.LS:
        data.update(pr.load_arm(held, out, sense, a))
    ok = lambda r: r is not None and ac.complete(r) and r["t"]
    for m in "NP":
        I = [i for i in held if all((i, a, m) in data for a in pr.XS + pr.LS)]
        S = [i for i in I if any(ok(data[(i, x, m)]) for x in pr.XS) and any(ok(data[(i, l, m)]) for l in pr.LS)]
        open(os.path.join(od, "set-%s.ids" % m), "w").write("".join(i + "\n" for i in S))
        c = pr.cross(S, data, pr.XS, pr.LS, m)
        print("%s: %d of %d held-out instances; pbcamp C/L time_bar on them %.3f [%.3f, %.3f] (%d ratios, %d instances), "
              "net_bar %+.2f" % (m, len(S), len(I), *c["ci"], c["net"]))


if __name__ == "__main__":
    main(sys.argv)
