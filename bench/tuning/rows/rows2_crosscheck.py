#!/usr/bin/env python3
"""D-0368 (agent-rows2), beside the rule and deciding nothing: this campaign's `C'` side (`C CS1 CS2 CS3` in rows2's
files) against campaign pbcamp2's `C'` side (`K KS1 KS2 KS3`, D-0365) on the same binary (444c5f0d) and instances.

    rows2_crosscheck.py IDS_DIR ROWS2_OUT PBCAMP2_OUT FZN_DIR [FAMILY ...]

Per family and mode, over the family's held-out instances: completions per draw on each side, and the instances whose
completions (out of 4) differ by two or more. The two campaigns differ by node (pbcamp2 dealt its 423 instances to
three nodes), load and order, so a difference here is the campaign's context, and only that."""
import os, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "cdcl"))
import analyse as an  # noqa: E402
import pbcost4_rule as pr  # noqa: E402

ac = an.ac
EXTRA = "2011_costas-array_14"


def main(argv):
    idsdir, r2, p2, fzn = argv[1:5]
    fams = argv[5:] or ["alldiff", "cumulative", "element"]
    for fam in fams:
        ids = [l.strip() for l in open(os.path.join(idsdir, fam + ".ids")) if l.strip() and not l.startswith("#")]
        held = [i for i in ids if i != EXTRA]
        sense = {i: an.sense_of(os.path.join(fzn, i + ".baguette.fzn")) for i in held}
        a = {}
        for arm in ("C", "CS1", "CS2", "CS3"):
            a.update(pr.load_arm(held, r2, sense, arm))
        b = {}
        for arm in ("K", "KS1", "KS2", "KS3"):
            b.update(pr.load_arm(held, p2, sense, arm))
        for m, mode in (("N", "without proof"), ("P", "with proof")):
            I = [i for i in held if all((i, x, m) in a for x in ("C", "CS1", "CS2", "CS3"))
                 and all((i, x, m) in b for x in ("K", "KS1", "KS2", "KS3"))]
            ca = [sum(1 for i in I if ac.complete(a[(i, x, m)])) for x in ("C", "CS1", "CS2", "CS3")]
            cb = [sum(1 for i in I if ac.complete(b[(i, x, m)])) for x in ("K", "KS1", "KS2", "KS3")]
            print("%s, %s, %d instances: rows2 C' %s (mean %.2f), pbcamp2 C' %s (mean %.2f)" % (
                fam, mode, len(I), ca, sum(ca) / 4, cb, sum(cb) / 4))
            for i in I:
                na = sum(1 for x in ("C", "CS1", "CS2", "CS3") if ac.complete(a[(i, x, m)]))
                nb = sum(1 for x in ("K", "KS1", "KS2", "KS3") if ac.complete(b[(i, x, m)]))
                if abs(na - nb) >= 2:
                    print("    %s: rows2 %d/4, pbcamp2 %d/4" % (i, na, nb))


if __name__ == "__main__":
    main(sys.argv)
