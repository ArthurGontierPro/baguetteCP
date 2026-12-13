#!/usr/bin/env python3
"""D-0381 (agent-implies): the decision of the seeded campaign `minimise` for its ONE candidate, written before the runs
(D-0381 section 3). relearn_rule.py of D-0371 with the record's name.

    minimise_rule.py NAME HELDOUT_IDS OUTSIDE68_IDS CODES_IDS FAMILIES OUT FZN_DIR [ALL_IDS]

The rule is D-0356 section 3's word for word with the candidate NAME (`MI`, BAGUETTE_PB_IMPLIES=minimise) for `C` and
today's default `C'` for `L`. So this script runs pbcamp2_rule.py (imported, never copied; it runs pbcamp_rule.py's
decision over pbcost4_rule.py's statistics and floor) with the candidate's arms NAME, NAMES1, NAMES2, NAMES3 as the X
side (PBCAMP2_XARMS) and the default's arms L, S1, S2, S3 (no setting, BAGUETTE_SEED unset, 1, 2, 3) as the L side;
then, with ALL_IDS, the instances whose four draws follow one trajectory, beside. In the printout "C" reads as the
candidate and "L" as `C'`."""
import os, sys

name = sys.argv[1]
os.environ["PBCAMP2_XARMS"] = " ".join([name] + ["%sS%d" % (name, k) for k in (1, 2, 3)])
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import pbcamp2_rule as r2  # noqa: E402

if __name__ == "__main__":
    argv = [sys.argv[0]] + sys.argv[2:]
    print("D-0381 campaign minimise, candidate %s: X side %s, L side (the default C') %s" % (
        name, " ".join(r2.pr.XS), " ".join(r2.pr.LS)))
    r2.rule.main(argv[:7])
    if len(argv) > 7:
        r2.seeds(argv[7], argv[5], argv[6])
