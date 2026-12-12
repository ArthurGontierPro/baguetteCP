#!/usr/bin/env python3
"""D-0367 (agent-pbcamp3): the decision of campaign `pbcamp3`, written before the runs (D-0367 section 3).

    pbcamp3_rule.py HELDOUT_IDS OUTSIDE68_IDS CODES_IDS FAMILIES OUT FZN_DIR [ALL_IDS]

The rule is D-0356 section 3's word for word with C' for C, the same as D-0365's, so this script runs pbcamp2_rule.py
(imported, never copied): pbcamp_rule.py's decision with C' as K, KS1, KS2, KS3 against the L side L, S1, S2, S3, then,
with ALL_IDS, the instances whose four draws follow one trajectory (D-0364 section 5's test), reported beside and
deciding nothing. In the printout "C" reads as C' and the headers name D-0356 section 3, whose rule this is."""
import os, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import pbcamp2_rule as r2  # noqa: E402  (fixes the X arms to K KS1 KS2 KS3 unless PBCAMP2_XARMS says otherwise)

if __name__ == "__main__":
    print("D-0367 campaign pbcamp3: X side %s, L side %s" % (" ".join(r2.pr.XS), " ".join(r2.pr.LS)))
    r2.rule.main(sys.argv[:7])
    if len(sys.argv) > 7:
        r2.seeds(sys.argv[7], sys.argv[5], sys.argv[6])
