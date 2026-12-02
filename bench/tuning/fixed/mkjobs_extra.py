#!/usr/bin/env python3
"""M19-config-T14 (D-0309): two more information-only arms of the held-out comparison, --no-proof, on the
instances whose `vars` and `pval` runs exist (the first part of the md5 order). mkjobs_extra.py OUT_DIR > extra.jobs

  pact     BAGUETTE_PHASE_VARS=activity-runs (a saved phase on the activity runs only)
  bothact  BAGUETTE_ACTIVITY_VARS=search with it

They were added when the study's fourth batch showed `bothact` level with the fixed search on its own
families (17 complete of 17). They run on a later binary (the same search when no switch is named), beside
the main campaign and not interleaved with its arms, so they get no verdict."""
import hashlib, os, sys
out = sys.argv[1]
ids = sorted({f[:-len(".varsN.done")] for f in os.listdir(out) if f.endswith(".varsN.done")},
             key=lambda i: hashlib.md5(i.encode()).hexdigest())
ARMS = [("pact", "BAGUETTE_ACTIVITY_VARS=all,BAGUETTE_PHASE_VARS=activity-runs"),
        ("bothact", "BAGUETTE_ACTIVITY_VARS=search,BAGUETTE_PHASE_VARS=activity-runs")]
for k, i in enumerate(ids):
    for a, env in (ARMS if k % 2 == 0 else ARMS[::-1]):
        print("%s.%sN %s --no-proof /scratch/arthur/compare2/fzn/%s.baguette.fzn" % (i, a, env, i))
