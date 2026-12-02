#!/usr/bin/env python3
"""M19-config-T14 (D-0309): the job list of the held-out comparison. mkjobs_heldout.py HELDOUT.lst > heldout.jobs
After D-0307's mkjobs.py. Arms, the switches set explicitly:

  off, offb  BAGUETTE_ACTIVITY_VARS=all BAGUETTE_PHASE_VARS=all (the default, twice: the noise floor)
  both       BAGUETTE_ACTIVITY_VARS=search BAGUETTE_PHASE_VARS=unannotated     --no-proof and with proof
  nopb       the default with BAGUETTE_PB_ANALYSIS=off (the clause path only)  --no-proof and with proof
  vars       BAGUETTE_ACTIVITY_VARS=search alone                               --no-proof only
  pval       BAGUETTE_PHASE_VARS=unannotated alone                             --no-proof only

Each instance's runs adjacent, the arm order rotated by one per instance, the mode order alternated, the
instances in md5 order of the id. Files: D-0267's re-flattened held-out set (/scratch/arthur/compare2/fzn), as
D-0301, D-0304 and D-0307 used."""
import hashlib, sys
A = "BAGUETTE_ACTIVITY_VARS=%s,BAGUETTE_PHASE_VARS=%s"
BOTH = [("off", A % ("all", "all")), ("offb", A % ("all", "all")), ("both", A % ("search", "unannotated")),
        ("nopb", A % ("all", "all") + ",BAGUETTE_PB_ANALYSIS=off")]
ONLY_N = [("vars", A % ("search", "all")), ("pval", A % ("all", "unannotated"))]
ids = [l.split("\t")[0].strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
for k, i in enumerate(ids):
    z = "/scratch/arthur/compare2/fzn/%s.baguette.fzn" % i
    for mode, flag in ((("N", "--no-proof"), ("P", "--proof")) if k % 2 == 0 else (("P", "--proof"), ("N", "--no-proof"))):
        arms = BOTH + (ONLY_N if mode == "N" else [])
        r = k % len(arms)
        for a, env in arms[r:] + arms[:r]:
            print("%s.%s%s %s %s %s" % (i, a, mode, env, flag, z))
