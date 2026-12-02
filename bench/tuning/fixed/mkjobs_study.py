#!/usr/bin/env python3
"""M19-config-T14 (D-0309): the job list of the study. mkjobs_study.py LIST FZNDIR [ARM ...] > study.jobs
One run per instance and arm, --no-proof, the arms rotated by one per instance. The arms decompose the
free search into its parts with the flags main already has (bin/main.ml, THE RULE of --fixed-search):

  fixed    --fixed-search                               the annotation, depth first
  annP     --fixed-search --phase-saving                + phase saving
  annR     --fixed-search --restarts luby               + restarts
  annRP    --search annotation                          + both (the free search without the activity runs)
  free     (default)                                    annotation and activity runs alternating
  freeNoP  --fixed-search --search alternate --restarts luby    the free search without phase saving
  act      --search activity                            the activity order on every run
  rare     --restarts luby:5000                         the free search, restarts 50 times rarer
  lns2     BAGUETTE_OPT=lns2                            the free search with D-0307's neighbourhoods
"""
import sys
ARMS = {
    "fixed": ("-", "--fixed-search"),
    "annP": ("-", "--fixed-search;--phase-saving"),
    "annR": ("-", "--fixed-search;--restarts;luby"),
    "annRP": ("-", "--search;annotation"),
    "free": ("-", ""),
    "freeNoP": ("-", "--fixed-search;--search;alternate;--restarts;luby"),
    "act": ("-", "--search;activity"),
    "rare": ("-", "--restarts;luby:5000"),
    "lns2": ("BAGUETTE_OPT=lns2", ""),
}
ids = [l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
names = sys.argv[3:] or list(ARMS)
for k, i in enumerate(ids):
    r = k % len(names)
    for a in names[r:] + names[:r]:
        env, fl = ARMS[a]
        fl = "--no-proof" + (";" + fl if fl else "")
        print("%s.%s %s %s %s/%s.baguette.fzn" % (i, a, env, fl, sys.argv[2], i))
