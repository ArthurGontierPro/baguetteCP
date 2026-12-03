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
and, on a binary that has D-0309's two switches, the free search with
  vars     BAGUETTE_ACTIVITY_VARS=search                the activity runs ranking the annotation's variables first
  pval     BAGUETTE_PHASE_VARS=unannotated              the annotation's value choice kept on its variables
  both     the two together            both2  the two and lns2
  actvars  --search activity with BAGUETTE_ACTIVITY_VARS=search
  pact     BAGUETTE_PHASE_VARS=activity-runs            a saved phase on the activity runs only
  bothact  vars with pact            bothNoPB, bothactNoPB  both and bothact with BAGUETTE_PB_ANALYSIS=off
and the cost of a conflict, separated from the order that reaches it:
  fixedNoPB, freeNoPB, annRPNoPB    fixed, free and annRP with BAGUETTE_PB_ANALYSIS=off (the clause path only)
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
    "vars": ("BAGUETTE_ACTIVITY_VARS=search", ""),
    "pval": ("BAGUETTE_PHASE_VARS=unannotated", ""),
    "both": ("BAGUETTE_ACTIVITY_VARS=search,BAGUETTE_PHASE_VARS=unannotated", ""),
    "both2": ("BAGUETTE_ACTIVITY_VARS=search,BAGUETTE_PHASE_VARS=unannotated,BAGUETTE_OPT=lns2", ""),
    "actvars": ("BAGUETTE_ACTIVITY_VARS=search", "--search;activity"),
    "pact": ("BAGUETTE_PHASE_VARS=activity-runs", ""),
    "bothact": ("BAGUETTE_ACTIVITY_VARS=search,BAGUETTE_PHASE_VARS=activity-runs", ""),
    "bothNoPB": ("BAGUETTE_ACTIVITY_VARS=search,BAGUETTE_PHASE_VARS=unannotated,BAGUETTE_PB_ANALYSIS=off", ""),
    "bothactNoPB": ("BAGUETTE_ACTIVITY_VARS=search,BAGUETTE_PHASE_VARS=activity-runs,BAGUETTE_PB_ANALYSIS=off", ""),
    "fixedNoPB": ("BAGUETTE_PB_ANALYSIS=off", "--fixed-search"),
    "freeNoPB": ("BAGUETTE_PB_ANALYSIS=off", ""),
    "annRPNoPB": ("BAGUETTE_PB_ANALYSIS=off", "--search;annotation"),
}
ids = [l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
names = sys.argv[3:] or list(ARMS)
for k, i in enumerate(ids):
    r = k % len(names)
    for a in names[r:] + names[:r]:
        env, fl = ARMS[a]
        fl = "--no-proof" + (";" + fl if fl else "")
        print("%s.%s %s %s %s/%s.baguette.fzn" % (i, a, env, fl, sys.argv[2], i))
