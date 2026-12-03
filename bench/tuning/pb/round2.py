#!/usr/bin/env python3
"""M19-config-T18 (D-0315): the instances of the second tuning round.

    round2.py RESULTS_DIR NAME BASE ARM [ARM ...] > round2.ids

Reads RESULTS_DIR/NAME-<arm>-vs-<base>.txt (where.py's tables) and prints the ids of the instances where some
arm's verdict against the base is not `=`, plus every codes instance and every study instance (the lists
RESULTS_DIR/lists/codes.ids and study.ids). These are the instances on which a setting of PB conflict analysis
changes something measurable at 300 s. The others (the same answer within 20 % of the time in every arm) say
nothing about a combination of the mechanisms and are left out of the second round to shorten it."""
import os, sys
r, name, base = sys.argv[1:4]
keep = []
seen = set()


def add(i):
    if i not in seen:
        seen.add(i)
        keep.append(i)


for lst in ("codes.ids", "study.ids"):
    for l in open(os.path.join(r, "lists", lst)):
        if l.strip():
            add(l.strip())
for arm in sys.argv[4:]:
    for l in open(os.path.join(r, "%s-%s-vs-%s.txt" % (name, arm, base))):
        f = l.rstrip("\n").split("\t")
        if l.startswith("#") or len(f) < 10 or f[0] == "instance":
            continue
        if not l.strip():
            break
        if f[2] != "=":
            add(f[0])
for i in keep:
    print(i)
