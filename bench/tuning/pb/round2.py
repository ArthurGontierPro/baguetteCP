#!/usr/bin/env python3
"""M19-config-T18 (D-0315): the instances of the second tuning round.

    round2.py RESULTS_DIR NAME BASE ARM [ARM ...] > round2.ids

Reads RESULTS_DIR/NAME-<arm>-vs-<base>.txt (where.py's tables) and prints the ids of the instances where some
arm's verdict against the base is not `=`, plus every codes instance and every study instance (the lists
RESULTS_DIR/lists/codes.ids and study.ids). These are the instances on which a setting of PB conflict analysis
changes something measurable at 300 s. The others (the same answer within 20 % of the time in every arm) say
nothing about a combination of the mechanisms and are left out of the second round to shorten it.

Only the per-instance part of a table is read, which ends at its first empty line. (The version that drew the
round of 2026-12-03 read on into the per-family part and printed family names too. They match no instance and
changed nothing: the round's lists are round2-codes.ids, round2-study.ids and round2-tuning.ids.)"""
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
    started = False
    for l in open(os.path.join(r, "%s-%s-vs-%s.txt" % (name, arm, base))):
        if l.startswith("#"):
            continue
        if not l.strip():
            if started:
                break
            continue
        f = l.rstrip("\n").split("\t")
        if f[0] == "instance":
            started = True
            continue
        if started and len(f) >= 10 and f[2] != "=":
            add(f[0])
for i in keep:
    print(i)
