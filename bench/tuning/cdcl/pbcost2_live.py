#!/usr/bin/env python3
"""D-0344 (agent-pbcost2): the constraints a .pbp leaves ALIVE in the checker's database along the proof (made by a
labelled line, removed by `del id`), by the rule that made them, at each tenth of the file: their number and their
terms. A database that grows is what makes each later `rup` propagate more.      pbcost2_live.py PBP"""
import sys, re, collections
f = sys.argv[1]
n = sum(1 for _ in open(f, "rb"))
live = {}
marks = {int(n * k / 10) for k in range(1, 11)}
for ln, line in enumerate(open(f, "r", errors="replace"), 1):
    if line.startswith("@"):
        lab, rest = line.split(" ", 1)
        rule = rest.split(" ", 1)[0]
        terms = rest.count(" x") + rest.count(" ~") + rest.count(" X") if rule in ("ia", "rup", "red") else 0
        terms = len(re.findall(r"[+-]?\d+ ~?[A-Za-z_]\w*", rest)) if rule in ("ia", "rup", "red") else 0
        live[lab] = (rule, terms)
    elif line.startswith("del id"):
        for lab in line[6:].replace(";", " ").split():
            live.pop(lab, None)
    if ln in marks:
        c = collections.Counter(); t = collections.Counter()
        for r, k in live.values():
            c[r] += 1; t[r] += k
        print("%3d%% live=%d  %s" % (round(100 * ln / n), len(live),
              "  ".join("%s:%d(%dt)" % (r, c[r], t[r]) for r in sorted(c, key=lambda r: -c[r]))))
