#!/usr/bin/env python3
"""D-0369 (agent-proofspeed): proofspeed_pairs.sh's rounds read: M instructions and M cycles a conflict of A and B per round,
   and B / A on cycles round by round and over the rounds (the ratio of the sums).   qrspeed_pairs.py OUT"""
import sys, re, glob, os
D = sys.argv[1]
def v(o):
    t = open(o + ".perf").read()
    i = int(re.search(r"^(\d+),,instructions", t, re.M).group(1)); c = int(re.search(r"^(\d+),,cycles", t, re.M).group(1))
    n = int(re.search(r"^stats: conflicts\s+(\d+)", open(o + ".err").read(), re.M).group(1))
    return i, c, n
rounds = sorted(set(int(os.path.basename(p).split(".")[0]) for p in glob.glob(os.path.join(D, "*.A.perf"))))
sa = sb = 0
for r in rounds:
    try: a = v(os.path.join(D, "%d.A" % r)); b = v(os.path.join(D, "%d.B" % r))
    except Exception: continue
    sa += a[1]; sb += b[1]
    print("round %d: A %.3f / %.3f, B %.3f / %.3f (M instr / M cycles a conflict, %d / %d conflicts), B/A cycles %.3f" % (
        r, a[0] / a[2] / 1e6, a[1] / a[2] / 1e6, b[0] / b[2] / 1e6, b[1] / b[2] / 1e6, a[2], b[2], b[1] / a[1]))
if sa: print("all rounds: B/A cycles %.3f" % (sb / sa))
