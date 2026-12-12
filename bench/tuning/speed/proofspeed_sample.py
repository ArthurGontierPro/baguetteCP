#!/usr/bin/env python3
"""D-0369 (agent-proofspeed): the 40-instance sample at b1 with proof, ABBA pairs from pbcount_runner_v.sh outputs
   DIR/P/b1/<inst>.<arm><bin><a|b> (arms L and K, bins 0 = main, f = this record): per arm, the geometric mean over the
   instances with 50 conflicts or more of this binary's instructions and cycles a conflict over main's (each side the
   sum of its two runs), the pairs with the same conflicts and the same proof md5, and the checker's verdicts.
     proofspeed_sample.py DIR"""
import sys, re, glob, os, math
D = os.path.join(sys.argv[1], "P", "b1")
def rd(p):
    try: return open(p).read()
    except OSError: return ""
def v(o):
    t = rd(o + ".perf"); i = re.search(r"^(\d+),,instructions", t, re.M); c = re.search(r"^(\d+),,cycles", t, re.M)
    n = re.search(r"^stats: conflicts\s+(\d+)", rd(o + ".err"), re.M)
    return (int(i.group(1)), int(c.group(1)), int(n.group(1))) if i and c and n else None
insts = sorted(set(os.path.basename(p)[:-5].rsplit(".", 1)[0] for p in glob.glob(os.path.join(D, "*.exit"))))
for arm in "LK":
    ri = []; rc = []; same_n = same_md5 = pairs = 0
    for i in insts:
        x = {k: v(os.path.join(D, "%s.%s%s" % (i, arm, k))) for k in ("0a", "fa", "fb", "0b")}
        if any(x[k] is None for k in x) or x["0a"][2] < 50: continue
        pairs += 1
        same_n += len(set(x[k][2] for k in x)) == 1
        md = set(rd(os.path.join(D, "%s.%s%s.pbpmd5" % (i, arm, k))).strip() for k in x)
        same_md5 += len(md) == 1 and "" not in md
        a = (x["0a"][0] + x["0b"][0]) / (2 * x["0a"][2]); b = (x["fa"][0] + x["fb"][0]) / (2 * x["fa"][2])
        ri.append(math.log(b / a))
        a = (x["0a"][1] + x["0b"][1]) / (2 * x["0a"][2]); b = (x["fa"][1] + x["fb"][1]) / (2 * x["fa"][2])
        rc.append(math.log(b / a))
    g = lambda r: math.exp(sum(r) / len(r)) if r else float("nan")
    print("%s: this / main instructions %.3f, cycles %.3f over %d instances (%d with the same conflicts, %d with one proof md5)" % (
        arm, g(ri), g(rc), pairs, same_n, same_md5))
ver = rej = oth = 0
for p in glob.glob(os.path.join(D, "*.veripb")):
    t = rd(p)
    if re.search(r"Checking error|Verification error", t): rej += 1
    elif "s VERIFIED" in t: ver += 1
    else: oth += 1
print("checker: %d VERIFIED, %d REJECTED, %d other" % (ver, rej, oth))
