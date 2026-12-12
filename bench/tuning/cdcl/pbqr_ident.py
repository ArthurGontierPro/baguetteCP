#!/usr/bin/env python3
"""D-0358 (agent-pbqr): byte identity of two binaries at fixed budgets, from pbcount_runner(_v).sh outputs named
DIR/<inst>.<arm><bin>: stdout equal, the stats on stderr equal once every number on a line naming a time is
dropped, and with proof the proof md5 equal and every proof VERIFIED.   pbqr_ident.py DIR ARMS BIN_A BIN_B"""
import os, re, sys, glob
D, arms, A, B = sys.argv[1], sys.argv[2].split(","), sys.argv[3], sys.argv[4]
def rd(p):
    try: return open(p).read()
    except OSError: return None
TIMEISH = re.compile(r"time|cpu|wall|sec|elapsed|[0-9]s\b| s\b|ms\b", re.I)
def stats(e):
    if e is None: return None
    out = []
    for l in e.splitlines():
        if TIMEISH.search(l): l = re.sub(r"[0-9.]+", "#", l)
        out.append(l)
    return out
insts = sorted(set(os.path.basename(p).rsplit(".", 1)[0] for p in glob.glob(os.path.join(D, "*.exit"))))
insts = sorted(set(i for i in insts))
n = same = 0; bad = []; ver = rej = unver = 0
names = sorted(set(re.sub(r"\.(%s)(%s|%s)$" % ("|".join(arms), A, B), "", os.path.basename(p)[:-5]) for p in glob.glob(os.path.join(D, "*.exit"))))
for i in names:
    for a in arms:
        pa, pb = os.path.join(D, "%s.%s%s" % (i, a, A)), os.path.join(D, "%s.%s%s" % (i, a, B))
        if rd(pa + ".exit") is None or rd(pb + ".exit") is None: continue
        n += 1
        ok = rd(pa + ".out") == rd(pb + ".out") and stats(rd(pa + ".err")) == stats(rd(pb + ".err")) and rd(pa + ".exit") == rd(pb + ".exit")
        ma, mb = rd(pa + ".pbpmd5"), rd(pb + ".pbpmd5")
        if ma is not None or mb is not None: ok = ok and ma == mb
        for p in (pa, pb):
            v = rd(p + ".veripb")
            if v is None: continue
            if "Checking error" in v or "Verification error" in v: rej += 1
            elif "s VERIFIED" in v: ver += 1
            else: unver += 1
        if ok: same += 1
        else: bad.append("%s.%s" % (i, a))
print("%s vs %s in %s: %d of %d pairs identical (stdout, stats without times, exit%s)" % (
    A, B, D, same, n, ", proof md5" if ver + rej + unver else ""))
if ver + rej + unver: print("checker: %d VERIFIED, %d REJECTED, %d other (timeout or no verdict)" % (ver, rej, unver))
for b in bad[:30]: print("  differs:", b)
