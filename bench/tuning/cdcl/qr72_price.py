#!/usr/bin/env python3
"""D-0363 (agent-qr72): the sample's price a conflict from pbcount_jobs.sh outputs DIR/<mode>/b<k>/<inst>.<arm>: per mode
   and budget, the geometric mean over the instances of ARM's instructions (and cycles) a conflict over L's, those with
   50 conflicts or more on both sides; and ARM2 over ARM1 (the same search when the two are byte-identical).
   With proof, the checker's verdicts. The instances outside SAMPLE (sample.lst by default) are printed one by one.
   qr72_price.py DIR L ARM1 ARM2"""
import sys, re, math, os, glob
D, L, A1, A2 = sys.argv[1:5]
SAMPLE = set(l.split()[0] for l in open(os.environ.get("SAMPLE", "/scratch/arthur/pbcost5/sample.lst")) if l.strip())
def rd(p):
    try: return open(p).read()
    except OSError: return ""
def v(o):
    perf = rd(o + ".perf")
    i = re.search(r"^(\d+),,instructions", perf, re.M); c = re.search(r"^(\d+),,cycles", perf, re.M)
    n = re.search(r"^stats: conflicts\s+(\d+)", rd(o + ".err"), re.M)
    return (int(i.group(1)), int(c.group(1)) if c else 0, int(n.group(1))) if i and n else None
def gm(xs): return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")
for mode in ("N", "P"):
    for k in (1, 3, 6):
        d = os.path.join(D, mode, "b%d" % k)
        if not os.path.isdir(d): continue
        alli = sorted(set(os.path.basename(p)[:-5].rsplit(".", 1)[0] for p in glob.glob(os.path.join(d, "*.exit"))))
        insts = [i for i in alli if i in SAMPLE]
        for i in alli:
            if i in SAMPLE: continue
            l = v(os.path.join(d, "%s.%s" % (i, L))); a = v(os.path.join(d, "%s.%s" % (i, A1)))
            b = v(os.path.join(d, "%s.%s" % (i, A2)))
            if l and a and b:
                print("   %s b%d %s (outside the sample): M instr a conflict %s %.2f, %s %.2f, %s %.2f; M cycles %.2f, %.2f, %.2f" % (
                    mode, k, i, L, l[0] / l[2] / 1e6, A1, a[0] / a[2] / 1e6, A2, b[0] / b[2] / 1e6,
                    l[1] / l[2] / 1e6, a[1] / a[2] / 1e6, b[1] / b[2] / 1e6))
        r = {A1: ([], []), A2: ([], [])}; r21 = ([], []); same = 0; pairs = 0
        for i in insts:
            l = v(os.path.join(d, "%s.%s" % (i, L)))
            xs = {a: v(os.path.join(d, "%s.%s" % (i, a))) for a in (A1, A2)}
            for a, x in xs.items():
                if l and x and l[2] >= 50 and x[2] >= 50:
                    r[a][0].append((x[0] / x[2]) / (l[0] / l[2]))
                    if x[1] and l[1]: r[a][1].append((x[1] / x[2]) / (l[1] / l[2]))
            a, b = xs[A1], xs[A2]
            if a and b and a[2] >= 50 and b[2] >= 50:
                pairs += 1; same += a[2] == b[2]
                r21[0].append((b[0] / b[2]) / (a[0] / a[2]))
                if a[1] and b[1]: r21[1].append((b[1] / b[2]) / (a[1] / a[2]))
        ver = rej = oth = 0
        for p in glob.glob(os.path.join(d, "*.veripb")):
            t = rd(p)
            if re.search(r"Checking error|Verification error", t): rej += 1
            elif "s VERIFIED" in t: ver += 1
            else: oth += 1
        print("%s b%d: %s/%s instr %.3f cycles %.3f (%d) | %s/%s instr %.3f cycles %.3f (%d) | %s/%s instr %.3f cycles %.3f "
              "(%d pairs, %d with the same conflicts)%s" % (
              mode, k, A1, L, gm(r[A1][0]), gm(r[A1][1]), len(r[A1][0]), A2, L, gm(r[A2][0]), gm(r[A2][1]), len(r[A2][0]),
              A2, A1, gm(r21[0]), gm(r21[1]), pairs, same,
              (" | checker %d VERIFIED, %d REJECTED, %d other" % (ver, rej, oth)) if mode == "P" else ""))
