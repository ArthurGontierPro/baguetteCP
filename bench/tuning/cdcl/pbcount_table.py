#!/usr/bin/env python3
"""D-0353 (agent-pbcount): the price of a conflict at three budgets (pbcount_jobs.sh's layout DIR/b<k>/<inst>.<arm>).
    pbcount_table.py DIR BASE ARM [ARM ...] [--named]
For each budget k: the geometric mean over the sample instances (sample.lst, 50 conflicts or more in both arms) of
ARM's instructions a conflict over BASE's; with --named, the per-instance millions of instructions a conflict and the
conflicts of the named instances (hrc, both qr72 bags, costas 16, kidney 3_20_0.40_3, lot-sizing pigment15d)."""
import os, re, sys, math, glob
d = sys.argv[1]; base = sys.argv[2]; arms = [a for a in sys.argv[3:] if not a.startswith("--")]
named = "--named" in sys.argv
S = os.environ.get("SAMPLE", "/scratch/arthur/pbcost5/sample.lst")
sample = [l.split()[0] for l in open(S) if l.strip()]
NAMED = ["2017_hrc_exp1-1-5145", "H_qr72_bag_def", "H_qr72_bag_u1", "2011_costas-array_16",
         "2019_kidney-exchange_3_20_0.40_3", "2019_lot-sizing_pigment15d.psp", "2013_on-call-rostering_4s-23d",
         "2017_tc-graph-color_k9_39"]
def rd(p):
    try: return open(p).read()
    except OSError: return ""
def v(o):
    m = re.search(r"^(\d+),,instructions", rd(o + ".perf"), re.M)
    c = re.search(r"^stats: conflicts\s+(\d+)", rd(o + ".err"), re.M)
    return (int(m.group(1)), int(c.group(1))) if m and c else None
ks = sorted(int(os.path.basename(p)[1:]) for p in glob.glob(d + "/b*"))
for k in ks:
    bd = "%s/b%d" % (d, k)
    for a in arms:
        rs = []
        for i in sample:
            x, y = v("%s/%s.%s" % (bd, i, a)), v("%s/%s.%s" % (bd, i, base))
            if x and y and x[1] >= 50 and y[1] >= 50:
                rs.append(math.log((x[0] / x[1]) / (y[0] / y[1])))
        print("b%d %s/%s sample: %.3f over %d" % (k, a, base, math.exp(sum(rs) / len(rs)) if rs else float("nan"), len(rs)))
if named:
    for i in NAMED:
        line = "%-34s" % i[:34]
        for k in ks:
            for a in [base] + arms:
                x = v("%s/b%d/%s.%s" % (d, k, i, a))
                line += " | b%d %s %s" % (k, a, ("%.1fM/%d" % (x[0] / x[1] / 1e6, x[1])) if x and x[1] else "-")
        print(line)
