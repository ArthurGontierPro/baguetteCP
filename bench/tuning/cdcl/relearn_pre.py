#!/usr/bin/env python3
"""D-0371 (agent-relearn): the prefilter's table. One run per instance of the default `C'` (no setting) with
BAGUETTE_DIAG=1, without proof, TL s, on the tuning set; for each instance whether it completed and when, its
conflicts, how many of the learned constraints the clause path learned (cdcl-stats `learned`, the 1UIP clauses)
against the single analysis's rows (`pb_sole`), the analyses BAGUETTE_PB_MAX_TERMS gave up (`diag: pb ... too_long`),
the rows BAGUETTE_PB_PROPAGATE_MAX refused (`pb-capped`), the longest learned row (`row_max`), the clauses the
minimisation shortened, and the retention's evictions. Which settings can act on which instance is read off it.
A satisfaction instance is complete at its first solution (job.sh's reading).
    relearn_pre.py IDS FAMILIES OUT FZN_DIR ARM > table.tsv"""
import os, re, sys

ids = [l.split("\t")[0].strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
fam = dict(l.rstrip("\n").split("\t")[:2] for l in open(sys.argv[2]) if "\t" in l)
out, fzn, arm = sys.argv[3], sys.argv[4], sys.argv[5]


def num(pat, s, d=0):
    m = re.search(pat, s, re.M)
    return int(m.group(1)) if m else d


def is_sat(i):
    for l in open(os.path.join(fzn, i + ".baguette.fzn")):
        if l.startswith("solve"):
            return "satisfy" in l
    return False


print("\t".join("id family complete time conflicts clause_learned pb_sole pb_calls too_long capped row_max "
                "min_clauses min_shortened evicted exit".split()))
for i in ids:
    n = os.path.join(out, "%s.%sN" % (i, arm))
    if not os.path.exists(n + ".done"):
        continue
    so = open(n + ".stdout").read()
    co = open(n + ".counters").read()
    comp = bool(re.search(r"^(==========|=====UNSATISFIABLE=====)$", so, re.M)) or (
        is_sat(i) and bool(re.search(r"^----------$", so, re.M)))
    t = open(n + ".time").read().split() if os.path.exists(n + ".time") else []
    tm = float(t[t.index("TIME") + 1]) if "TIME" in t else -1
    ex = open(n + ".exit").read().strip() if os.path.exists(n + ".exit") else "-"
    row = [i, fam.get(i, "-"), int(comp), "%.1f" % tm, num(r"cdcl-stats:.* conflicts=(\d+)", co),
           num(r"cdcl-stats:.* learned=(\d+)", co), num(r"pb_sole=(\d+)", co), num(r"diag: pb calls=(\d+)", co),
           num(r"too_long:(\d+)", co), num(r"^pb-capped: (\d+)", co), num(r"row_max=(\d+)", co),
           num(r"diag: minimise setting=\S+ clauses=(\d+)", co), num(r"shortened=(\d+)", co),
           num(r"(\d+) evicted", co), ex]
    print("\t".join(str(x) for x in row))
