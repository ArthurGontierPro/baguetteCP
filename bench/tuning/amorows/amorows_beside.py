#!/usr/bin/env python3
"""D-0385 (agent-amorows): reported beside the rule, deciding nothing (D-0385 section 5).

    amorows_beside.py OUT FZN_DIR HELDOUT_IDS CODES_IDS SIZES

Over the with-proof runs of campaign `amorows` (OUT, the union of the nodes' out/ directories): the held-out instances
split into those whose all_different rows the candidate changes (an all_different with a pairwise table of at most 16 M
rows in SIZES, D-0272's tables_size.py on the campaign's .fzn) and the others, where both sides run the same bytes;
per group and side, the completions of each draw and their mean, and the net (on the second group a measure of the
campaign's noise). Then, over the answers both sides complete (VERIFIED) in the same draw pair (L-AM, S1-AMS1, ...),
the geometric mean of the candidate's veripb time and proof size against the default's, per group; and the candidate's
checks that went over the 3 600 s (TIMEOUT-CHECK) against the default's. The runs are read through analyse.py's
load_run (imported) and complete is analyse.py's own."""
import math, os, re, statistics, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "cdcl"))
import analyse as an  # noqa: E402

out, fzn, held_p, codes_p, sizes_p = sys.argv[1:6]
ids = lambda p: [l.split("\t")[0].strip() for l in open(p) if l.strip() and not l.startswith("#")]
held, codes = ids(held_p), ids(codes_p)
changed = set()
for l in open(sizes_p):
    f = l.split()
    if len(f) >= 3 and int(f[1]) > 0 and int(f[2]) <= 16_000_000:
        changed.add(f[0])
PAIRS = [("L", "AM"), ("S1", "AMS1"), ("S2", "AMS2"), ("S3", "AMS3")]
rd = lambda p: open(p).read() if os.path.exists(p) else ""


def run(i, a):
    n = os.path.join(out, "%s.%sP" % (i, a))
    if not os.path.exists(n + ".done"):
        return None
    s, o = an.sense_of(os.path.join(fzn, i + ".baguette.fzn"))
    r = an.load_run(n, s, o, False)
    m = re.search(r"VTIME (\S+) (\S+)", rd(n + ".vtime"))
    r["vt"] = float(m.group(1)) if m else None
    sz = rd(n + ".pbpsize").strip()
    r["pbp"] = int(sz) if sz.isdigit() else None
    return r


data = {(i, a): run(i, a) for i in held + codes for p in PAIRS for a in p}
gm = lambda v: math.exp(sum(map(math.log, v)) / len(v)) if v else float("nan")
for name, grp in (("rows changed", [i for i in held if i in changed]), ("rows the same", [i for i in held if i not in changed])):
    print("\n# held-out, %s (%d instances)" % (name, len(grp)))
    for side in (0, 1):
        comps = []
        for p in PAIRS:
            a = p[side]
            comps.append(sum(1 for i in grp if data[(i, a)] and an.ac.complete(data[(i, a)])))
        print("  %s side %s: %s, mean %.2f" % ("default" if side == 0 else "candidate", " ".join(p[side] for p in PAIRS),
                                              comps, statistics.mean(comps)))
    vt, sz, both = [], [], 0
    for i in grp:
        for l, x in PAIRS:
            dl, dx = data[(i, l)], data[(i, x)]
            if dl and dx and an.ac.complete(dl) and an.ac.complete(dx):
                both += 1
                if dl["vt"] and dx["vt"] and dl["vt"] > 0.5:
                    vt.append(dx["vt"] / dl["vt"])
                if dl["pbp"] and dx["pbp"]:
                    sz.append(dx["pbp"] / dl["pbp"])
    print("  answers both sides complete in the same draw pair: %d; candidate/default veripb time gm %.3f (%d with "
          "the default's check over 0.5 s), proof size gm %.3f (%d)" % (both, gm(vt), len(vt), gm(sz), len(sz)))
    tc = {side: sum(1 for i in grp for p in PAIRS if data[(i, p[side])] and data[(i, p[side])]["verdict"] == "TIMEOUT-CHECK")
          for side in (0, 1)}
    rj = {side: sum(1 for i in grp for p in PAIRS if data[(i, p[side])] and data[(i, p[side])]["verdict"] == "REJECTED")
          for side in (0, 1)}
    print("  checks over 3 600 s: default %d, candidate %d; rejected: default %d, candidate %d" % (tc[0], tc[1], rj[0], rj[1]))
