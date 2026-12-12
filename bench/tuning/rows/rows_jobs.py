#!/usr/bin/env python3
"""D-0359 (agent-richrows) step 2: the job list of campaign `rows`, after bench/tuning/cdcl/mkjobs.py.

    rows_jobs.py FZN_DIR IDS_DIR [FAMILY ...] > rows.jobs

IDS_DIR holds one FAMILY.ids per family (the held-out instances whose flattened file calls the family's builtin, and
costas 14 for all_different). Every instance of the union gets the C side, C CS1 CS2 CS3 (D-0356's `C`, its six
settings, with BAGUETTE_SEED unset, 1, 2, 3), and for each family it holds that family's four arms:

    alldiff     A AS1 AS2 AS3   C + BAGUETTE_ALLDIFF_ROW=tight
    gcc         G GS1 GS2 GS3   C + BAGUETTE_GCC_ROW=tight
    cumulative  K KS1 KS2 KS3   C + BAGUETTE_CUMULATIVE_ROW=off   (the row is on under C: K is the side without it)
    element     E ES1 ES2 ES3   C + BAGUETTE_ELEMENT_ROW=on       (step 3, only when that family is named)

both modes. As mkjobs.py: each instance's runs adjacent, the arm order rotated by one per instance, the mode order
alternating, the instances in md5 order of the id. FAMILY defaults to alldiff gcc cumulative."""
import hashlib, os, sys

C = ("BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_CLAUSE=rowclause,BAGUETTE_PB_PROPAGATE_MAX=50,"
     "BAGUETTE_PB_COUNT_OPEN=on,BAGUETTE_PB_HYBRID=on")
SWITCH = {"alldiff": ("A", "BAGUETTE_ALLDIFF_ROW=tight"), "gcc": ("G", "BAGUETTE_GCC_ROW=tight"),
          "cumulative": ("K", "BAGUETTE_CUMULATIVE_ROW=off"), "element": ("E", "BAGUETTE_ELEMENT_ROW=on")}


def side(letter, extra):
    env = C + ("," + extra if extra else "")
    out = [(letter, env)]
    for s in (1, 2, 3):
        out.append(("%sS%d" % (letter, s), env + ",BAGUETTE_SEED=%d" % s))
    return out


def main(argv):
    d, idsdir = argv[1], argv[2]
    fams = argv[3:] or ["alldiff", "gcc", "cumulative"]
    holds = {}
    for f in fams:
        for l in open(os.path.join(idsdir, f + ".ids")):
            i = l.strip()
            if i and not i.startswith("#"):
                holds.setdefault(i, []).append(f)
    ids = sorted(holds, key=lambda i: hashlib.md5(i.encode()).hexdigest())
    allm = [("N", "--no-proof"), ("P", "--proof")]
    for k, i in enumerate(ids):
        arms = side("C", "")
        for f in fams:
            if f in holds[i]:
                arms += side(*SWITCH[f])
        z = "%s/%s.baguette.fzn" % (d, i)
        modes = allm if k % 2 == 0 else allm[::-1]
        for mode, flag in modes:
            r = k % len(arms)
            for a, env in arms[r:] + arms[:r]:
                print("%s.%s%s %s %s %s" % (i, a, mode, env, flag, z))


if __name__ == "__main__":
    main(sys.argv)
