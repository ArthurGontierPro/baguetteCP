#!/usr/bin/env python3
"""D-0364 (agent-pbwhere): the job lists of the measurement `pbwhere`, after pbcamp_campjobs.sh and mkjobs.py.

    pbwhere_jobs.py SETDIR PBCAMP_OUT PBCAMP_OUT06 OUTDIR

SETDIR holds set-N.ids and set-P.ids (pbwhere_set.py: the held-out instances campaign pbcamp's time_bar was computed
on, 130 without proof and 105 with). An instance is run only in the modes whose set holds it. Twelve arms, all on one
binary: the L side L, S1, S2, S3 (no switch, BAGUETTE_SEED unset, 1, 2, 3), C' as K, KS1..KS3 (C + BAGUETTE_PB_MAX_TERMS=50,
D-0358) and C'' as KL, KLS1..KLS3 (C' with BAGUETTE_PB_CLAUSE=loop in place of rowclause, D-0361), C being D-0356's six
settings. As mkjobs.py: each instance's runs adjacent, the arm order rotated by one per instance, the mode order
alternating, so that every arm of an instance runs under the same load. Two departures from mkjobs.py, neither of which
favours an arm: the instances go to the node pbcamp ran them on (fataepyc-07's to fataepyc-07, fataepyc-06's to
fataepyc-04, the same hardware, idle), and they are ordered by pbcamp's time for them (its 8 arms' solver plus checker
seconds, the longest first), so that the hour-long checks do not make the campaign's tail. Writes OUTDIR/pbwhere-07.jobs
and OUTDIR/pbwhere-04.jobs, naming the instances under /scratch/arthur/cdcl/pbwhere_NN/camp/fzn."""
import os, re, sys

setdir, pbout, pbout06, od = sys.argv[1:5]
C = ("BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_PROPAGATE_MAX=50,BAGUETTE_PB_COUNT_OPEN=on,"
     "BAGUETTE_PB_HYBRID=on,BAGUETTE_PB_MAX_TERMS=50")
K = C + ",BAGUETTE_PB_CLAUSE=rowclause"
KL = C + ",BAGUETTE_PB_CLAUSE=loop"
ARMS = [("L", "-"), ("S1", "BAGUETTE_SEED=1"), ("S2", "BAGUETTE_SEED=2"), ("S3", "BAGUETTE_SEED=3"),
        ("K", K), ("KS1", K + ",BAGUETTE_SEED=1"), ("KS2", K + ",BAGUETTE_SEED=2"), ("KS3", K + ",BAGUETTE_SEED=3"),
        ("KL", KL), ("KLS1", KL + ",BAGUETTE_SEED=1"), ("KLS2", KL + ",BAGUETTE_SEED=2"), ("KLS3", KL + ",BAGUETTE_SEED=3")]
MODES = [("N", "--no-proof"), ("P", "--proof")]
sets = {m: [l.strip() for l in open(os.path.join(setdir, "set-%s.ids" % m)) if l.strip()] for m, _ in MODES}
ids = sorted(set(sets["N"]) | set(sets["P"]))


def secs(n, ext, key):
    try:
        g = re.search(key + r" (\S+)", open(n + "." + ext).read())
        return float(g.group(1)) if g else 0.0
    except OSError:
        return 0.0


cost = {}
for i in ids:
    s = 0.0
    for m, _ in MODES:
        if i not in sets[m]:
            continue
        for a in ("L", "S1", "S2", "S3", "C", "CS1", "CS2", "CS3"):
            n = os.path.join(pbout, "%s.%s%s" % (i, a, m))
            s += secs(n, "time", "TIME") + secs(n, "vtime", "VTIME")
    cost[i] = s
node = {i: ("04" if os.path.exists(os.path.join(pbout06, i + ".LN.done")) else "07") for i in ids}
for nd in ("07", "04"):
    mine = sorted((i for i in ids if node[i] == nd), key=lambda i: (-cost[i], i))
    with open(os.path.join(od, "pbwhere-%s.jobs" % nd), "w") as f:
        for k, i in enumerate(mine):
            z = "/scratch/arthur/cdcl/pbwhere_%s/camp/fzn/%s.baguette.fzn" % (nd, i)
            modes = [mm for mm in MODES if i in sets[mm[0]]]
            if k % 2:
                modes = modes[::-1]
            r = k % len(ARMS)
            for mode, flag in modes:
                for a, env in ARMS[r:] + ARMS[:r]:
                    f.write("%s.%s%s %s %s %s\n" % (i, a, mode, env, flag, z))
    print(nd, len(mine), "instances")
