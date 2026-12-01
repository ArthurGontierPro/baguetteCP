#!/usr/bin/env python3
"""D-0300 (M19-config-T17 continued): where the failed literals of BAGUETTE_PROBE=root fall in its pass, and what
a yield stop of K probes in a row without a failure would keep, on D-0286's 81 instances.

    python3 -I census.py PRE_OUT_DIR EASY_LIST > census.md

PRE_OUT_DIR holds <id>.census.stderr (BAGUETTE_PROBE=root, BAGUETTE_PROBE_STATS=1, BAGUETTE_NODE_LIMIT=1, so the run
is the pass); EASY_LIST names the instances D-0286's `off` solved in under 20 s without proof. The cut is
simulated on the recorded sequence: the pass is deterministic up to the stop (the stop is a count between two
probes), so the probes and failures before it are those of the full pass.
"""
import sys, os, re, glob, statistics

KS = [25, 50, 100, 200, 300, 500, 1000, 2000]


def cut(probed, fails, k):
    """(probes made, failures kept) under a yield stop of k."""
    last = 0
    for f in fails:
        if f - last - 1 >= k:
            return last + k, sum(1 for g in fails if g <= last)
        last = f
    if probed - last >= k:
        return last + k, len(fails)
    return probed, len(fails)


def main(argv):
    out, easy_f = argv[1], argv[2]
    easy = {l.strip() for l in open(easy_f) if l.strip()}
    rows = []
    for p in sorted(glob.glob(os.path.join(out, "*.census.stderr"))):
        i = os.path.basename(p).split(".census")[0]
        t = open(p, errors="replace").read()
        m = re.search(r"probe: candidates=(\d+) probed=(\d+) failed=(\d+) passes=(\d+) runs=(\d+) cpu=([\d.]+) "
                      r"budget_hit=(\w+)", t)
        f = re.search(r"probe_fails: ([\d,]*)", t)
        if not m: continue
        fails = [int(x) for x in f.group(1).split(",") if x] if f else []
        rows.append((i, int(m.group(2)), fails, float(m.group(6)), m.group(7) == "true"))
    P = print
    P("# D-0300: where the failed literals of `root` fall in its pass (%d instances, %d of them solved by off "
      "in under 20 s)\n" % (len(rows), sum(1 for r in rows if r[0] in easy)))
    P("Per instance: probes, failures, the probe index of the median and of the last failure, the longest run of "
      "probes without a failure before the last failure, the pass CPU, whether the budget ended it.\n")
    P("| instance | easy | probed | failed | median failure at | last failure at | longest dry run before it | cpu s | budget hit |")
    P("|---|---|---|---|---|---|---|---|---|")
    for i, n, fails, cpu, bh in rows:
        gaps, last = [], 0
        for f in fails:
            gaps.append(f - last - 1); last = f
        P("| %s | %s | %d | %d | %s | %s | %s | %.2f | %s |" % (
            i, "yes" if i in easy else "", n, len(fails), fails[len(fails) // 2] if fails else "-",
            fails[-1] if fails else "-", max(gaps) if gaps else "-", cpu, "yes" if bh else ""))
    P("\nA yield stop of K: the share of the probes made and of the failures kept, median [q1, q3] over the "
      "instances with at least one failure (all / easy), and the instances that keep every failure.\n")
    P("| K | probes made, all | failures kept, all | keep all failures | probes made, easy | failures kept, easy | probes made, instances with no failure |")
    P("|---|---|---|---|---|---|---|")
    def q(v):
        if not v: return "-"
        v = sorted(v); k = len(v)
        return "%.3f [%.3f, %.3f]" % (statistics.median(v), v[k // 4], v[(3 * k) // 4])
    for k in KS:
        pm, fk, pe, fe, pz, full = [], [], [], [], [], 0
        for i, n, fails, cpu, bh in rows:
            if n == 0: continue
            made, kept = cut(n, fails, k)
            if fails:
                pm.append(made / n); fk.append(kept / len(fails)); full += kept == len(fails)
                if i in easy: pe.append(made / n); fe.append(kept / len(fails))
            else:
                pz.append(made / n)
        P("| %d | %s | %s | %d of %d | %s | %s | %s |" % (k, q(pm), q(fk), full, len(fk), q(pe), q(fe), q(pz)))


if __name__ == "__main__":
    main(sys.argv)
