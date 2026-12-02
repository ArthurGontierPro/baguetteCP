#!/usr/bin/env python3
"""M19-config-T14 (D-0309): per family, the fixed search against the free one in a series.

    families.py <repo> FREE=results.tsv FIXED=results.tsv [--trust] [--min N]

Reads two arms of a series (bench/series: id, solver, status, wall, objective, ..., verdict) and
prints, per family (the second field of the id `edition_family_instance`), the instances where the
fixed search is better and where the free one is, under the Challenge's order
(arms_compare.verdict: complete > better objective > nothing, two complete answers by time, ties
within 5 % or 1 s), split by the KIND of the win:

  complete   one arm has a complete answer and the other has not
  time       both complete, one faster
  objective  neither complete, one has the better incumbent
  first      neither complete, one has an incumbent and the other none

--trust counts an unverified complete answer (the --no-proof arms). Standard library only.
"""
import os, sys, collections
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "../../../tools/compare"))
import arms_compare as ac

COMPLETE = ("OPT", "UNSAT", "SAT")


def load(path, trust):
    rows = {}
    for line in open(path, errors="replace"):
        f = line.rstrip("\n").split("\t")
        if len(f) < 10 or f[1] != "baguette":
            continue
        rows[f[0]] = dict(id=f[0], status=f[2], wall=f[3], obj=f[4], verdict=f[9],
                          trust="X" if trust else None)
    return rows


def family(i):
    return i.split("_")[1]


def complete(r, trust):
    if r["status"] == "OPT" or r["status"] == "UNSAT":
        return trust or r["verdict"] == "VERIFIED"
    if r["status"] == "SAT" and r["obj"] in ("-", ""):
        return trust or r["verdict"] == "VERIFIED"
    return False


def objective(r):
    o = r["obj"]
    if ":" not in o:
        return None
    sense, v = o.split(":", 1)
    try:
        return sense, int(v)
    except ValueError:
        return None


def kind(a, b, trust):
    """('fixed'|'free'|'tie', kind) for a = free row, b = fixed row."""
    ca, cb = complete(a, trust), complete(b, trust)
    if ca and cb:
        try:
            ta, tb = float(a["wall"]), float(b["wall"])
        except ValueError:
            return "tie", "time"
        if abs(ta - tb) <= max(1.0, 0.05 * max(ta, tb)):
            return "tie", "time"
        return ("fixed" if tb < ta else "free"), "time"
    if ca != cb:
        return ("fixed" if cb else "free"), "complete"
    oa, ob = objective(a), objective(b)
    if oa is None and ob is None:
        return "tie", "none"
    if oa is None or ob is None:
        return ("fixed" if oa is None else "free"), "first"
    if oa[1] == ob[1]:
        return "tie", "objective"
    better_b = ob[1] < oa[1] if oa[0] == "min" else ob[1] > oa[1]
    return ("fixed" if better_b else "free"), "objective"


def main(argv):
    arms = dict(a.split("=", 1) for a in argv[2:] if "=" in a)
    trust = "--trust" in argv
    low = int(argv[argv.index("--min") + 1]) if "--min" in argv else 3
    free, fixed = load(arms["FREE"], trust), load(arms["FIXED"], trust)
    fam = collections.defaultdict(lambda: collections.Counter())
    tot = collections.Counter()
    for i in sorted(set(free) & set(fixed)):
        a, b = free[i], fixed[i]
        if a["status"] == "FLATTEN-FAIL" or b["status"] == "FLATTEN-FAIL":
            continue
        who, k = kind(a, b, trust)
        fam[family(i)]["n"] += 1
        fam[family(i)][who] += 1
        tot[who] += 1
        if who != "tie":
            fam[family(i)][who + ":" + k] += 1
            tot[who + ":" + k] += 1
    ks = ("complete", "time", "objective", "first")
    print("total: fixed %d, free %d, tie %d" % (tot["fixed"], tot["free"], tot["tie"]))
    for w in ("fixed", "free"):
        print("  %s wins by kind: %s" % (w, ", ".join("%s %d" % (k, tot[w + ":" + k]) for k in ks)))
    nf = sum(1 for c in fam.values() if c["fixed"] > c["free"])
    nr = sum(1 for c in fam.values() if c["free"] > c["fixed"])
    print("families: %d, fixed ahead in %d, free ahead in %d, level in %d" % (len(fam), nf, nr, len(fam) - nf - nr))
    hdr = "family\tn\tfixed\tfree\ttie\t" + "\t".join("fx:" + k for k in ks) + "\t" + "\t".join("fr:" + k for k in ks)
    for title, key in (("FIXED ahead by at least %d" % low, lambda c: c["fixed"] - c["free"]),
                       ("FREE ahead by at least %d" % low, lambda c: c["free"] - c["fixed"])):
        print("\n" + title + "\n" + hdr)
        for f, c in sorted(fam.items(), key=lambda fc: -key(fc[1])):
            if key(c) < low:
                continue
            print("\t".join([f] + [str(c[x]) for x in ("n", "fixed", "free", "tie")]
                            + [str(c["fixed:" + k]) for k in ks] + [str(c["free:" + k]) for k in ks]))


if __name__ == "__main__":
    main(sys.argv)
