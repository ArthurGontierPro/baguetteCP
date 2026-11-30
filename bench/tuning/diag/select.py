#!/usr/bin/env python3
"""D-0283 step 2: the 60 instances of the diag campaign, from D-0267's runs (step1.py's c2.pkl cache).

    python3 -I select.py C2_PKL HELDOUT.lst > instances.lst

Rule, fixed before any diag run: (a) one instance per family among the instances some arm of D-0267
completed without proof with the slower run >= 1 s (the speed comparisons need both arms complete),
the instance of the family with the largest |log wall ratio| of rec, cls or prb against off; the 48
families with the largest such move. (b) 12 instances no arm completed, at most one per family and
not a family of (a), in md5(id) order (per-node costs and the probe census at scale).
"""
import sys, os, math, pickle, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def main(argv):
    d = pickle.load(open(argv[1], "rb"))
    rows = [l.rstrip("\n").split("\t") for l in open(argv[2]) if l.strip() and not l.startswith("#")]
    fam = {r[0]: r[1] for r in rows}
    best = {}
    for i in fam:
        x = d.get((i, "off", "N"))
        if not x: continue
        mv = 0.0
        for a in ("rec", "cls", "prb"):
            y = d.get((i, a, "N"))
            if y and x["complete"] and y["complete"] and x["t"] and y["t"] and max(x["t"], y["t"]) >= 1.0:
                mv = max(mv, abs(math.log(y["t"] / x["t"])))
            elif y and (x["complete"] != y["complete"]):
                mv = max(mv, 5.0)  # a status flip is the largest move
        if mv > 0 and (fam[i] not in best or mv > best[fam[i]][0]):
            best[fam[i]] = (mv, i)
    a = sorted(best.values(), reverse=True)[:48]
    fa = {fam[i] for _, i in a}
    none = []
    for i in fam:
        if fam[i] in fa: continue
        if all(not d.get((i, arm, "N"), {"complete": False})["complete"] for arm in ("off", "offb", "rec", "cls", "prb")):
            none.append((hashlib.md5(i.encode()).hexdigest(), i))
    b, seen = [], set()
    for _, i in sorted(none):
        if fam[i] in seen: continue
        seen.add(fam[i]); b.append(i)
        if len(b) == 12: break
    print("# D-0283 diag set: %d moved (largest |log ratio| per family), %d none-complete" % (len(a), len(b)))
    for mv, i in a: print("%s\t%s\tmoved\t%.2f" % (i, fam[i], mv))
    for i in b: print("%s\t%s\tnone\t-" % (i, fam[i]))


if __name__ == "__main__":
    main(sys.argv)
