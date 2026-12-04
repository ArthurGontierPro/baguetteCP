#!/usr/bin/env python3
"""D-0323 continued (agent-defaults): the factor campaign's table, in counts of instances (README.md, "D-0323: the
gate's parameters as factors").

    ARMS="alw auto gate ..." fac_table.py IDS.lst OUT_DIR FZN_DIR [BASE] [WATCH.lst]

For each mode (N --no-proof, P with proof) and each arm against BASE (default alw), on the instances of IDS.lst
that every arm finished:

  complete     OPT, UNSAT, or SAT on a satisfaction model (with proof: whatever the checker said)
  verified     with proof, of those, VERIFIED
  lost/gained  complete under BASE and not under the arm, and the reverse (with proof: VERIFIED)
  solution     has an incumbent or a complete answer
  inc w/l      where neither is complete and one has an incumbent: better / worse incumbent than BASE's
               (arms_compare's verdict, a complete answer first, then the objective, then the time)
  slower/faster  among the instances both complete, how many take more than 1.5 times BASE's time, or less
               than BASE's time over 1.5
  time         geometric mean of arm/BASE time where both complete, 95 % bootstrap interval (analyse.gm_ci)
  stops        exit 5 or rc 137 (a resource budget or the cgroup)
  rejected     REJECTED proofs

Then the instances lost and gained by name, and with WATCH.lst one line per watched instance and arm (status,
objective, time to the first solution). Reads the outputs through analyse.py's own reader. Read-only."""
import os, sys

IDS, OUT, FZN = sys.argv[1:4]
BASE = sys.argv[4] if len(sys.argv) > 4 else "alw"
WATCH = sys.argv[5] if len(sys.argv) > 5 else None
ARMS = os.environ.get("ARMS", "alw auto gate bud d1 d7 c8 c512 b500 b50k").split()
here = os.path.dirname(os.path.abspath(__file__))
sys.argv = ["analyse.py", IDS, IDS, OUT, FZN]
# Appended and removed after the import: this directory holds a signal.py that shadows the standard module.
sys.path.append(here)
import analyse as an  # noqa: E402
sys.path = [p for p in sys.path if os.path.abspath(p) != here]
ac = an.ac


def comp(r):
    return r["status"] in ("OPT", "UNSAT") or (r["status"] == "SAT" and r["obj"] == "-")


def load(ids):
    data, fs = {}, {}
    for i in ids:
        sense, objname = an.sense_of(os.path.join(FZN, i + ".baguette.fzn"))
        for a in ARMS:
            for m in "NP":
                n = os.path.join(OUT, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    data[(i, a, m)] = an.load_run(n, sense, objname, m == "N")
                    fs[(i, a, m)] = an.first_sol(n)
    return data, fs


ids = [l.split("\t")[0].strip() for l in open(IDS) if l.strip() and not l.startswith("#")]
data, fs = load(ids)
for m, mode in (("N", "without proof"), ("P", "with proof")):
    L = [i for i in ids if all((i, a, m) in data for a in ARMS)]
    print("\n## %s: %d of %d instances with every arm, against %s\n" % (mode, len(L), len(ids), BASE))
    print("| arm | complete | verified | lost | gained | solution | inc w/l | slower x1.5 | faster x1.5 | time where both complete | stops | rejected |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|")
    names = {}
    for a in ARMS:
        rs = {i: data[(i, a, m)] for i in L}
        bs = {i: data[(i, BASE, m)] for i in L}
        c = sum(1 for i in L if comp(rs[i]))
        v = sum(1 for i in L if ac.complete(rs[i]))
        lost = [i for i in L if ac.complete(bs[i]) and not ac.complete(rs[i])]
        gained = [i for i in L if ac.complete(rs[i]) and not ac.complete(bs[i])]
        sol = sum(1 for i in L if ac.has_value(rs[i]) or comp(rs[i]))
        w = l = 0
        for i in L:
            x, y = bs[i], rs[i]
            if ac.complete(x) or ac.complete(y) or not (ac.has_value(x) or ac.has_value(y)):
                continue
            k = ac.verdict(x, y)
            w += k > 0
            l += k < 0
        tr = [max(rs[i]["t"], .05) / max(bs[i]["t"], .05) for i in L
              if ac.complete(rs[i]) and ac.complete(bs[i]) and rs[i]["t"] and bs[i]["t"]]
        g = an.gm_ci(tr)
        slow = sum(1 for x in tr if x > 1.5)
        fast = sum(1 for x in tr if x < 1 / 1.5)
        stops = sum(1 for i in L if rs[i]["rc"] in (5, 137))
        rej = sum(1 for i in L if rs[i]["verdict"] == "REJECTED")
        names[a] = (lost, gained)
        print("| %s | %d | %s | %d | %d | %d | %d/%d | %d | %d | %s | %d | %d |" % (
            a, c, v if m == "P" else "-", len(lost), len(gained), sol, w, l, slow, fast,
            "-" if not g else "%.3f [%.3f, %.3f] (n=%d)" % g, stops, rej))
    print("")
    for a in ARMS:
        if a == BASE:
            continue
        lost, gained = names[a]
        print("%s: lost %s; gained %s" % (a, ", ".join(lost) or "-", ", ".join(gained) or "-"))
if WATCH:
    print("\n## watched (not used to choose)\n")
    for i in [l.strip() for l in open(WATCH) if l.strip()]:
        for m in "NP":
            cells = []
            for a in ARMS:
                r = data.get((i, a, m))
                if r is None:
                    cells.append("%s:-" % a)
                    continue
                f = fs.get((i, a, m))
                cells.append("%s:%s %s %s" % (a, r["status"], r["obj"].split(":")[-1] if ":" in r["obj"] else "-",
                                              "%.0fs" % f if f is not None else "nosol"))
            print("%s %s  %s" % (i, m, "  ".join(cells)))
