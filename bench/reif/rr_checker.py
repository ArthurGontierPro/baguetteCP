#!/usr/bin/env python3
"""D-0324 (agent-defaults): the checker's columns of a verdict campaign, beside D-0307's rule (README.md, "D-0324").

    rr_checker.py IDS.lst OUT_DIR FZN_DIR [BASE] [FLOOR] [ARM ...]

Reads the runs OUT_DIR/<id>.<arm>P.* that bench/tuning/pb/job.sh wrote (with proof only), through
bench/tuning/pb/analyse.py's own reader, so a status and a verdict mean what they mean in the rule's table.
Prints, for each arm (default arms: def defb clr, base def, floor defb), on the instances of IDS.lst that every
arm finished:

  complete    OPT, UNSAT, or SAT on a satisfaction model, whatever the checker said
  verified    of those, VERIFIED
  unverified  of those, not VERIFIED and not REJECTED: the check hit its time or memory limit, or failed
  rejected    REJECTED
  veripb s    veripb's wall time summed over the arm's VERIFIED answers
  vtime ratio arm/BASE, geometric mean over the instances both VERIFY, with a 95 % bootstrap interval
              (2 000 resamples, analyse.py's gm_ci)
  bytes ratio arm/BASE, geometric mean of .pbp + .opb bytes over the instances both complete

and the instances whose verified state differs from BASE's. Standard library only, read-only."""
import os, sys

IDS, OUT, FZN = sys.argv[1:4]
rest = sys.argv[4:]
BASE = rest[0] if len(rest) > 0 else "def"
FLOOR = rest[1] if len(rest) > 1 else "defb"
ARMS = [BASE, FLOOR] + [a for a in (rest[2:] or ["clr"]) if a not in (BASE, FLOOR)]
here = os.path.dirname(os.path.abspath(__file__))
pb = os.path.abspath(os.path.join(here, "../tuning/pb"))
sys.argv = ["analyse.py", IDS, IDS, OUT, FZN]
# Appended, and removed once analyse.py is in: bench/tuning/pb holds a signal.py that would shadow the
# standard library's module for every later import.
sys.path.append(pb)
import analyse as an  # noqa: E402  (reads sys.argv at import)
sys.path = [p for p in sys.path if os.path.abspath(p) != pb]

ids = [l.split("\t")[0].strip() for l in open(IDS) if l.strip() and not l.startswith("#")]
data = {}
for i in ids:
    sense, objname = an.sense_of(os.path.join(FZN, i + ".baguette.fzn"))
    for a in ARMS:
        n = os.path.join(OUT, "%s.%sP" % (i, a))
        if os.path.exists(n + ".done"):
            data[(i, a)] = an.load_run(n, sense, objname, False)
L = [i for i in ids if all((i, a) in data for a in ARMS)]


def comp(r):
    return r["status"] in ("OPT", "UNSAT") or (r["status"] == "SAT" and r["obj"] == "-")


print("with proof, %d instances of %d with every arm (%s), base %s, floor %s" % (len(L), len(ids), " ".join(ARMS), BASE, FLOOR))
print("")
print("| arm | complete | verified | unverified | rejected | veripb s (verified) | vtime ratio vs %s | bytes ratio vs %s |" % (BASE, BASE))
print("|---|---|---|---|---|---|---|---|")
for a in ARMS:
    rs = [data[(i, a)] for i in L]
    c = [r for r in rs if comp(r)]
    v = [r for r in c if r["verdict"] == "VERIFIED"]
    rej = [r for r in rs if r["verdict"] == "REJECTED"]
    unv = [r for r in c if r["verdict"] not in ("VERIFIED", "REJECTED")]
    vs = sum(r["vtime"] or 0 for r in v)
    vr = [max(data[(i, a)]["vtime"], 0.05) / max(data[(i, BASE)]["vtime"], 0.05) for i in L
          if data[(i, a)]["verdict"] == "VERIFIED" and data[(i, BASE)]["verdict"] == "VERIFIED"
          and data[(i, a)]["vtime"] is not None and data[(i, BASE)]["vtime"] is not None]
    br = [data[(i, a)]["bytes"] / data[(i, BASE)]["bytes"] for i in L
          if comp(data[(i, a)]) and comp(data[(i, BASE)]) and data[(i, a)]["bytes"] and data[(i, BASE)]["bytes"]]
    g = an.gm_ci(vr)
    gb = an.gm(br) if br else float("nan")
    print("| %s | %d | %d | %d | %d | %.0f | %s | %.3f (n=%d) |" % (
        a, len(c), len(v), len(unv), len(rej), vs,
        "-" if not g else "%.3f [%.3f, %.3f] n=%d" % g, gb, len(br)))
print("")
for a in ARMS:
    if a == BASE:
        continue
    diff = []
    for i in L:
        x, y = data[(i, BASE)], data[(i, a)]
        vx, vy = x["verdict"] == "VERIFIED", y["verdict"] == "VERIFIED"
        if vx != vy or comp(x) != comp(y):
            diff.append("%s (%s %s %s / %s %s %s)" % (
                i, x["status"], x["verdict"], "%.0f" % x["t"] if x["t"] else "-",
                y["status"], y["verdict"], "%.0f" % y["t"] if y["t"] else "-"))
    print("%s against %s, complete or verified differs on %d: %s" % (a, BASE, len(diff), "; ".join(diff) or "-"))
