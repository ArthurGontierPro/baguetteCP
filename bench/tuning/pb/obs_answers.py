#!/usr/bin/env python3
"""M19-config-T20 (D-0315): before a re-record of the differential lanes, are the ANSWERS the same?

    obs_answers.py OLD_REF_DIR NEW_REF_DIR

Each is a reference tree of scripts/diff_lane.sh (<config>/<name>.obs, lines `rc N` and `out <stdout line>`).
A run of the lane stops at a node budget, so a run whose search changed may hold another incumbent. What must
not change is a COMPLETE answer: for every observation present on both sides, the status is read off stdout
(UNSAT, complete with `==========`, UNKNOWN, or incomplete with the number of solutions printed), and

  - both complete: the last solution block must be the same text, or the run is listed under `complete, other
    solution` (the same optimum by another assignment is legitimate and is looked at by hand: an optimisation
    model prints its objective among the output variables);
  - UNSAT on one side and a solution on the other, or rc differing: listed under `CONTRADICTION` and the exit
    status is 1;
  - complete on one side only: listed, with the side (a budget reached earlier or later, legitimate).

Prints the counts and the lists. Exit 1 on a contradiction."""
import os, sys
old, new = sys.argv[1:3]


def read(p):
    rc, out = None, []
    for l in open(p, errors="replace"):
        if l.startswith("rc "):
            rc = l.split()[1]
        elif l.startswith("out "):
            out.append(l[4:].rstrip("\n"))
        elif l.rstrip("\n") == "out":
            out.append("")
    unsat = "=====UNSATISFIABLE=====" in out
    done = "==========" in out
    nsol = sum(1 for l in out if l == "----------")
    last = []
    if nsol:
        k = len(out) - 1 - out[::-1].index("----------")
        j = k - 1
        while j >= 0 and out[j] != "----------":
            j -= 1
        last = out[j + 1:k]
    st = "UNSAT" if unsat else ("COMPLETE" if done or False else ("sol" if nsol else "none"))
    return rc, st, nsol, last


same = diff_incomplete = 0
other_solution, one_side, contradiction, missing = [], [], [], []
for cfg in sorted(os.listdir(old)):
    d = os.path.join(old, cfg)
    if not os.path.isdir(d):
        continue
    for f in sorted(os.listdir(d)):
        if not f.endswith(".obs"):
            continue
        n = os.path.join(new, cfg, f)
        if not os.path.exists(n):
            missing.append("%s/%s" % (cfg, f))
            continue
        a, b = read(os.path.join(d, f)), read(n)
        name = "%s/%s" % (cfg, f[:-4])
        if a == b:
            same += 1
        elif a[0] != b[0] or {a[1], b[1]} in ({"UNSAT", "sol"}, {"UNSAT", "COMPLETE"}):
            contradiction.append("%s: rc %s -> %s, %s -> %s" % (name, a[0], b[0], a[1], b[1]))
        elif a[1] == "COMPLETE" and b[1] == "COMPLETE":
            other_solution.append(name)
        elif "COMPLETE" in (a[1], b[1]) or "UNSAT" in (a[1], b[1]):
            one_side.append("%s: %s -> %s" % (name, a[1], b[1]))
        else:
            diff_incomplete += 1
print("observations with the same exit status, status and last solution: %d" % same)
print("incomplete on both sides with another incumbent or count of solutions: %d" % diff_incomplete)
print("complete on one side only: %d" % len(one_side))
for x in one_side:
    print("  " + x)
print("complete on both sides, other last solution (check the objective by hand): %d" % len(other_solution))
for x in other_solution:
    print("  " + x)
print("missing on the new side: %d" % len(missing))
print("CONTRADICTION: %d" % len(contradiction))
for x in contradiction:
    print("  " + x)
sys.exit(1 if contradiction else 0)
