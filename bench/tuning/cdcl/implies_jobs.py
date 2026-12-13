#!/usr/bin/env python3
"""D-0380 (agent-implies): a unit list at fixed node budgets, shortrow_jobs.py's (D-0379).

    implies_jobs.py BUDGETS.tsv BINDIR FZNDIR OUTDIR ARMS KINDS [CHECK] > units.txt

ARMS is a comma list of arm names (ARMS below), each arm NAME or NAME@BIN to run another binary of BINDIR (default
`v2`). KINDS is a comma list among stat, diag. One line per UNIT: every arm's run of one instance, mode and kind,
started together and waited for, so the arms compared run side by side on one node under one load. With CHECK, a
stat run with proof is judged by veripb before its proof is deleted.
"""
import sys

VS = ["BAGUETTE_PB_VS_CLAUSE=1"]
ARMS = {
    # the default C' (BAGUETTE_PB_CLAUSE=loop), and with D-0341's diagnostic and D-0380's classes
    "K": [],
    "KV": VS,
    # D-0380 section 4's candidates (BAGUETTE_PB_IMPLIES)
    "A": ["BAGUETTE_PB_IMPLIES=clause"],
    "B": ["BAGUETTE_PB_IMPLIES=both"],
    "M": ["BAGUETTE_PB_IMPLIES=minimise"],
    "MA": ["BAGUETTE_PB_IMPLIES=minclause"],
}
for _a in ("A", "B", "M", "MA"):
    ARMS[_a + "V"] = ARMS[_a] + VS

JOB = "/cluster/arthur/baguette-results/implies/tools/implies_job.sh"


def main():
    budgets, bindir, fzndir, outdir, arms, kinds = sys.argv[1:7]
    check = len(sys.argv) > 7 and sys.argv[7] == "CHECK"
    arms = [a.split("@") for a in arms.split(",")]
    lines = [l.rstrip("\n").split("\t") for l in open(budgets) if l.strip()]
    for iid, mode, nodes, *_rest in lines:
        fzn = f"{fzndir}/{iid}.baguette.fzn"
        for kind in kinds.split(","):
            cmds = []
            for a in arms:
                name, binary = a[0], (a[1] if len(a) > 1 else "v2")
                tag = name if len(a) == 1 else f"{name}-{binary}"
                run = f"{iid}.{tag}.{mode}.{kind}"
                env = " ".join(ARMS[name] + (["CHECK=1"] if check and kind == "stat" and mode == "P" else []))
                cmds.append(f"{JOB} {outdir} {run} {bindir}/{binary} {kind} {mode} {nodes} {fzn} {env}".rstrip())
            print(" & ".join(cmds) + " & wait")


main()
