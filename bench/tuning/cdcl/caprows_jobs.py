#!/usr/bin/env python3
"""D-0377 (agent-caprows): phase 1's job list, from caprows_budgets.py's table.

    caprows_jobs.py BUDGETS.tsv BIN FZNDIR OUTDIR ARMS > jobs.txt

ARMS is a comma list among K T1 T1R KR T2 T2R. One line per UNIT, a bash command that starts every arm's run of one
instance, mode and kind at once and waits for them: the `stat` unit (perf stat, the proof in mode P) and the `diag`
unit (BAGUETTE_DIAG, without proof, at that mode's budget). So the arms compared run side by side on one node under
one load. caprows_worker.sh takes the units from the list.
"""
import sys

ROWS = ["BAGUETTE_ALLDIFF_ROW=tight", "BAGUETTE_ELEMENT_ROW=on"]
ARMS = {
    "K": [],
    "T1": ["BAGUETTE_PB_MAX_TERMS=100", "BAGUETTE_PB_PROPAGATE_MAX=100"],
    "T2": ["BAGUETTE_PB_MAX_TERMS=200", "BAGUETTE_PB_PROPAGATE_MAX=200"],
}
ARMS["T1R"] = ARMS["T1"] + ROWS
ARMS["T2R"] = ARMS["T2"] + ROWS
ARMS["KR"] = ROWS

JOB = "/cluster/arthur/baguette-results/caprows/tools/caprows_job.sh"


def main():
    budgets, binary, fzndir, outdir, arms = sys.argv[1:6]
    arms = arms.split(",")
    lines = [l.rstrip("\n").split("\t") for l in open(budgets) if l.strip()]
    for iid, mode, nodes, *_rest in lines:
        fzn = f"{fzndir}/{iid}.baguette.fzn"
        for kind in ("stat", "diag"):
            cmds = []
            for a in arms:
                name = f"{iid}.{a}.{mode}.{kind}"
                env = " ".join(ARMS[a])
                cmds.append(f"{JOB} {outdir} {name} {binary} {kind} {mode} {nodes} {fzn} {env}".rstrip())
            print(" & ".join(cmds) + " & wait")


main()
