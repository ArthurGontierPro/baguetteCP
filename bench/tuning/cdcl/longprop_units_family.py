#!/usr/bin/env python3
"""D-0382: stat jobs on D-0377's phase-1 set. lp_units_family.py OUTDIR BIN FZNDIR ARM[,ARM]  (budgets from caprows/p1)"""
import sys
T1 = "BAGUETTE_PB_MAX_TERMS=100 BAGUETTE_PB_PROPAGATE_MAX=100"
ARMS = {"K": "", "T1": T1}
for m in ("0", "25", "50", "100"):
    ARMS[f"T1P{m}"] = T1 + f" BAGUETTE_PB_PARTIAL=on BAGUETTE_PB_PARTIAL_MARGIN={m}"
ARMS["T1P"] = ARMS["T1P25"]
ARMS["KP100"] = "BAGUETTE_PB_PARTIAL=on BAGUETTE_PB_PARTIAL_MARGIN=100"
out, binary, fzn, arms = sys.argv[1:5]
J = "/cluster/arthur/baguette-results/longprop/tools/lp_job.sh"  # this directory's longprop_job.sh
for l in open("/cluster/arthur/baguette-results/caprows/p1/budgets.tsv"):
    f = l.rstrip("\n").split("\t")
    inst, mode, nodes = f[0], f[1], f[2]
    for a in arms.split(","):
        print(f"{J} {out} {inst}.{a}.{mode}.stat {binary} stat {mode} {nodes} {fzn}/{inst}.baguette.fzn {ARMS[a]}".rstrip())
