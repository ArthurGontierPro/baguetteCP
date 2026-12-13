import sys
# instance, N budget, P budget, fzn dir
I = [
 ("H_qr72_bag_def", 21158, 21158, "/scratch/arthur/caprows/fzn"),
 ("2018_concert-hall-cap_concert-cap.mznc2018.148", 26623, 26623, "/scratch/arthur/caprows/fzn"),
 ("2024_peacable_queens_pq_n7", 15327, 14030, "/scratch/arthur/caprows/fzn"),
 ("2022_generalized-peacable-queens_n8_q3", 24846, 15573, "/scratch/arthur/caprows/fzn"),
 ("2016_depot-placement_st70_5", 20088, 15890, "/scratch/arthur/caprows/fzn"),
 ("2018_seat-moving_sm-20-20-00", 34490, 34490, "/scratch/arthur/cdcl/minimise/camp/fzn"),
 ("2021_seat-moving_sm-20-20-02", 34092, 17138, "/scratch/arthur/caprows/fzn"),
 ("2018_seat-moving_sm-10-12-00", 42220, 22049, "/scratch/arthur/caprows/fzn"),
]
T1 = "BAGUETTE_PB_MAX_TERMS=100 BAGUETTE_PB_PROPAGATE_MAX=100"
ARMS = {"K": "", "T1": T1, "T1P": T1 + " BAGUETTE_PB_PARTIAL=on", "KP": "BAGUETTE_PB_PARTIAL=on"}
import os
for a in list(ARMS):
    for m in ("0", "50", "100"):
        ARMS[f"T1P{m}"] = T1 + f" BAGUETTE_PB_PARTIAL=on BAGUETTE_PB_PARTIAL_MARGIN={m}"
out, binary = sys.argv[1], sys.argv[2]
fzn_override = sys.argv[5] if len(sys.argv) > 5 else None
arms = sys.argv[3].split(",")
kinds = sys.argv[4].split(",")
J = "/cluster/arthur/baguette-results/longprop/tools/lp_job.sh"
for inst, bn, bp, d in I:
    z = f"{fzn_override or d}/{inst}.baguette.fzn"
    for a in arms:
        env = ARMS.get(a, "")
        for k in kinds:
            modes = ["N", "P"] if k == "stat" else ["N"]
            for m in modes:
                nodes = bn if m == "N" else bp
                print(f"{J} {out} {inst}.{a}.{m}.{k} {binary} {k} {m} {nodes} {z} {env}".rstrip())
