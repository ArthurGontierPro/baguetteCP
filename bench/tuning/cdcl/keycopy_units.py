#!/usr/bin/env python3
"""D-0383 (agent-keycopy): job lines for kc_job.sh.
   kc_units.py OUT SET ARMS KINDS MODES BIN_A[,BIN_B] [DIV] [REPS]
SET: tail (D-0382's eight instances at D-0377's budgets), sample (D-0375's 29 at its budgets), or both.
With two binaries each run is paired (A and B adjacent lines, order alternating, names NAME.A / NAME.B)."""
import sys
FZ = "/scratch/arthur/keycopy/fzn"
TAIL = [
 ("H_qr72_bag_def", 21158, 21158),
 ("2018_concert-hall-cap_concert-cap.mznc2018.148", 26623, 26623),
 ("2024_peacable_queens_pq_n7", 15327, 14030),
 ("2022_generalized-peacable-queens_n8_q3", 24846, 15573),
 ("2016_depot-placement_st70_5", 20088, 15890),
 ("2018_seat-moving_sm-20-20-00", 34490, 34490),
 ("2021_seat-moving_sm-20-20-02", 34092, 17138),
 ("2018_seat-moving_sm-10-12-00", 42220, 22049),
]
SAMPLE = [tuple([l.split()[0], int(l.split()[1]), int(l.split()[2])])
          for l in open("/cluster/arthur/baguette-results/keycopy/budgets-sample.txt") if l.strip()]
T1 = "BAGUETTE_PB_MAX_TERMS=100 BAGUETTE_PB_PROPAGATE_MAX=100"
ARMS = {"K": "", "T1": T1}
out, st, arms, kinds, modes, bins = sys.argv[1:7]
div = int(sys.argv[7]) if len(sys.argv) > 7 else 1
reps = int(sys.argv[8]) if len(sys.argv) > 8 else 1
I = {"tail": TAIL, "sample": SAMPLE, "both": TAIL + [s for s in SAMPLE if s[0] != "H_qr72_bag_def"]}[st]
bins = bins.split(",")
J = "/cluster/arthur/baguette-results/keycopy/tools/kc_job.sh"
k = 0
for r in range(reps):
    for inst, bn, bp in I:
        z = f"{FZ}/{inst}.baguette.fzn"
        for a in arms.split(","):
            for kind in kinds.split(","):
                for m in modes.split(","):
                    nodes = (bn if m == "N" else bp) // div
                    sfx = f".r{r}" if reps > 1 else ""
                    lines = []
                    for tag, b in zip("AB", bins):
                        nm = f"{inst}.{a}.{m}.{kind}{sfx}" + (f".{tag}" if len(bins) > 1 else "")
                        lines.append(f"{J} {out} {nm} {b} {kind} {m} {nodes} {z} {ARMS[a]}".rstrip())
                    k += 1
                    if k % 2 == 0: lines.reverse()
                    print("\n".join(lines))
