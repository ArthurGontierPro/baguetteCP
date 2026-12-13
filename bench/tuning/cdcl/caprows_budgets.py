#!/usr/bin/env python3
"""D-0377 (agent-caprows): the fixed node budgets of phase 1.

For each instance and mode, the default's own 300 s run of an earlier campaign gives its nodes and wall time:
campaign pbcamp3 (D-0367, the `K` side = C', seed unset) for the held-out instances, the relearn pilot (D-0371, `K`)
for the tuning instances. An instance is measured in a mode iff that run lasted at least MIN_WALL seconds (complete
or not): below it a fivefold price changes no answer at 300 s. The budget is a fifth of the run's nodes (D-0375's
choice), the same for every arm.

    caprows_budgets.py OUT.tsv            lines: id  mode(N|P)  nodes_budget  k_nodes  k_wall  k_complete  source
"""
import os
import re
import sys

MIN_WALL = 60.0
PBCAMP3 = "/cluster/arthur/baguette-results/pbcamp3/camp/out"
PILOT = "/cluster/arthur/baguette-results/relearn/pilot/out"
ROWS2 = "/cluster/arthur/baguette-results/rows2/ids/union.ids"
PILOT_LOST = [
    # T1's losses in D-0371's pilot, then T2's
    "2015_project-planning_ProjectPlannertest_16_6", "2020_stable-goods_s-d7", "2024_peacable_queens_pq_n7",
    "2013_radiation_i7-15", "2022_vaccine_v857", "2016_elitserien_handball7",
    "2018_concert-hall-cap_concert-cap.mznc2018.148", "2024_tiny-cvrp_easy_instance_04", "2019_hrc_exp2-1-5145",
    "2011_depot-placement_ulysses16_5", "2020_minimal-decision-sets_cleve_train5",
]


def read_run(d, iid, arm):
    base = os.path.join(d, f"{iid}.{arm}")
    try:
        t = open(base + ".time").read().split()
        wall = float(t[1])
        c = open(base + ".counters").read()
    except (OSError, IndexError, ValueError):
        return None
    m = re.search(r"cdcl-stats: \S+ nodes=(\d+)", c) or re.search(r"stats: nodes\s+(\d+)", c)
    if not m:
        return None
    complete = re.search(r"^limit: reached", c, re.M) is None
    return int(m.group(1)), wall, complete


def main():
    out = open(sys.argv[1], "w")
    rows2 = [l.strip() for l in open(ROWS2) if l.strip()]
    plan = [(i, PBCAMP3, "rows2") for i in rows2] + [("H_qr72_bag_def", PBCAMP3, "qr72")]
    plan += [(i, PILOT, "pilot") for i in PILOT_LOST]
    kept = {"N": 0, "P": 0}
    for iid, d, src in plan:
        for mode in "NP":
            r = read_run(d, iid, "K" + mode)
            if r is None:
                print(f"missing {iid} K{mode}", file=sys.stderr)
                continue
            nodes, wall, complete = r
            if wall < MIN_WALL:
                continue
            kept[mode] += 1
            out.write(f"{iid}\t{mode}\t{max(nodes // 5, 1)}\t{nodes}\t{wall:.1f}\t{int(complete)}\t{src}\n")
    print(f"kept N={kept['N']} P={kept['P']}", file=sys.stderr)


main()
