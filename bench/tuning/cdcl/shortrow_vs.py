#!/usr/bin/env python3
"""D-0379 (agent-shortrow): D-0341's `pb-vs-clause:` counters (BAGUETTE_PB_VS_CLAUSE=1: each learned row of the single
PB analysis against the clause loop's 1UIP clause of the same conflict) summed over the diag runs of each arm.

    shortrow_vs.py OUTDIR TAG...
"""
import glob, os, sys

out, tags = sys.argv[1], sys.argv[2:]
for mode in ("N", "P"):
    for tag in tags:
        tot = {}
        runs = 0
        for p in glob.glob(f"{out}/*.{tag}.{mode}.diag.err"):
            for line in open(p, errors="replace"):
                if line.startswith("pb-vs-clause: "):
                    runs += 1
                    for kv in line.split()[1:]:
                        k, v = kv.split("=")
                        tot[k] = tot.get(k, 0) + int(v)
        if not runs:
            continue
        n = max(tot.get("n", 0), 1)
        rich = tot["n"] - tot["row_clause"]
        rich_no = tot["clause_stronger"] + tot["incomparable"] - tot["row_clause_weaker"]
        print(f"{mode} {tag}: runs {runs}, rows {tot['n']}: row implies the clause (stronger or equal) "
              f"{(tot['row_stronger'] + tot['equal']) / n:.3f}, clause stronger {tot['clause_stronger'] / n:.3f}, "
              f"incomparable {tot['incomparable'] / n:.3f}, unread {tot['unread'] / n:.3f}; jump lower / same / higher "
              f"/ none {tot['jump_row_lower']} / {tot['jump_same']} / {tot['jump_row_higher']} / {tot['row_nojump']}; "
              f"rows saying more than a clause {rich}, of which not implying the clause {rich_no} "
              f"({rich_no / max(rich, 1):.3f})")
