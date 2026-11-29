#!/usr/bin/env python3
"""D-0277: the ten tuning-set instances, live heap and table at node N, main against NEW.
usage: tune_table.py RUNS OLD NEW N ID [ID ...]"""
import sys

R, OLD, NEW, N = sys.argv[1:5]


def read(tag, iid):
    live, table, kinds = None, 0, {}
    try:
        for line in open(f"{R}/{tag}/PB/{iid}.probe.tsv"):
            f = line.rstrip("\n").split("\t")
            if f[0] == "gc" and f[1] == f"atnode{N}" and f[4] == "live_words":
                live = int(f[5]) * 8
            elif f[0] == "tpart" and not f[-3].endswith(".n") and "distinct" not in f[-3]:
                table += int(f[-1])
            elif f[0] == "kind" and f[1] == f"atnode{N}" and len(f) > 5:
                kinds[f[4]] = int(f[5]) * 8
    except OSError:
        return None
    return live, table, kinds.get("expl.hashcons", 0)


tl = [0, 0]
print("| instance | live (MB), main -> new | change | table (MB) | `expl.hashcons` (MB) |")
print("|---|---|---|---|---|")
for iid in sys.argv[5:]:
    a, b = read(OLD, iid), read(NEW, iid)
    if not a or not b or a[0] is None or b[0] is None:
        print(f"| {iid} | missing | | | |")
        continue
    tl[0] += a[0]
    tl[1] += b[0]
    print(f"| {iid} | {a[0] / 1e6:.0f} -> {b[0] / 1e6:.0f} | {100 * (b[0] - a[0]) / a[0]:+.1f} % | "
          f"{a[1] / 1e6:.1f} -> {b[1] / 1e6:.1f} | {a[2] / 1e6:.0f} -> {b[2] / 1e6:.0f} |")
print(f"| the ten | {tl[0] / 1e6:.0f} -> {tl[1] / 1e6:.0f} | {100 * (tl[1] - tl[0]) / tl[0]:+.1f} % | | |")
