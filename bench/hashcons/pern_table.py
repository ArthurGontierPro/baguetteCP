#!/usr/bin/env python3
"""D-0277: instructions per node, (I(N) - I(1)) / (N - 1), old (base) against NEW, with the output
md5s and wall/peak RSS at N. usage: pern_table.py NEW inst:N [inst:N ...]"""
import sys

W = "/scratch/arthur/hashcons-work/pernode"
NEW = sys.argv[1]


def instr(f):
    for l in open(f):
        if "instructions" in l:
            return int(l.split(",")[0])
    return None


def timev(f, key):
    for l in open(f):
        if key in l:
            return l.split(": ")[1].strip()
    return "?"


for x in sys.argv[2:]:
    inst, n = x.split(":")
    n = int(n)
    for mode in ["pf", "np"]:
        for s in ["free", "fixed"]:
            r = {}
            try:
                for tag in ["base", NEW]:
                    p = f"{W}/{tag}.{inst}.{mode}.{s}"
                    a = instr(f"{p}.{n}.perf")
                    b = instr(f"{p}.1.perf")
                    r[tag] = (a - b) / (n - 1)
                    r[tag + "md5"] = open(f"{p}.{n}.md5").read().split()
                    r[tag + "rss"] = int(timev(f"{p}.{n}.time", "Maximum resident")) // 1024
                    r[tag + "wall"] = timev(f"{p}.{n}.time", "Elapsed")
            except Exception as e:
                print(f"| {inst} | {mode} | {s} | {n} | missing ({e}) |")
                continue
            same = "same" if r["basemd5"] == r[NEW + "md5"] else "DIFF"
            ch = 100 * (r[NEW] - r["base"]) / r["base"]
            print(
                f"| {inst} | {'yes' if mode == 'pf' else 'no'} | {s} | {n} | "
                f"{r['base'] / 1e6:.3f} -> {r[NEW] / 1e6:.3f} | {ch:+.2f} % | "
                f"{r['baserss']} -> {r[NEW + 'rss']} MB | {r['basewall']} -> {r[NEW + 'wall']} | {same} |"
            )
