#!/usr/bin/env python3
"""D-0382: the family table (D-0377's phase-1 set) from lp_job.sh's stat runs.
    lp_family.py OUTDIR BASE ARM [ARM...]
Per mode and arm, over BASE: geometric means of instructions a conflict, cycles a conflict and cycles a node over the
instance-modes where both runs made at least 1 000 conflicts (the same node budget), the peak RSS; and the incumbent
share at equal decisions over the optimisations neither run completes (a tie a half), as caprows_p1_table.py."""
import math, os, sys
import types
sys.path.insert(0, "/scratch/arthur/wt-longprop/bench/tuning/cdcl")
_src = open("/scratch/arthur/wt-longprop/bench/tuning/cdcl/caprows_p1_table.py").read()
cp = types.ModuleType("cp"); cp.__file__ = "/scratch/arthur/wt-longprop/bench/tuning/cdcl/caprows_p1_table.py"
exec(_src[: _src.index("def main")], cp.__dict__)
FZN = "/scratch/arthur/caprows/fzn"
out, base, arms = sys.argv[1], sys.argv[2], sys.argv[3:]
rows = [l.rstrip("\n").split("\t") for l in open("/cluster/arthur/baguette-results/caprows/p1/budgets.tsv")]
for mode in "NP":
    print(f"mode {mode}")
    for a in arms:
        ic, cc, cn, rs = [], [], [], []
        better = worse = equal = 0; missing = 0; comp_b = comp_a = 0; n = 0
        for f in rows:
            if f[1] != mode: continue
            iid = f[0]
            b = cp.stat_run(out, f"{iid}.{base}.{mode}.stat"); r = cp.stat_run(out, f"{iid}.{a}.{mode}.stat")
            if not b or not r or b.get("cyc") is None or r.get("cyc") is None:
                missing += 1; continue
            n += 1
            if b["conf"] and r["conf"] and b["conf"] >= 1000 and r["conf"] >= 1000:
                ic.append((r["instr"] / r["conf"]) / (b["instr"] / b["conf"]))
                cc.append((r["cyc"] / r["conf"]) / (b["cyc"] / b["conf"]))
                cn.append((r["cyc"] / r["nodes"]) / (b["cyc"] / b["nodes"]))
                rs.append(r["rss"] / b["rss"])
            sn = cp.sense(FZN, iid)
            cb, ob = cp.answer(b, sn); ca, oa = cp.answer(r, sn)
            comp_b += cb; comp_a += ca
            if sn[1] != "-" and not cb and not ca and ob is not None and oa is not None:
                if oa == ob: equal += 1
                elif (oa < ob) == (sn[0] == "min"): better += 1
                else: worse += 1
        g = lambda x: math.exp(sum(map(math.log, x)) / len(x)) if x else float("nan")
        tot = better + worse + equal
        print(f"  {a:8s} over {base}: {len(cc)} of {n} instance-modes ({missing} missing): instr/conf {g(ic):.3f} cyc/conf {g(cc):.3f} "
              f"cyc/node {g(cn):.3f} rss {g(rs):.3f} | complete {comp_a} vs {comp_b} | incumbent {better}/{worse}/{equal} "
              f"share {(better + equal / 2) / tot if tot else float('nan'):.3f}")
