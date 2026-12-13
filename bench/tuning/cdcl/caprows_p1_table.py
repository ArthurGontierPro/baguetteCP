#!/usr/bin/env python3
"""D-0377 (agent-caprows): phase 1's table, from the runs of caprows_jobs.py.

    caprows_p1_table.py BUDGETS.tsv OUTDIR ARMS [--per-instance]

Per mode and group of instances (each family of D-0368's inventory, the pilot's lost instances, qr72 def), for each arm:
  - the price: instructions:u and cycles:u a conflict over K's, geometric mean over the instances where both runs made
    at least MINC conflicts (the same node budget for every arm, so a run's conflicts are its own);
  - the conflicts a node, over K's (the search: an arm that learns longer rows may conflict more or less a node);
  - from the diag run: the share of analyses given up `too_long`, the family rows handed (alldiff, element, cumulative),
    the derived rows offered and used by the analysis, the learned rows over 50 and over 100 terms (sums over the group);
  - the peak RSS over K's (geometric mean), the runs that stopped (exit 5 or 137), and with proof the proof bytes over K's;
  - the search at equal decisions: the runs complete within the budget, and over the optimisations neither completes
    the share where the arm's incumbent is better than K's at the same budget (a tie a half).
"""
import math
import os
import re
import sys

MINC = 1000
FAM = "/cluster/arthur/baguette-results/rows2/ids"


def rd(p):
    try:
        return open(p).read()
    except OSError:
        return ""


def counts(e):
    """the run's nodes and conflicts, from --stats"""
    n = re.search(r"^stats: nodes\s+(\d+)", e, re.M)
    c = re.search(r"^stats: conflicts\s+(\d+)", e, re.M)
    return (int(n.group(1)) if n else None, int(c.group(1)) if c else None)


SENSE = {}


def sense(fzndir, iid):
    if iid not in SENSE:
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import analyse as an  # noqa: E402

        SENSE[iid] = an.sense_of(os.path.join(fzndir, iid + ".baguette.fzn"))
    return SENSE[iid]


def answer(r, sn):
    """(complete, objective or None) from the run's stdout"""
    out = r["stdout"]
    lines = [l.strip() for l in out.splitlines()]
    comp = "==========" in lines or "=====UNSATISFIABLE=====" in lines or (sn[0] == "-" and "----------" in lines)
    obj = None
    if sn[1] != "-":
        pat = re.compile(r"^" + re.escape(sn[1]) + r"\s*=\s*(-?\d+)\s*;")
        for l in lines:
            m = pat.match(l)
            if m:
                obj = int(m.group(1))
    return comp and r["exit"] == 0, obj


def stat_run(out, name):
    b = os.path.join(out, name)
    if not os.path.exists(b + ".done"):
        return None
    r = {"exit": int((rd(b + ".exit").strip() or "-1"))}
    t = rd(b + ".time").split()
    r["wall"] = float(t[1]) if len(t) > 2 else None
    r["rss"] = int(t[2]) if len(t) > 2 else None
    e = rd(b + ".err")
    r["nodes"], r["conf"] = counts(e)
    for l in rd(b + ".perf").splitlines():
        f = l.split(",")
        if len(f) > 2 and f[0].isdigit():
            r["instr" if f[2].startswith("instr") else "cyc"] = int(f[0])
    r["stdout"] = rd(b + ".out")
    s = rd(b + ".sizes").split()
    r["pbp"] = int(s[0]) if s and s[0].isdigit() else None
    return r


def diag_run(out, name):
    b = os.path.join(out, name)
    if not os.path.exists(b + ".done"):
        return None
    e = rd(b + ".err")
    d = {"exit": int((rd(b + ".exit").strip() or "-1"))}
    m = re.search(r"^diag: pb calls=(\d+) .*fallbacks=(\S*)", e, re.M)
    d["calls"] = int(m.group(1)) if m else 0
    fb = dict(kv.split(":") for kv in m.group(2).split(",") if ":" in kv) if m else {}
    d["too_long"] = int(fb.get("too_long", 0))
    m = re.search(r"^diag: pb-long over_50=(\d+) over_100=(\d+)", e, re.M)
    d["o50"], d["o100"] = (int(m.group(1)), int(m.group(2))) if m else (0, 0)
    m = re.search(r"^diag: pb-derived offered=(\d+) used=(\d+)", e, re.M)
    d["offered"], d["used"] = (int(m.group(1)), int(m.group(2))) if m else (0, 0)
    h = 0
    for pat in (r"^diag: alldiff-rows asked=\d+ pushes=(\d+) conflicts=(\d+)", r"^diag: element-rows asked=\d+ handed=(\d+)",
                r"^diag: cumulative-rows asked=\d+ handed=(\d+)"):
        for mm in re.finditer(pat, e, re.M):
            h += sum(int(g) for g in mm.groups())
    d["handed"] = h
    d["conf"] = counts(e)[1]
    return d


def gm(xs):
    xs = [x for x in xs if x and x > 0]
    return (math.exp(sum(math.log(x) for x in xs) / len(xs)), len(xs)) if xs else (float("nan"), 0)


def main():
    budgets, out, arms = sys.argv[1:4]
    fzndir = "/scratch/arthur/caprows/fzn"
    per = "--per-instance" in sys.argv
    arms = arms.split(",")
    rows = [l.rstrip("\n").split("\t") for l in open(budgets) if l.strip()]
    fam = {}
    for f in ("alldiff", "cumulative", "element"):
        for l in open(os.path.join(FAM, f + ".ids")):
            fam.setdefault(l.strip(), []).append(f)
    groups = {}
    for iid, mode, nodes, kn, kw, kc, src in rows:
        gs = fam.get(iid, []) if src == "rows2" else [src]
        for g in gs + ["all"]:
            groups.setdefault((mode, g), []).append(iid)
    mismatch = {"N": 0, "P": 0}
    for mode in "NP":
        print(f"\n## {'without' if mode == 'N' else 'with'} proof")
        print("| group (instances) | arm | instr/conflict | cycles/conflict | conflicts/node | too_long share | rows handed | "
              "derived offered / used | learned > 50 / > 100 | peak RSS | stops | proof bytes | complete in budget | "
              "incumbent better / worse / equal (share) |")
        print("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
        for g in ("all", "alldiff", "cumulative", "element", "pilot", "qr72"):
            ids = groups.get((mode, g), [])
            if not ids:
                continue
            for a in arms:
                ri, rc, rn, rm, rp = [], [], [], [], []
                calls = tl = hand = off = used = o50 = o100 = stops = comp = w = l = t = 0
                for i in ids:
                    k, x = stat_run(out, f"{i}.K.{mode}.stat"), stat_run(out, f"{i}.{a}.{mode}.stat")
                    dx = diag_run(out, f"{i}.{a}.{mode}.diag")
                    if not k or not x:
                        continue
                    if x["exit"] in (5, 137):
                        stops += 1
                    sn = sense(fzndir, i)
                    (ck, ok), (cx, ox) = answer(k, sn), answer(x, sn)
                    comp += cx
                    if not ck and not cx and sn[0] in ("min", "max") and (ok is not None or ox is not None):
                        if ok == ox:
                            t += 1
                        elif ok is None or (ox is not None and (ox < ok if sn[0] == "min" else ox > ok)):
                            w += 1
                        else:
                            l += 1
                    if dx:
                        calls += dx["calls"]; tl += dx["too_long"]; hand += dx["handed"]; off += dx["offered"]
                        used += dx["used"]; o50 += dx["o50"]; o100 += dx["o100"]
                        if dx["conf"] != x["conf"]:
                            mismatch[mode] += 1
                    if k.get("rss") and x.get("rss"):
                        rm.append(x["rss"] / k["rss"])
                    if k.get("pbp") and x.get("pbp"):
                        rp.append(x["pbp"] / k["pbp"])
                    if not (k["conf"] and x["conf"]) or k["conf"] < MINC or x["conf"] < MINC:
                        continue
                    if k.get("instr") and x.get("instr"):
                        ri.append((x["instr"] / x["conf"]) / (k["instr"] / k["conf"]))
                    if k.get("cyc") and x.get("cyc"):
                        rc.append((x["cyc"] / x["conf"]) / (k["cyc"] / k["conf"]))
                    rn.append((x["conf"] / x["nodes"]) / (k["conf"] / k["nodes"]))
                    if per and a != "K":
                        print(f"  {i} {a}: instr/conf {ri[-1]:.3f} cyc/conf {rc[-1] if rc else float('nan'):.3f} "
                              f"conf {x['conf']} vs {k['conf']}")
                fi, nn = gm(ri)
                fc, _ = gm(rc)
                fn, _ = gm(rn)
                fm, nm = gm(rm)
                fp, _ = gm(rp)
                share = tl / calls if calls else float("nan")
                print(f"| {g} ({len(ids)}, {nn} with >= {MINC} conflicts) | {a} | {fi:.3f} | {fc:.3f} | {fn:.3f} | "
                      f"{share:.3f} | {hand} | {off} / {used} | {o50} / {o100} | {fm:.3f} | {stops} | "
                      f"{fp:.3f} | {comp} | {w} / {l} / {t} ({(w + t / 2) / (w + l + t) if w + l + t else 0.5:.3f}) |")
    print(f"\ndiag runs (without proof) whose conflicts differ from their stat run: {mismatch['N']} against the stat runs "
          f"without proof, {mismatch['P']} against those with proof (counted per group, so a run may count more than once)")


main()
