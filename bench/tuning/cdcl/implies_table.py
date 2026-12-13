#!/usr/bin/env python3
"""D-0380 (agent-implies): the fixed-budget table of the BAGUETTE_PB_IMPLIES arms against the default, from
implies_jobs.py's runs (shortrow_table.py's, D-0379, with D-0380's columns).

    implies_table.py BUDGETS.tsv OUTDIR BASE ARMS [--per-instance]

BASE and ARMS are run tags (`K`, `A`). D-0380's columns, from the diag run (BAGUETTE_PB_VS_CLAUSE=1): of the conflicts
whose PB row says more than a clause, the share whose learned constraints imply the 1UIP clause (a row that implies it,
a row replaced by the clause, a row learned beside it), the rows replaced and paired (`pb-implies`), and the minimised
rows and their steps (`pb-minimise`). Per mode and group of instances (D-0368's three families, the pilot's
lost instances, qr72 def, seat-moving 00), for each arm against BASE at the same node budget:
  - instructions:u and cycles:u a conflict and a node over BASE's, geometric means over the instance-modes where both
    runs made at least MINC conflicts (a node budget fixes the decisions, so a node's price is the price to the same
    search point); conflicts a node over BASE's;
  - from the diag run: the analyses, the share given up `too_long`, the rows learned and those saying more than a
    clause (`genuine`, the PB rows the search keeps), their mean terms, the shortenings and those that brought the row
    under the cap (sums over the group);
  - peak RSS and proof bytes over BASE's (geometric means), the runs that stopped, the runs complete in the budget,
    and on the optimisations neither completes the share where the arm's incumbent is better (a tie a half).
"""
import math
import os
import re
import sys

MINC = 1000
FAM = "/cluster/arthur/baguette-results/rows2/ids"
FZN = "/scratch/arthur/shortrow/fzn"


# caprows_p1_table.py's helpers (D-0377), copied: that module runs its main on import.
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


def gm(xs):
    xs = [x for x in xs if x and x > 0]
    return (math.exp(sum(math.log(x) for x in xs) / len(xs)), len(xs)) if xs else (float("nan"), 0)


def diag_run(out, name):
    b = os.path.join(out, name)
    if not os.path.exists(b + ".done"):
        return None
    e = rd(b + ".err")
    d = {"exit": int((rd(b + ".exit").strip() or "-1"))}
    m = re.search(r"^diag: pb calls=(\d+) learned=(\d+) genuine=(\d+) .*row_terms=(\d+) .*fallbacks=(\S*)", e, re.M)
    if m:
        d["calls"], d["learned"], d["genuine"], d["rterms"] = (int(m.group(i)) for i in range(1, 5))
        fb = dict(kv.split(":") for kv in m.group(5).split(",") if ":" in kv)
    else:
        d["calls"] = d["learned"] = d["genuine"] = d["rterms"] = 0
        fb = {}
    d["too_long"] = int(fb.get("too_long", 0))
    m = re.search(r"^diag: pb-short calls=(\d+) fit=(\d+) weakened=(\d+) moved=(\d+) rows=(\d+) richer=(\d+)", e, re.M)
    d["sh"] = [int(m.group(i)) for i in range(1, 7)] if m else [0] * 6
    vs = {}
    for line in e.splitlines():
        for head in ("pb-vs-clause: ", "pb-implies: "):
            if line.startswith(head):
                for kv in line.split()[1:]:
                    k, v = kv.split("=")
                    vs[head[:-2] + ":" + k] = int(v)
    g = lambda k: vs.get(k, 0)
    d["vs_n"] = g("pb-vs-clause:n") + g("pb-implies:clause")
    d["vs_imp"] = (g("pb-vs-clause:equal") + g("pb-vs-clause:row_stronger") + g("pb-implies:clause")
                   + g("pb-implies:both"))
    d["repl"], d["pair"] = g("pb-implies:clause"), g("pb-implies:both")
    m = re.search(r"^diag: pb-minimise rows=(\d+) steps=(\d+) nothing=(\d+) given_up=(\d+)", e, re.M)
    d["min"] = [int(m.group(i)) for i in range(1, 5)] if m else [0] * 4
    d["conf"] = counts(e)[1]
    return d


def main():
    budgets, out, base, arms = sys.argv[1:5]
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
    mismatch = 0
    for mode in "NP":
        print(f"\n## {'without' if mode == 'N' else 'with'} proof")
        print("| group (instances) | arm | instr/conflict | cycles/conflict | cycles/node | conflicts/node | analyses | "
              "too_long share | rows learned / richer | mean terms | imply the clause | replaced / paired | minimised (steps, "
              "given up) | peak RSS | proof bytes | stops | complete | incumbent better / worse / equal (share) |")
        print("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
        for g in ("all", "alldiff", "cumulative", "element", "pilot", "qr72", "camp"):
            ids = groups.get((mode, g), [])
            if not ids:
                continue
            for a in [base] + arms:
                ri, rc, rcn, rn, rm, rp = [], [], [], [], [], []
                calls = tl = lr = gen = rt = shc = shf = stops = comp = w = l = t = 0
                vn = vi = rep = par = mr = ms = mg = 0
                for i in ids:
                    k, x = stat_run(out, f"{i}.{base}.{mode}.stat"), stat_run(out, f"{i}.{a}.{mode}.stat")
                    dx = diag_run(out, f"{i}.{a}.{mode}.diag")
                    if not k or not x:
                        continue
                    if x["exit"] in (5, 137):
                        stops += 1
                    sn = sense(FZN, i)
                    (ck, ok), (cx, ox) = answer(k, sn), answer(x, sn)
                    comp += cx
                    if a != base and not ck and not cx and sn[0] in ("min", "max") and (ok is not None or ox is not None):
                        if ok == ox:
                            t += 1
                        elif ok is None or (ox is not None and (ox < ok if sn[0] == "min" else ox > ok)):
                            w += 1
                        else:
                            l += 1
                    if dx:
                        calls += dx["calls"]; tl += dx["too_long"]; lr += dx["learned"]; gen += dx["genuine"]
                        rt += dx["rterms"]; shc += dx["sh"][0]; shf += dx["sh"][1]
                        vn += dx["vs_n"]; vi += dx["vs_imp"]; rep += dx["repl"]; par += dx["pair"]
                        mr += dx["min"][0]; ms += dx["min"][1]; mg += dx["min"][3]
                        if mode == "N" and dx["conf"] != x["conf"]:
                            mismatch += 1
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
                        rcn.append((x["cyc"] / x["nodes"]) / (k["cyc"] / k["nodes"]))
                    rn.append((x["conf"] / x["nodes"]) / (k["conf"] / k["nodes"]))
                    if per and a != base:
                        print(f"  {i} {a} {mode}: instr/conf {ri[-1]:.3f} cyc/conf {rc[-1]:.3f} cyc/node {rcn[-1]:.3f} "
                              f"conf {x['conf']} vs {k['conf']}")
                fi, nn = gm(ri)
                fc, _ = gm(rc)
                fcn, _ = gm(rcn)
                fn, _ = gm(rn)
                fm, _ = gm(rm)
                fp, _ = gm(rp)
                share = tl / calls if calls else float("nan")
                inc = f"{w} / {l} / {t} ({(w + t / 2) / (w + l + t) if w + l + t else 0.5:.3f})" if a != base else ""
                print(f"| {g} ({len(ids)}, {nn} with >= {MINC} conflicts) | {a} | {fi:.3f} | {fc:.3f} | {fcn:.3f} | "
                      f"{fn:.3f} | {calls} | {share:.3f} | {lr} / {gen} | {rt / lr if lr else 0:.1f} | "
                      f"{vi / vn if vn else float('nan'):.3f} | {vn - rep} kept, {rep} / {par} | {mr} ({ms}, {mg}) | "
                      f"{fm:.3f} | {fp:.3f} | {stops} | {comp} | {inc} |")
    print(f"\ndiag runs whose conflicts differ from their stat run without proof: {mismatch} (counted per group)")


main()
