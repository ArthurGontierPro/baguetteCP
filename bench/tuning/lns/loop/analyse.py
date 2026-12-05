#!/usr/bin/env python3
"""M19-config-T20 (D-0320): bench/tuning/cdcl/analyse.py (D-0328) with the guide's counters (--stats lines opt-lns
and opt-walk) summed per arm. M19-config-T23 (D-0328): the tables of the CDCL campaigns, in counts of instances.

    ARMS="def defb L C5 C20" BASE=def FLOOR=defb CANDS="C20" analyse.py IDS FAMILIES OUT_DIR [FZN_DIR] [--controls IDS]

Runs are OUT_DIR/<id>.<ARM><N|P> (N --no-proof, P with proof), as job.sh writes them. Per mode and per arm against
BASE: complete answers (verified with proof), gained and lost, instances more than 1.5 times faster or slower where
both complete, the time ratio where both complete (geometric mean, 95 % bootstrap interval), the best solution at
the stop better / worse / equal on the instances neither completes, resource stops, rejected proofs, and the
counters of the loop (nodes and conflicts, decisions per conflict, levels undone per jump, trail entries undone per
conflict, propagator runs per conflict; medians over the instances with at least 50 conflicts in both arms).

The rule (bench/tuning/cdcl/README.md, written before the held-out runs). X stays out of the default iff, in
either mode, against BASE: (i) net complete answers (VERIFIED with proof) below -|net(FLOOR)|; (ii) the time ratio's
interval lies entirely above 1; (iii) the best-objective share on the instances neither completes is below
min(share(FLOOR), 1 - share(FLOOR)); (iv) a control instance complete (VERIFIED with proof) under BASE and under
FLOOR is not complete under X; (v) a proof is REJECTED."""
import os, re, sys, math, statistics, random
from collections import defaultdict

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "../../../../tools/compare"))
sys.path.insert(0, here)
import arms_compare as ac

ARMS = os.environ.get("ARMS", "def defb L").split()
BASE = os.environ.get("BASE", "def")
FLOOR = os.environ.get("FLOOR", "defb")
CANDS = os.environ.get("CANDS", "").split()


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def sense_of(fzn):
    with open(fzn, "rb") as fh:
        fh.seek(0, 2); n = fh.tell(); w = 65536
        while True:
            fh.seek(max(0, n - w)); s = fh.read().decode(errors="replace")
            k = s.rfind("\nsolve")
            if k >= 0 or w >= n: break
            w *= 4
        if k >= 0: s = s[k + 1:]
    m = re.search(r"^solve\b.*?\b(minimize|maximize)\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", s, re.M | re.S)
    if not m: return "-", "-"
    return ("min" if m.group(1) == "minimize" else "max"), m.group(2)


def load_run(n, sense, objname, trust):
    rc = int(rd(n + ".exit").strip() or 1)
    lines = [l.strip() for l in rd(n + ".stdout").splitlines()]
    nsols = sum(1 for l in lines if l == "----------")
    unsat = "=====UNSATISFIABLE=====" in lines; done = "==========" in lines
    obj = None
    if objname != "-":
        pat = re.compile(r"^" + re.escape(objname) + r"\s*=\s*(-?\d+)\s*;")
        for l in lines:
            m = pat.match(l)
            if m: obj = m.group(1)
    if rc in (124, 137): st = "TIMEOUT"
    elif rc == 0:
        if unsat and nsols: st = "ERROR"
        elif unsat: st = "UNSAT"
        elif sense in ("min", "max"): st = "OPT" if (done and nsols) else ("SAT" if nsols else "UNKNOWN")
        else: st = "SAT" if nsols else "UNKNOWN"
    elif rc in (2, 3, 5): st = "REFUSED"
    else: st = "ERROR"
    objective = ("%s:%s" % (sense, obj if obj is not None else "-")) if sense in ("min", "max") else "-"
    t = re.search(r"TIME (\S+) (\S+)", rd(n + ".time"))
    v = rd(n + ".veripb")
    if not v: ver = "-"
    elif "s VERIFIED" in v: ver = "VERIFIED"
    elif "Checking error" in v or "Verification error" in v: ver = "REJECTED"
    elif "exit 124" in v: ver = "TIMEOUT-CHECK"
    else: ver = "CHECK-ERROR"
    c = {}
    cnt = rd(n + ".counters")
    m = re.search(r"^cdcl-stats: (.*)$", cnt, re.M)
    if m:
        for kv in m.group(1).split():
            k, _, x = kv.partition("=")
            if x.lstrip("-").isdigit(): c[k] = int(x)
    m = re.search(r"^stats: props\s+(\d+)", cnt, re.M)
    if m: c["props"] = int(m.group(1))
    m = re.search(r"^stats: opt-lns\s+(\d+) nbhds\s+neighbourhoods: (\d+) improved, (\d+) exhausted, (\d+) out of budget; (\d+) variables fixed; fraction now ([0-9.]+)", cnt, re.M)
    if m:
        c["nbhds"], c["nb_imp"], c["nb_exh"], c["nb_bud"], c["nb_fixed"] = (int(m.group(k)) for k in range(1, 6))
        c["fraction"] = float(m.group(6))
    m = re.search(r"^stats: opt-walk\s+(\d+) walks\s+jumps back into a placed prefix: (\d+) literals decided again, (\d+)", cnt, re.M)
    if m:
        c["walks"], c["redec"], c["ex_walk"] = (int(m.group(k)) for k in range(1, 4))
    return dict(status=st, obj=objective, t=float(t.group(1)) if t else None, verdict=ver, trust=trust, rc=rc, c=c)


def gm_ci(rs, seed=328):
    if not rs:
        return None
    lg = [math.log(r) for r in rs]
    g = math.exp(sum(lg) / len(lg))
    rnd = random.Random(seed); bs = []
    for _ in range(2000):
        x = [lg[rnd.randrange(len(lg))] for _ in lg]
        bs.append(math.exp(sum(x) / len(x)))
    bs.sort()
    return g, bs[49], bs[1949], len(rs)


def med(xs):
    return statistics.median(xs) if xs else float("nan")


def compare(data, L, x, y, m):
    """D-0320: arm x against arm y in mode m over the instances L."""
    g = lo = w = l = t = 0
    tr = []
    for i in L:
        a, b = data[(i, y, m)], data[(i, x, m)]
        ca, cb = ac.complete(a), ac.complete(b)
        g += cb and not ca; lo += ca and not cb
        if ca and cb and a["t"] and b["t"]:
            tr.append(max(b["t"], 0.05) / max(a["t"], 0.05))
        if ca or cb or not (ac.has_value(a) or ac.has_value(b)):
            continue
        v = ac.verdict(a, b); w += v > 0; l += v < 0; t += v == 0
    n = w + l + t
    stops = lambda arm: sum(1 for i in L if data[(i, arm, m)]["rc"] in (5, 137))
    rej = sum(1 for i in L if data[(i, x, m)]["verdict"] == "REJECTED")
    return dict(net=g - lo, g=g, lo=lo, share=(w + 0.5 * t) / n if n else 0.5, wlt=(w, l, t), ci=gm_ci(tr),
                dstops=stops(x) - stops(y), rej=rej)


def beats(c, nb, m_share, sfloor):
    """D-0320 section 3: (a) share >= 0.5 + m and net >= -nb, or (a') net > nb and share >= 0.5 - m; and (c) the
    time interval not entirely above 1, (d) stops within the floor, (e) no rejected proof."""
    ok_c = not (c["ci"] and c["ci"][1] > 1.0)
    ok_d = c["dstops"] <= sfloor
    ok_e = c["rej"] == 0
    path_a = c["share"] >= 0.5 + m_share and c["net"] >= -nb
    path_b = c["net"] > nb and c["share"] >= 0.5 - m_share
    return (path_a or path_b) and ok_c and ok_d and ok_e, dict(a=path_a, a2=path_b, c=ok_c, d=ok_d, e=ok_e)


def main(argv):
    args = [a for a in argv[1:]]
    pairs = []
    if "--pairs" in args:
        k = args.index("--pairs"); pairs = [tuple(p.split(":")) for p in args[k + 1].split(",")]
        del args[k:k + 2]
    controls = []
    if "--controls" in args:
        k = args.index("--controls"); controls = [l.strip() for l in open(args[k + 1]) if l.strip()]
        del args[k:k + 2]
    ids = [l.strip() for l in open(args[0]) if l.strip() and not l.startswith("#")]
    fam = {}
    for l in open(args[1]):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 2: fam[f[0]] = f[1]
    OUT = args[2]
    FZN = args[3] if len(args) > 3 else "/scratch/arthur/cdcl/fzn/all"
    data = {}
    for i in ids:
        sense, objname = sense_of(os.path.join(FZN, i + ".baguette.fzn"))
        for a in ARMS:
            for m in "NP":
                n = os.path.join(OUT, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    data[(i, a, m)] = load_run(n, sense, objname, m == "N")
    MA = {m: [a for a in ARMS if any((i, a, m) in data for i in ids)] for m in "NP"}
    I = {m: [i for i in ids if MA[m] and all((i, a, m) in data for a in MA[m])] for m in "NP"}
    print("arms %s, base %s, floor %s; runs done %d; instances with every arm: N %d, P %d" % (
        " ".join(ARMS), BASE, FLOOR, len(data), len(I["N"]), len(I["P"])))
    verdicts = defaultdict(list)
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        L = I[m]
        if not L or BASE not in MA[m]:
            continue
        print("\n## %s, %d instances\n" % (mode, len(L)))
        print("| arm | complete | of which verified | rejected | gained / lost vs %s | 1.5x faster / slower | time ratio where both complete | unfinished: better / worse / equal (share) | stops |" % BASE)
        print("|---|---|---|---|---|---|---|---|---|")
        res = {}
        for a in MA[m]:
            rs = [data[(i, a, m)] for i in L]
            ca = sum(1 for r in rs if ac.complete(dict(r, trust=True)))
            cv = sum(1 for r in rs if ac.complete(r))
            rej = sum(1 for r in rs if r["verdict"] == "REJECTED")
            g, lo, fast, slow, tr = [], [], 0, 0, []
            w = l = t = 0
            for i in L:
                x, y = data[(i, BASE, m)], data[(i, a, m)]
                cx, cy = ac.complete(x), ac.complete(y)
                if cy and not cx: g.append(i)
                if cx and not cy: lo.append(i)
                if cx and cy and x["t"] and y["t"]:
                    r = max(y["t"], 0.05) / max(x["t"], 0.05); tr.append(r)
                    fast += r < 1 / 1.5; slow += r > 1.5
                if cx or cy or not (ac.has_value(x) or ac.has_value(y)):
                    continue
                v = ac.verdict(x, y); w += v > 0; l += v < 0; t += v == 0
            n = w + l + t
            share = (w + 0.5 * t) / n if n else 0.5
            stops = sum(1 for r in rs if r["rc"] in (5, 137))
            ci = gm_ci(tr)
            res[a] = dict(share=share, net=len(g) - len(lo), rej=rej, g=g, lo=lo, ci=ci)
            print("| %s | %d | %s | %d | +%d / -%d | %d / %d | %s | %d / %d / %d (%.3f) | %d |" % (
                a, ca, cv if m == "P" else "-", rej, len(g), len(lo), fast, slow,
                "-" if not ci else "%.3f [%.3f, %.3f] n=%d" % ci, w, l, t, share, stops))
        print("\ngained and lost against %s (instances):" % BASE)
        for a in MA[m]:
            if a == BASE: continue
            print("  %s gained: %s" % (a, ", ".join(res[a]["g"]) or "-"))
            print("  %s lost:   %s" % (a, ", ".join(res[a]["lo"]) or "-"))
        print("\ncounters, medians over the instances with >= 50 conflicts in the arm and in %s (arm / %s):" % (BASE, BASE))
        print("| arm | n | conflicts ratio | nodes ratio | decisions per conflict | levels undone per jump beyond one | trail entries undone per conflict | propagator runs per conflict | PB rows lower / same / higher than the clause |")
        print("|---|---|---|---|---|---|---|---|---|")
        for a in MA[m]:
            cr, nr, dpc, dpcb, lpj, upc, ppc, ppcb = [], [], [], [], [], [], [], []
            pl = ps = ph = 0
            for i in L:
                x, y = data[(i, BASE, m)]["c"], data[(i, a, m)]["c"]
                pl += y.get("pb_lower", 0); ps += y.get("pb_same", 0); ph += y.get("pb_higher", 0)
                if x.get("conflicts", 0) < 50 or y.get("conflicts", 0) < 50:
                    continue
                cr.append(y["conflicts"] / x["conflicts"]); nr.append(y["nodes"] / max(1, x["nodes"]))
                dpc.append(y["decisions"] / y["conflicts"]); dpcb.append(x["decisions"] / x["conflicts"])
                lpj.append(y.get("skipped", 0) / max(1, y.get("resumes", 1)))
                upc.append(y.get("undone", 0) / y["conflicts"])
                if "props" in y and "props" in x:
                    ppc.append(y["props"] / y["conflicts"]); ppcb.append(x["props"] / x["conflicts"])
            print("| %s | %d | %.2f | %.2f | %.1f (%s %.1f) | %.1f | %.0f | %.0f (%s %.0f) | %d / %d / %d |" % (
                a, len(cr), med(cr), med(nr), med(dpc), BASE, med(dpcb), med(lpj), med(upc), med(ppc), BASE, med(ppcb), pl, ps, ph))
        print("\nthe guide's counters, summed over the instances (opt-lns, opt-walk), fraction a median over those with neighbourhoods:")
        print("| arm | neighbourhoods | improved | exhausted | out of budget | walks | literals decided again | exhausted by the walk | fraction |")
        print("|---|---|---|---|---|---|---|---|---|")
        for a in MA[m]:
            cs = [data[(i, a, m)]["c"] for i in L]
            sm = lambda k: sum(c.get(k, 0) for c in cs)
            fr = [c["fraction"] for c in cs if c.get("nbhds", 0) > 0]
            print("| %s | %d | %d | %d | %d | %d | %d | %d | %.2f |" % (
                a, sm("nbhds"), sm("nb_imp"), sm("nb_exh"), sm("nb_bud"), sm("walks"), sm("redec"), sm("ex_walk"), med(fr)))
        if pairs and FLOOR in res:
            nb = abs(res[FLOOR]["net"]); sb = res[FLOOR]["share"]; msh = abs(sb - 0.5) + 0.05
            sfl = abs(sum(1 for i in L if data[(i, FLOOR, m)]["rc"] in (5, 137)) - sum(1 for i in L if data[(i, BASE, m)]["rc"] in (5, 137)))
            print("\nD-0320 rule (%s): noise from %s against %s: |net| %d, share %.3f, margin m %.3f (threshold %.3f), stops floor %d" % (
                mode, FLOOR, BASE, nb, sb, msh, 0.5 + msh, sfl))
            print("| X against Y | net (+ / -) | share (better / worse / equal) | time ratio [95 %] | stops X - Y | rejected | (a) (a') (c) (d) (e) | X BEATS Y |")
            print("|---|---|---|---|---|---|---|---|")
            for x, y in pairs:
                if x not in MA[m] or y not in MA[m]: continue
                c = compare(data, L, x, y, m)
                ok, parts = beats(c, nb, msh, sfl)
                verdicts["%s>%s" % (x, y)].append(ok)
                print("| %s against %s | %+d (%d / %d) | %.3f (%d / %d / %d) | %s | %+d | %d | %s | %s |" % (
                    x, y, c["net"], c["g"], c["lo"], c["share"], *c["wlt"],
                    "-" if not c["ci"] else "%.3f [%.3f, %.3f] n=%d" % c["ci"], c["dstops"], c["rej"],
                    " ".join("%s=%s" % (k, "y" if v else "n") for k, v in parts.items()), "YES" if ok else "no"))
        if FLOOR in res:
            floor = abs(res[FLOOR]["net"]); fsh = res[FLOOR]["share"]
            thr = min(fsh, 1 - fsh)
            print("\nthe rule: floor |net(%s)| = %d, share threshold %.3f" % (FLOOR, floor, thr))
            for a in [c for c in CANDS if c in res]:
                ci = res[a]["ci"]
                lost_ctl = [i for i in controls if i in L and ac.complete(data[(i, BASE, m)])
                            and ac.complete(data[(i, FLOOR, m)]) and not ac.complete(data[(i, a, m)])]
                ok = dict(i=res[a]["net"] >= -floor, ii=not (ci and ci[1] > 1.0), iii=res[a]["share"] >= thr,
                          iv=not lost_ctl, v=res[a]["rej"] == 0)
                verdicts[a].append(all(ok.values()))
                print("%s: (i) net %+d %s, (ii) time %s, (iii) share %.3f %s, (iv) controls lost %s, (v) rejected %d %s" % (
                    a, res[a]["net"], "ok" if ok["i"] else "FAIL", "ok" if ok["ii"] else "WORSE",
                    res[a]["share"], "ok" if ok["iii"] else "FAIL", ",".join(lost_ctl) or "none",
                    res[a]["rej"], "ok" if ok["v"] else "FAIL"))
        print("\nby family (%s): families where the arm is better / worse than %s" % (mode, BASE))
        for a in MA[m]:
            if a == BASE: continue
            fw = defaultdict(lambda: [0, 0])
            for i in L:
                v = ac.verdict(data[(i, BASE, m)], data[(i, a, m)])
                if v > 0: fw[fam.get(i, "?")][0] += 1
                if v < 0: fw[fam.get(i, "?")][1] += 1
            nb = sum(1 for f, (p, q) in fw.items() if p > q); nw = sum(1 for f, (p, q) in fw.items() if q > p)
            print("  %s: %d families better, %d worse" % (a, nb, nw))
    print("")
    for k, v in verdicts.items():
        if ">" in k and len(v) == 2:
            print("D-0320: %s BEATS %s IN BOTH MODES: %s" % (k.split(">")[0], k.split(">")[1], "YES" if all(v) else "NO"))
    for a in CANDS:
        if len(verdicts.get(a, [])) == 2:
            print("%s: PASSES THE RULE IN BOTH MODES: %s" % (a, "YES" if all(verdicts[a]) else "NO"))


if __name__ == "__main__":
    main(sys.argv)
