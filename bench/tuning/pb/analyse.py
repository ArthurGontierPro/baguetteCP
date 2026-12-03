#!/usr/bin/env python3
"""M19-config-T18 (D-0315): the tables of the verdict campaigns. This is D-0309's bench/tuning/fixed/analyse.py
(the same measures and the same rule as D-0307, so that the records compare), with two changes: arms_compare.py
is also looked for beside this file (the copy under /cluster/arthur/baguette-results/pb/tools, for a node that
does not see the worktree), and the arms have no fixed names.

    ARMS="off offb both vars pval" CANDS="both" analyse.py IDS.lst HELDOUT.lst OUT_DIR [FZN_DIR]

Arms are named NAME, runs OUT_DIR/<id>.<NAME><N|P> (N --no-proof, P with proof), as job.sh writes them. BASE
(default off) is the arm compared against, FLOOR (default offb) the same setting run again, the noise floor.
The rule, fixed before the runs (D-0307 section 3, copied). For X in CANDS against BASE, in EACH mode:
  (a) best-objective share on the instances neither completes (ties a half) at least FLOOR's share + 0.05;
  (b) net complete answers (VERIFIED with proof) at least -|net(FLOOR)|;
  (c) solve time where both complete: geometric-mean ratio X/BASE with a 95 % bootstrap interval (2 000
      resamples); WORSE iff the interval lies entirely above 1;
  (d) resource stops (exit 5, rc 137): WORSE iff X's count exceeds BASE's by more than |FLOOR - BASE|;
  (e) 0 REJECTED proofs.
X is a CANDIDATE DEFAULT iff (a), (b), (e) hold and (c), (d) are not WORSE, in both modes. An arm run in one
mode only is reported in that mode and gets no verdict."""
import os, re, sys, math, statistics
from collections import defaultdict
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "../../../tools/compare"))
sys.path.insert(0, here)
import arms_compare as ac

OUT = sys.argv[3]
FZN = sys.argv[4] if len(sys.argv) > 4 else "/scratch/arthur/compare2/fzn"
ARMS = os.environ.get("ARMS", "off offb both").split()
BASE = os.environ.get("BASE", "off")
FLOOR = os.environ.get("FLOOR", "offb")
CANDS = os.environ.get("CANDS", "both").split()
NAMES = {a: a for a in ARMS}
NAMES.update({"offb": "off-b"})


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
    rd = lambda ext: open(n + ext, errors="replace").read() if os.path.exists(n + ext) else ""
    rc = int(rd(".exit").strip() or 1)
    out = rd(".stdout"); err = rd(".stderr")
    lines = [l.strip() for l in out.splitlines()]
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
    t = re.search(r"TIME (\S+) (\S+)", rd(".time"))
    wall = float(t.group(1)) if t else None
    v = rd(".veripb")
    if not v: ver = "-"
    elif "s VERIFIED" in v: ver = "VERIFIED"
    elif "Checking error" in v or "Verification error" in v: ver = "REJECTED"
    elif "exit 124" in v: ver = "TIMEOUT-CHECK"
    elif "exit 137" in v or "memory" in v.lower(): ver = "OOM-CHECK"
    else: ver = "CHECK-ERROR"
    size = 0
    for ext in (".pbpsize", ".opbsize"):
        s = rd(ext).strip()
        if s.isdigit(): size += int(s)
    vt = re.search(r"VTIME (\S+) (\S+)", rd(".vtime"))
    return dict(status=st, obj=objective, t=wall, verdict=ver, trust=trust, rc=rc, bytes=size,
                vtime=float(vt.group(1)) if vt else None, vrss=int(vt.group(2)) if vt else None)


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def first_sol(n):
    s = rd(n + ".sols").split()
    return float(s[1]) if len(s) >= 2 else None


def gm_ci(rs, seed=307):
    """geometric mean and its 95 % bootstrap interval (2 000 resamples), D-0301's method"""
    import random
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


def pair(L, data, m, x_arm, y_arm):
    """share of y against x on the instances neither completes (ties a half), net complete y - x"""
    w = l = t = 0; g = lo = 0
    for i in L:
        x, y = data[(i, x_arm, m)], data[(i, y_arm, m)]
        g += ac.complete(y) and not ac.complete(x); lo += ac.complete(x) and not ac.complete(y)
        if ac.complete(x) or ac.complete(y) or not (ac.has_value(x) or ac.has_value(y)):
            continue
        v = ac.verdict(x, y); w += v > 0; l += v < 0; t += v == 0
    n = w + l + t
    return ((w + 0.5 * t) / n if n else 0.5), g - lo, (w, l, t)


def gm(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def main(argv):
    ids = [l.strip() for l in open(argv[1]) if l.strip() and not l.startswith("#")]
    fam = {}
    for l in open(argv[2]):
        if l.strip() and not l.startswith("#"):
            f = l.rstrip("\n").split("\t")
            fam[f[0]] = f[1]
    data, fs, gb = {}, {}, 0
    for i in ids:
        sense, objname = sense_of(os.path.join(FZN, i + ".baguette.fzn"))
        for a in ARMS:
            for m in "NP":
                n = os.path.join(OUT, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    data[(i, a, m)] = load_run(n, sense, objname, m == "N")
                    fs[(i, a, m)] = first_sol(n)
    MA = {m: [a for a in ARMS if any((i, a, m) in data for i in ids)] for m in "NP"}
    I = {m: [i for i in ids if MA[m] and all((i, a, m) in data for a in MA[m])] for m in "NP"}
    print("arms %s, base %s, floor %s; runs done %d of %d; instances with every arm: N %d, P %d" % (" ".join(ARMS), BASE, FLOOR, len(data), sum(len(MA[m]) for m in "NP") * len(ids), len(I["N"]), len(I["P"])))
    print("proof bytes written (.pbp + .opb): %.3f TB" % (sum(r["bytes"] for r in data.values()) / 1e12))
    verdicts = {}
    for m, mode in (("N", "--no-proof"), ("P", "with proof")):
        L = I[m]
        if not L:
            continue
        ARMS_M = MA[m]
        print("\n## %s (%d instances)\n" % (mode, len(L)))
        print("| arm | complete | verified | rejected | has a solution | best-objective share vs off (n, w/l/t) | complete +/- vs off | net | first solution: has / median s / gm ratio vs off |")
        print("|---|---|---|---|---|---|---|---|---|")
        res = {}
        for a in ARMS_M:
            rs = [data[(i, a, m)] for i in L]
            ca = sum(1 for r in rs if ac.complete(dict(r, trust=True)))
            cv = sum(1 for r in rs if ac.complete(r))
            rej = sum(1 for r in rs if r["verdict"] == "REJECTED")
            sol = sum(1 for r in rs if ac.has_value(r) or ac.complete(r))
            w = l = t = 0
            g, lo = [], []
            for i in L:
                x, y = data[(i, BASE, m)], data[(i, a, m)]
                if ac.complete(y) and not ac.complete(x): g.append(i)
                if ac.complete(x) and not ac.complete(y): lo.append(i)
                if ac.complete(x) or ac.complete(y) or not (ac.has_value(x) or ac.has_value(y)):
                    continue
                v = ac.verdict(x, y); w += v > 0; l += v < 0; t += v == 0
            n = w + l + t
            share = (w + 0.5 * t) / n if n else 0.5
            fsl = [fs[(i, a, m)] for i in L if fs[(i, a, m)] is not None]
            rat = [max(fs[(i, a, m)], 0.05) / max(fs[(i, BASE, m)], 0.05) for i in L
                   if fs[(i, a, m)] is not None and fs[(i, BASE, m)] is not None]
            res[a] = dict(share=share, net=len(g) - len(lo), rej=rej, g=g, lo=lo)
            print("| %s | %d | %s | %d | %d | %.3f (%d, %d/%d/%d) | +%d/-%d | %+d | %d / %.2f / %.3f |" % (
                NAMES[a], ca, cv if m == "P" else "-", rej, sol, share, n, w, l, t, len(g), len(lo), len(g) - len(lo),
                len(fsl), statistics.median(fsl) if fsl else float("nan"), gm(rat)))
        stops = {a: sum(1 for i in L if data[(i, a, m)]["rc"] in (5, 137)) for a in ARMS_M}
        times = {}
        for a in ARMS_M:
            tr = [max(data[(i, a, m)]["t"], 0.05) / max(data[(i, BASE, m)]["t"], 0.05) for i in L
                  if ac.complete(data[(i, a, m)]) and ac.complete(data[(i, BASE, m)])
                  and data[(i, a, m)]["t"] and data[(i, BASE, m)]["t"]]
            times[a] = gm_ci(tr)
        print("\nsolve time where both complete (ratio arm/%s, 95 %% bootstrap) and resource stops (exit 5 + rc 137):" % BASE)
        for a in ARMS_M:
            c = times[a]
            print("  %s: time %s; stops %d" % (NAMES[a], "-" if not c else "%.3f [%.3f, %.3f] n=%d" % c, stops[a]))
        floor = abs(res[FLOOR]["net"])
        fsh = res[FLOOR]["share"]
        print("\nfloor |net(%s)| = %d; %s's share %.3f; threshold share %.3f" % (FLOOR, floor, FLOOR, res[FLOOR]["share"], fsh + 0.05))
        for a in [c for c in CANDS if c in ARMS_M]:
            c = times[a]
            tw = bool(c) and c[1] > 1.0
            sw = stops[a] - stops[BASE] > abs(stops[FLOOR] - stops[BASE])
            ok = (res[a]["share"] >= fsh + 0.05, res[a]["net"] >= -floor, res[a]["rej"] == 0, not tw, not sw)
            verdicts.setdefault(a, []).append(all(ok))
            print("%s: (a) share %s, (b) net %s, (e) rejected %s, (c) time %s, (d) stops %s; gained %s; lost %s" % (
                a, "PASS" if ok[0] else "FAIL", "PASS" if ok[1] else "FAIL", "PASS" if ok[2] else "FAIL",
                "WORSE" if tw else "ok", "WORSE" if sw else "ok",
                ",".join(res[a]["g"][:8]) or "-", ",".join(res[a]["lo"][:8]) or "-"))
        for hh in os.environ.get("HEAD", "").split():
            y, x = hh.split(":")
            sh, net, (w, l, t) = pair(L, data, m, x, y)
            thr = 0.55 + abs(fsh - 0.5)
            ok = sh >= thr and net >= -floor
            verdicts.setdefault(hh, []).append(ok)
            print("%s against %s head to head: share %.3f (w/l/t %d/%d/%d, threshold %.3f), net complete %+d (floor %d): %s"
                  % (y, x, sh, w, l, t, thr, net, floor, "BEATS" if ok else "does not beat"))
        print("\nBy family (%s): wins/losses on the best objective or completeness against off, families with any" % mode)
        for a in [x for x in ARMS_M if x != BASE]:
            fw = defaultdict(lambda: [0, 0])
            for i in L:
                v = ac.verdict(data[(i, BASE, m)], data[(i, a, m)])
                if v > 0: fw[fam.get(i, "?")][0] += 1
                if v < 0: fw[fam.get(i, "?")][1] += 1
            top = sorted(fw.items(), key=lambda kv: -(kv[1][0] - kv[1][1]))
            print("  %s best: %s" % (NAMES[a], "; ".join("%s +%d/-%d" % (f, w, l) for f, (w, l) in top[:8])))
            print("  %s worst: %s" % (NAMES[a], "; ".join("%s +%d/-%d" % (f, w, l) for f, (w, l) in top[::-1][:8])))
    print("")
    for hh in os.environ.get("HEAD", "").split():
        if len(verdicts.get(hh, [])) == 2:
            print("%s: BEATS in both modes %s" % (hh, "YES" if all(verdicts[hh]) else "NO"))
    for a in CANDS:
        if len(verdicts.get(a, [])) == 2:
            print("%s: CANDIDATE DEFAULT %s" % (a, "YES" if all(verdicts[a]) else "NO"))


if __name__ == "__main__":
    main(sys.argv)
