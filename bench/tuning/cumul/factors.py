#!/usr/bin/env python3
"""M25-gap-T3 (agent-cumul): the factor table of a campaign, in plain words, each arm against a base arm.

    factors.py OUT_DIR IDS.lst FZN_DIR MODE BASE ARM [ARM ...]  > table.txt

Runs are OUT_DIR/<id>.<ARM><MODE> as job.sh writes them (MODE N without proof, P with proof). Over the
instances every named arm has run, per arm against BASE:
  - finished: complete answers (OPT, UNSAT, SAT on a satisfaction model; with proof, VERIFIED only), and how
    many the arm finishes that BASE does not, and the reverse;
  - on the instances where neither finishes and one has a solution: the arm's final solution better, worse,
    the same as BASE's;
  - where both finish: the geometric mean of the arm's time over BASE's, with its 95 % bootstrap interval;
  - resource stops (exit 5, rc 137) and proofs REJECTED;
  - the counters, summed over the instances: nodes and conflicts per second of run, PB analyses and the rows
    they learned, runs of learned-row propagators (`diag: classes`), and, under the energy rules, their
    inferences (`diag: cumulative-energy`).
Then one line per instance where the arm and BASE differ in finishing or in the final solution."""
import math, os, random, re, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "../../../tools/compare"))
import arms_compare as ac

out, lst, fzn, mode, base = sys.argv[1:6]
arms = sys.argv[6:]
ids = [l.split("\t")[0].strip() for l in open(lst) if l.strip() and not l.startswith("#")]


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def sense_of(path):
    with open(path, "rb") as fh:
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


def diag(se, tag):
    m = re.search(r"^diag: %s (.*)$" % re.escape(tag), se, re.M)
    return {k: float(v) for k, v in re.findall(r"(\w+)=([0-9.]+)", m.group(1))} if m else {}


def load(n, sense, objname, trust):
    so, se = rd(n + ".stdout"), rd(n + ".stderr")
    lines = [l.strip() for l in so.splitlines()]
    rc = int(rd(n + ".exit").strip() or 1)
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
    ver = "-" if not v else "VERIFIED" if "s VERIFIED" in v else "REJECTED" if ("Checking error" in v or "Verification error" in v) else "CHECK?"
    c = re.search(r"^stats: conflicts\s+(\d+)", se, re.M)
    nd = re.search(r"^stats: nodes\s+(\d+)", se, re.M)
    return dict(status=st, obj=objective, t=float(t.group(1)) if t else None, verdict=ver, trust=trust, rc=rc,
                conf=int(c.group(1)) if c else 0, nodes=int(nd.group(1)) if nd else 0,
                pb=diag(se, "pb"), cls=diag(se, "classes"), en=diag(se, "cumulative-energy"))


def gm_ci(rs, seed=307):
    if not rs: return None
    lg = [math.log(r) for r in rs]
    g = math.exp(sum(lg) / len(lg))
    rnd = random.Random(seed); bs = []
    for _ in range(2000):
        x = [lg[rnd.randrange(len(lg))] for _ in lg]
        bs.append(math.exp(sum(x) / len(x)))
    bs.sort()
    return g, bs[49], bs[1949], len(rs)


every = [base] + [a for a in arms if a != base]
D = {}
for i in ids:
    z = os.path.join(fzn, i + ".baguette.fzn")
    if not os.path.exists(z): continue
    sense, objname = sense_of(z)
    for a in every:
        n = os.path.join(out, "%s.%s%s" % (i, a, mode))
        if os.path.exists(n + ".done"):
            D[(i, a)] = load(n, sense, objname, mode == "N")
L = [i for i in ids if all((i, a) in D for a in every)]
print("# %s, mode %s, base %s: %d instances run in every arm (of %d listed)" % (out, mode, base, len(L), len(ids)))
print("| arm | finished | only this arm / only %s | neither finished: better / worse / same final solution | time where both finish (95 %%) | stops | rejected | nodes/s | conflicts/s | PB analyses | rows learned | learned-row runs (M) | energy inferences |" % base)
print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for a in every:
    rs = [D[(i, a)] for i in L]
    fin = sum(ac.complete(r) for r in rs)
    only = sum(ac.complete(D[(i, a)]) and not ac.complete(D[(i, base)]) for i in L)
    lost = sum(ac.complete(D[(i, base)]) and not ac.complete(D[(i, a)]) for i in L)
    b = w = s = 0
    for i in L:
        x, y = D[(i, base)], D[(i, a)]
        if ac.complete(x) or ac.complete(y) or not (ac.has_value(x) or ac.has_value(y)): continue
        v = ac.verdict(x, y); b += v > 0; w += v < 0; s += v == 0
    tr = [max(D[(i, a)]["t"], 0.05) / max(D[(i, base)]["t"], 0.05) for i in L
          if ac.complete(D[(i, a)]) and ac.complete(D[(i, base)]) and D[(i, a)]["t"] and D[(i, base)]["t"]]
    c = gm_ci(tr)
    stops = sum(r["rc"] in (5, 137) for r in rs)
    rej = sum(r["verdict"] == "REJECTED" for r in rs)
    wall = sum(r["t"] or 0 for r in rs) or 1
    pbc = sum(r["pb"].get("calls", 0) for r in rs); pbl = sum(r["pb"].get("learned", 0) for r in rs)
    lr = sum(r["cls"].get("learned_row_runs", 0) for r in rs) / 1e6
    en = sum(r["en"].get("pushes", 0) + r["en"].get("overloads", 0) for r in rs)
    print("| %s | %d | +%d / -%d | %d / %d / %d | %s | %d | %d | %.0f | %.0f | %.0f | %.0f (%.1f %%) | %.0f | %.0f |" % (
        a, fin, only, lost, b, w, s, "-" if not c else "%.3f [%.3f, %.3f] n=%d" % c, stops, rej,
        sum(r["nodes"] for r in rs) / wall, sum(r["conf"] for r in rs) / wall, pbc, pbl,
        100.0 * pbl / pbc if pbc else 0, lr, en))
print("\n## instances where an arm differs from %s (finishing, or the final solution when neither finishes)" % base)
for a in every:
    if a == base: continue
    diffs = []
    for i in L:
        x, y = D[(i, base)], D[(i, a)]
        v = ac.verdict(x, y)
        if v == 0: continue
        def show(r):
            if ac.complete(r): return "%s %.0fs" % (r["status"], r["t"] or 0)
            return "%s %s" % (r["status"], r["obj"].split(":", 1)[1] if ":" in r["obj"] else "")
        diffs.append("%s%s (%s | %s)" % ("+" if v > 0 else "-", i, show(x), show(y)))
    print("%s: %s" % (a, "; ".join(diffs) if diffs else "none"))
