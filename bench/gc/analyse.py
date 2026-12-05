#!/usr/bin/env python3
"""M21-memory-T5 (D-0326): the tables and the verdicts of the runtime-parameter campaigns (README.md has the rules).

    ARMS="def defb o40 ..." CANDS="o40 ..." [RULE=sweep|heldout] analyse.py OUT_DIR FZN_DIR LIST:GROUP [LIST:GROUP ...]

Runs are OUT_DIR/<id>.<arm><N|P> as job.sh writes them (N --no-proof, P with proof). A LIST is a file of ids (first
field, `#` lines skipped) and GROUP its label in the tables (`memory`, `ordinary`, `heldout`). BASE (default def) is
the arm compared against, FLOOR (default defb) the same setting run again. Every complete answer is the solver's own
claim (no veripb in these campaigns: the proof's bytes are compared instead, see the md5 section)."""
import math, os, random, re, sys
from collections import defaultdict

OUT, FZN = sys.argv[1], sys.argv[2]
LISTS = [a.rsplit(":", 1) for a in sys.argv[3:]]
ARMS = os.environ.get("ARMS", "def defb").split()
BASE = os.environ.get("BASE", "def")
FLOOR = os.environ.get("FLOOR", "defb")
CANDS = os.environ.get("CANDS", "").split()
RULE = os.environ.get("RULE", "sweep")
MEMSTOP = re.compile(r"heap budget is exhausted|more resident than at its start|encoding needs at least|"
                     r"Fatal error.*(allocation failure|[Oo]ut of memory)|Out_of_memory")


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


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def load(n, sense, objname):
    rc = int(rd(n + ".exit").strip() or 1)
    out, err = rd(n + ".stdout"), rd(n + ".stderr")
    lines = [l.strip() for l in out.splitlines()]
    nsols = sum(1 for l in lines if l == "----------")
    unsat = "=====UNSATISFIABLE=====" in lines; done = "==========" in lines
    obj = None
    if objname != "-":
        pat = re.compile(r"^" + re.escape(objname) + r"\s*=\s*(-?\d+)\s*;")
        for l in lines:
            m = pat.match(l)
            if m: obj = int(m.group(1))
    if rc in (124, 137): st = "TIMEOUT"
    elif rc == 0:
        if unsat and nsols: st = "ERROR"
        elif unsat: st = "UNSAT"
        elif sense in ("min", "max"): st = "OPT" if (done and nsols) else ("SAT" if nsols else "UNKNOWN")
        else: st = "SAT" if nsols else "UNKNOWN"
    elif rc in (2, 3, 5): st = "REFUSED"
    else: st = "ERROR"
    complete = st in ("OPT", "UNSAT") or (st == "SAT" and sense == "-")
    memstop = bool(MEMSTOP.search(err)) or rc == 137
    # /usr/bin/time writes "Command exited with non-zero status N" before its line on a non-zero exit
    t = next((l.split() for l in rd(n + ".time").splitlines() if l.startswith("TIME ")), [])
    wall = float(t[1]) if len(t) >= 5 else None
    cpu = float(t[2]) + float(t[3]) if len(t) >= 5 else None
    rss = int(t[4]) if len(t) >= 5 else None
    m = re.search(r"^stats: nodes\s+(\d+)", err, re.M) or re.search(r"^limit: .*?\bnodes=(\d+)", err, re.M)
    nodes = int(m.group(1)) if m else None
    m = re.search(r"^([0-9]+),,instructions", rd(n + ".perf"), re.M)
    ins = int(m.group(1)) if m else None
    m = re.search(r"^top_heap_words: (\d+)", err, re.M)
    top = int(m.group(1)) if m else None
    m = re.search(r"^major_collections: (\d+)", err, re.M)
    majors = int(m.group(1)) if m else None
    limit = (not complete) and (not memstop) and rc == 0 and "limit: reached time-limit" in err
    return dict(st=st, rc=rc, complete=complete, memstop=memstop, limit=limit, obj=obj, sense=sense, wall=wall,
                cpu=cpu, rss=rss, nodes=nodes, ins=ins, top=top, majors=majors, md5=rd(n + ".pbpmd5").strip(),
                bytes=sum(int(rd(n + e).strip() or 0) for e in (".pbpsize", ".opbsize")))


def gm_ci(rs, seed=326):
    """geometric mean and its 95 % bootstrap interval (2 000 resamples), D-0301's method"""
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


def fmt(c):
    return "-" if not c else "%.3f [%.3f, %.3f] n=%d" % c


def better(x, y):
    """+1 if y's incumbent is better than x's, -1 worse, 0 tied (neither complete)"""
    if (x["obj"] is None) != (y["obj"] is None):
        return 1 if y["obj"] is not None else -1
    if x["obj"] is None or x["obj"] == y["obj"]:
        return 0
    return 1 if (y["obj"] < x["obj"]) == (x["sense"] == "min") else -1


def main():
    ids, group = [], {}
    for path, g in LISTS:
        for l in open(path):
            if l.strip() and not l.startswith("#"):
                i = l.split("\t")[0].strip()
                if i not in group:
                    ids.append(i); group[i] = g
    groups = sorted(set(group.values()))
    data = {}
    for i in ids:
        sense, objname = sense_of(os.path.join(FZN, i + ".baguette.fzn"))
        for a in ARMS:
            for m in "NP":
                n = os.path.join(OUT, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    data[(i, a, m)] = load(n, sense, objname)
    I = {m: [i for i in ids if all((i, a, m) in data for a in ARMS)] for m in "NP"}
    print("arms %s, base %s, floor %s, rule %s; runs done %d of %d; instances with every arm: N %d, P %d" % (
        " ".join(ARMS), BASE, FLOOR, RULE, len(data), 2 * len(ARMS) * len(ids), len(I["N"]), len(I["P"])))
    print("proof bytes written (.pbp + .opb): %.3f TB" % (sum(r["bytes"] for r in data.values()) / 1e12))
    res = defaultdict(dict)
    for m, mode in (("N", "--no-proof"), ("P", "with proof")):
        L = I[m]
        if not L:
            continue
        print("\n## %s (%d instances: %s)\n" % (mode, len(L), ", ".join(
            "%s %d" % (g, sum(1 for i in L if group[i] == g)) for g in groups)))
        print("| arm | complete | memory stops | other refusals | at the limit | peak RSS gm ratio (%s) | max peak RSS GiB | "
              "time where both complete | nodes at the limit, def/arm | instructions per node | gained | lost | "
              "incumbent w/l/t |" % ", ".join(groups))
        print("|---" * 13 + "|")
        for a in ARMS:
            R = {i: data[(i, a, m)] for i in L}
            B = {i: data[(i, BASE, m)] for i in L}
            comp = sum(r["complete"] for r in R.values())
            ms = sum(r["memstop"] for r in R.values())
            ref = sum(1 for r in R.values() if r["st"] in ("REFUSED", "ERROR") and not r["memstop"])
            lim = sum(r["limit"] for r in R.values())
            rss = {g: gm_ci([R[i]["rss"] / B[i]["rss"] for i in L if group[i] == g and R[i]["rss"] and B[i]["rss"]])
                   for g in groups}
            mx = max((r["rss"] or 0) for r in R.values()) / 1048576
            t1 = gm_ci([R[i]["wall"] / B[i]["wall"] for i in L if R[i]["complete"] and B[i]["complete"]
                        and B[i]["wall"] and B[i]["wall"] >= 1.0 and R[i]["wall"]])
            t2 = gm_ci([B[i]["nodes"] / R[i]["nodes"] for i in L if R[i]["limit"] and B[i]["limit"]
                        and B[i]["nodes"] and R[i]["nodes"] and B[i]["nodes"] >= 10])
            ipn = gm_ci([(R[i]["ins"] / R[i]["nodes"]) / (B[i]["ins"] / B[i]["nodes"]) for i in L
                         if R[i]["ins"] and B[i]["ins"] and R[i]["nodes"] and B[i]["nodes"] and B[i]["nodes"] >= 10])
            gained = [i for i in L if R[i]["complete"] and not B[i]["complete"]]
            lost = [i for i in L if B[i]["complete"] and not R[i]["complete"]]
            w = l = t = 0
            for i in L:
                if R[i]["complete"] or B[i]["complete"]:
                    continue
                v = better(B[i], R[i]); w += v > 0; l += v < 0; t += v == 0
            res[a][m] = dict(comp=comp, ms=ms, t1=t1, t2=t2, rss=rss, gained=gained, lost=lost, w=w, l=l, t=t,
                             stops=ms + sum(1 for r in R.values() if r["rc"] == 5 and not r["memstop"]))
            print("| %s | %d | %d | %d | %d | %s | %.1f | %s | %s | %s | %d | %d | %d/%d/%d |" % (
                a, comp, ms, ref, lim, ", ".join("%.3f" % rss[g][0] if rss[g] else "-" for g in groups), mx,
                fmt(t1), fmt(t2), "%.3f" % ipn[0] if ipn else "-", len(gained), len(lost), w, l, t))
        for a in ARMS:
            r = res[a][m]
            if r["gained"] or r["lost"]:
                print("  %s: gained %s; lost %s" % (a, ",".join(r["gained"]) or "-", ",".join(r["lost"]) or "-"))
        print("  memory stops per group: " + "; ".join("%s %s" % (a, " ".join(
            "%s=%d" % (g, sum(1 for i in L if group[i] == g and data[(i, a, m)]["memstop"])) for g in groups))
            for a in ARMS))
    # the proof's bytes: every instance whose proof md5 was taken (complete answers) in two arms or more
    eq = df = 0
    for i in I["P"]:
        s = {data[(i, a, "P")]["md5"] for a in ARMS if data[(i, a, "P")]["md5"]}
        n = sum(1 for a in ARMS if data[(i, a, "P")]["md5"])
        if n >= 2:
            if len(s) == 1: eq += 1
            else:
                df += 1
                print("PROOF BYTES DIFFER: %s %s" % (i, " ".join("%s=%s" % (a, data[(i, a, "P")]["md5"][:8])
                                                             for a in ARMS if data[(i, a, "P")]["md5"])))
    print("\nproof md5 (.pbp, .opb) over the arms that completed, with proof: %d instances equal, %d differ" % (eq, df))
    if RULE == "sweep":
        sweep_rule(res)
    else:
        heldout_rule(res)


def sweep_rule(res):
    print("\n## the sweep's rule (README.md), each candidate against %s\n" % BASE)
    for a in CANDS:
        if not all(m in res[a] for m in "NP"):
            print("%s: not run in both modes, no verdict" % a); continue
        ok = True; why = []
        msx = {m: res[a][m]["ms"] for m in "NP"}; msb = {m: res[BASE][m]["ms"] for m in "NP"}
        cm = all(msx[m] <= msb[m] for m in "NP") and sum(msx.values()) < sum(msb.values())
        why.append("(m) memory stops %d+%d against %d+%d %s" % (msx["N"], msx["P"], msb["N"], msb["P"], "PASS" if cm else "FAIL"))
        ok &= cm
        for m in "NP":
            t1, t2 = res[a][m]["t1"], res[a][m]["t2"]
            c1 = t1 is None or t1[0] <= 1.03
            c2 = t2 is None or t2[0] <= 1.03
            floor_lost = set(res[FLOOR][m]["lost"]) | set(res[FLOOR][m]["gained"])
            lost = [i for i in res[a][m]["lost"] if i not in floor_lost]
            cc = not lost
            why.append("%s: (t1) %s %s, (t2) %s %s, (c) lost %s %s" % (
                m, "%.3f" % t1[0] if t1 else "-", "PASS" if c1 else "FAIL", "%.3f" % t2[0] if t2 else "-",
                "PASS" if c2 else "FAIL", ",".join(lost) or "none", "PASS" if cc else "FAIL"))
            ok &= c1 and c2 and cc
        rssm = [res[a][m]["rss"].get("memory") for m in "NP"]
        print("%s: %s; %s; peak RSS gm on the memory set N %s P %s" % (
            a, "PASSES" if ok else "fails", "; ".join(why), *("%.3f" % r[0] if r else "-" for r in rssm)))


def heldout_rule(res):
    print("\n## the held-out rule (README.md), each candidate against %s\n" % BASE)
    for a in CANDS:
        ok = True; why = []
        for m in "NP":
            if m not in res[a]:
                ok = False; why.append("%s: not run" % m); continue
            net = len(res[a][m]["gained"]) - len(res[a][m]["lost"])
            t1 = res[a][m]["t1"]
            h1 = net >= -1
            h2 = not (t1 and t1[1] > 1.03)
            h3 = res[a][m]["stops"] <= res[BASE][m]["stops"]
            why.append("%s: (H1) net %+d %s, (H2) time %s %s, (H3) stops %d against %d %s" % (
                m, net, "PASS" if h1 else "FAIL", fmt(t1), "PASS" if h2 else "FAIL", res[a][m]["stops"],
                res[BASE][m]["stops"], "PASS" if h3 else "FAIL"))
            ok &= h1 and h2 and h3
        print("%s: %s; %s" % (a, "CONFIRMED" if ok else "NOT CONFIRMED", "; ".join(why)))


if __name__ == "__main__":
    main()
