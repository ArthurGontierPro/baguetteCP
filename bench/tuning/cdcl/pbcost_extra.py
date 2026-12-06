#!/usr/bin/env python3
"""D-0338 section 3 (agent-pbcost): beside analyse.py, for the campaign `pbcost` (arms L, Lb, P; modes N, P).
  1. the codes instances run by run: complete (N) or verified (P), time;
  2. the rule's points (ii) and (iii) recomputed from the runs: complete / verified counts, net against L;
  3. P's learned rows that say more than a clause (the `pb-rows:` line), in total and the distribution of the share;
  4. instructions a conflict of P and Lb against L (job.sh's .perf and the cdcl-stats conflicts), geometric mean
     over the instances with 50 conflicts or more in both arms.
    FZN_DIR=... pbcost_extra.py ALL.ids CODES.ids OUT_DIR"""
import os, re, sys, math
ids = [l.strip() for l in open(sys.argv[1]) if l.strip()]
codes = [l.strip() for l in open(sys.argv[2]) if l.strip()]
out = sys.argv[3]
def rd(p):
    try: return open(p, errors="replace").read()
    except OSError: return ""
FZN = os.environ.get("FZN_DIR", "")
_sat = {}
def satisfaction(i):
    """the solve item is at the end of the file: a satisfaction model when it says `satisfy`"""
    if i not in _sat:
        try:
            with open(os.path.join(FZN, i + ".baguette.fzn"), "rb") as fh:
                fh.seek(0, 2); n = fh.tell(); fh.seek(max(0, n - 65536))
                _sat[i] = re.search(rb"solve\s[^;]*satisfy", fh.read()) is not None
        except OSError:
            _sat[i] = False
    return _sat[i]
def complete(i, a, m):
    """job.sh's test: `==========` or `=====UNSATISFIABLE=====`, or a solution of a satisfaction model; with
    proof, the checker VERIFIED it"""
    o = os.path.join(out, "%s.%s%s" % (i, a, m))
    s = rd(o + ".stdout")
    done = bool(re.search(r"^(==========|=====UNSATISFIABLE=====)$", s, re.M)) or (
        satisfaction(i) and bool(re.search(r"^----------$", s, re.M)))
    if m == "P" and done:
        v = rd(o + ".veripb")
        return "VERIFIED" in v and "exit 0" in v
    return done
def rejected(i, a, m):
    v = rd(os.path.join(out, "%s.%s%s.veripb" % (i, a, m)))
    return bool(re.search(r"Checking error|Verification error", v))
def tm(i, a, m):
    t = re.search(r"TIME ([\d.]+)", rd(os.path.join(out, "%s.%s%s.time" % (i, a, m))))
    return float(t.group(1)) if t else None
print("1. the codes (and costas 14): complete without proof (N), verified with proof (P), wall time")
for i in codes + ["2011_costas-array_14"]:
    row = []
    for m in "NP":
        for a in ["L", "Lb", "P"]:
            row.append("%s%s %s %s" % (a, m, "yes" if complete(i, a, m) else "no ", "%.0f" % tm(i, a, m) if tm(i, a, m) else "-"))
    print("  %-26s %s" % (i, " | ".join(row)))
print("\n2. complete answers (verified with proof); this script's own reading, analyse.py's is authoritative")
for m in "NP":
    c = {a: set(i for i in ids if complete(i, a, m)) for a in ["L", "Lb", "P"]}
    net = {a: len(c[a] - c["L"]) - len(c["L"] - c[a]) for a in ["Lb", "P"]}
    lost_codes = [i for i in codes if i in c["L"] and i not in c["P"]]
    rej = [(i, a) for i in ids for a in ["L", "Lb", "P"] if m == "P" and rejected(i, a, m)]
    print("  mode %s: L %d, Lb %d (net %+d), P %d (net %+d, +%d -%d); floor -%d; codes lost by P: %s; rejected: %s" % (
        m, len(c["L"]), len(c["Lb"]), net["Lb"], len(c["P"]), net["P"], len(c["P"] - c["L"]), len(c["L"] - c["P"]),
        abs(net["Lb"]), lost_codes or "none", rej or "none"))
    print("    P gained: %s" % sorted(c["P"] - c["L"]))
    print("    P lost:   %s" % sorted(c["L"] - c["P"]))
print("\n3. P's learned rows that say more than a clause (a coefficient below the degree)")
for m in "NP":
    tl = tr = 0; shares = []
    for i in ids:
        s = rd(os.path.join(out, "%s.P%s.stderr" % (i, m)))
        g = re.search(r"^pb-rows: learned=(\d+) richer=(\d+)", s, re.M)
        if g:
            l, r = int(g.group(1)), int(g.group(2)); tl += l; tr += r
            if l >= 50: shares.append(r / l)
    shares.sort()
    q = lambda p: shares[int(p * (len(shares) - 1))] if shares else float("nan")
    print("  mode %s: %d rows learned, %d say more than a clause (%.1f %%); over the %d instances with 50 rows or more, "
          "the share per instance: min %.2f, quartiles %.2f %.2f %.2f, max %.2f, %d instances at 0" % (
          m, tl, tr, 100.0 * tr / max(tl, 1), len(shares), q(0), q(.25), q(.5), q(.75), q(1),
          sum(1 for x in shares if x == 0)))
print("\n4. instructions a conflict against L (geometric mean, instances with 50 conflicts or more in both arms)")
def ipc(i, a, m):
    o = os.path.join(out, "%s.%s%s" % (i, a, m))
    pm = re.search(r"^(\d+),,instructions", rd(o + ".perf"), re.M)
    cm = re.search(r"conflicts=(\d+)", rd(o + ".counters"))
    if not pm or not cm or int(cm.group(1)) < 50: return None
    return int(pm.group(1)) / int(cm.group(1))
for m in "NP":
    for a in ["Lb", "P"]:
        rs = []
        for i in ids:
            x, y = ipc(i, a, m), ipc(i, "L", m)
            if x and y: rs.append(x / y)
        if rs:
            g = math.exp(sum(math.log(r) for r in rs) / len(rs))
            print("  mode %s %s/L: %.3f over %d instances, below 0.67: %d, above 1.5: %d" % (
                m, a, g, len(rs), sum(1 for r in rs if r < 0.67), sum(1 for r in rs if r > 1.5)))
print("\n5. where L and P both complete: the conflicts P needed against L's, and the time (geometric means, instances")
print("   with 20 conflicts or more in both), and the instances where P needed fewer conflicts")
def conflicts(i, a, m):
    g = re.search(r"conflicts=(\d+)", rd(os.path.join(out, "%s.%s%s.counters" % (i, a, m))))
    return int(g.group(1)) if g else None
for m in "NP":
    rows = []
    for i in ids:
        if complete(i, "L", m) and complete(i, "P", m):
            cp, cl, tp, tl = conflicts(i, "P", m), conflicts(i, "L", m), tm(i, "P", m), tm(i, "L", m)
            if cp and cl and cp >= 20 and cl >= 20 and tp and tl:
                rows.append((cp / cl, tp / max(tl, 0.01), i))
    if rows:
        gc = math.exp(sum(math.log(r[0]) for r in rows) / len(rows))
        gt = math.exp(sum(math.log(r[1]) for r in rows) / len(rows))
        print("  mode %s: n=%d, conflicts P/L %.2f, time P/L %.2f; P fewer conflicts on %d, fewer than half on %d" % (
            m, len(rows), gc, gt, sum(1 for r in rows if r[0] < 1), sum(1 for r in rows if r[0] < 0.5)))
