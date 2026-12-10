#!/usr/bin/env python3
"""D-0343 (agent-nogoods): D-0339 section 4's rule, and what D-0343 section 3 reports beside it, for the campaign
`nogoods` (arms L, Lb, K = BAGUETTE_RETENTION=keep_all, M = BAGUETTE_MINIMISE=rec, KM = both; modes N and P).

    ARMS="L Lb K M KM" CANDS="K M KM" nogoods_rule.py IDS OUT_DIR FZN_DIR [PILOT_IDS]

The runs are read through analyse.py's own load_run and arms_compare (complete, has_value, verdict), so this script
and analyse.py count the same answers; analyse.py's verdict lines (i) to (v) are D-0328's rule and decide nothing in
D-0343. D-0339's definitions, in one mode, for X against L: net(X) = complete answers X has and L lacks minus the
converse (VERIFIED with proof); share(X) = on the optimisation instances neither completes where one has a value, the
share on which X's best objective is better, a tie a half; time(X) = geometric mean of X's time over L's where both
complete, 95 % bootstrap interval; nb = max(|net(Lb)|, 1), m = |share(Lb) - 0.5| + 0.05, stop floor =
|stops(Lb) - stops(L)|, a stop being exit 5 or 137. X BEATS L iff ((a) share >= 0.5 + m and net >= -nb, or (a') net
> nb and share >= 0.5 - m), (c) the time interval is not entirely above 1, (d) stops(X) - stops(L) <= floor, (e) no
proof of X rejected. A candidate becomes the default iff it beats L in both modes; several: larger net with proof,
then larger share with proof.

Beside, deciding nothing: exits 5 and 137 apart, the peak RSS of the runs that time out in both X and L, with proof
the checker's time where both verify, the checks that time out, the .pbp size, the evictions, the learned width; and
PILOT_IDS (D-0343 section 2's seven instances, no proof) one run per arm as a side table."""
import os, re, sys, math, statistics

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import analyse as an  # noqa: E402  (inserts tools/compare and imports arms_compare)

ac = an.ac
ARMS = os.environ.get("ARMS", "L Lb K M KM").split()
CANDS = os.environ.get("CANDS", "K M KM").split()
BASE, FLOOR = "L", "Lb"


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def num(p, pat, cast=float):
    m = re.search(pat, rd(p))
    return cast(m.group(1)) if m else None


def extras(n):
    """the per-run facts the rule does not read: peak RSS (MB), checker time (s), .pbp bytes, evictions, width"""
    e = {}
    e["rss"] = (num(n + ".time", r"TIME \S+ (\d+)", int) or 0) / 1024.0
    e["vt"] = num(n + ".vtime", r"VTIME (\S+)")
    e["vrss"] = (num(n + ".vtime", r"VTIME \S+ (\d+)", int) or 0) / 1024.0
    e["pbp"] = num(n + ".pbpsize", r"(\d+)", int)
    c = rd(n + ".counters")
    m = re.search(r"(\d+) added, (\d+) evicted", c)
    e["added"], e["evicted"] = (int(m.group(1)), int(m.group(2))) if m else (None, None)
    m = re.search(r"^stats: width\s+(\S+)", c, re.M)
    if m:
        tot = cnt = 0
        for kv in m.group(1).split(","):
            k, _, v = kv.partition(":")
            if k.isdigit() and v.isdigit():
                tot += int(k) * int(v); cnt += int(v)
        e["width"] = tot / cnt if cnt else None
    else:
        e["width"] = None
    return e


def gm(rs):
    return math.exp(sum(math.log(r) for r in rs) / len(rs)) if rs else float("nan")


def med(xs):
    return statistics.median(xs) if xs else float("nan")


def pct(xs, p):
    xs = sorted(xs)
    return xs[int(p * (len(xs) - 1))] if xs else float("nan")


def load(ids, out, fzn, modes="NP"):
    data, ext = {}, {}
    for i in ids:
        sense, objname = an.sense_of(os.path.join(fzn, i + ".baguette.fzn"))
        for a in ARMS:
            for m in modes:
                n = os.path.join(out, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    data[(i, a, m)] = an.load_run(n, sense, objname, m == "N")
                    ext[(i, a, m)] = extras(n)
    return data, ext


def rule(ids, data, ext):
    verdicts = {}
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        L = [i for i in ids if all((i, a, m) in data for a in ARMS)]
        if not L:
            continue
        res = {}
        for a in ARMS:
            g = lo = 0; tr = []; w = l = t = 0
            gl, ll = [], []
            for i in L:
                x, y = data[(i, BASE, m)], data[(i, a, m)]
                cx, cy = ac.complete(x), ac.complete(y)
                if cy and not cx: g += 1; gl.append(i)
                if cx and not cy: lo += 1; ll.append(i)
                if cx and cy and x["t"] and y["t"]:
                    tr.append(max(y["t"], 0.05) / max(x["t"], 0.05))
                if cx or cy or not (ac.has_value(x) or ac.has_value(y)):
                    continue
                v = ac.verdict(x, y); w += v > 0; l += v < 0; t += v == 0
            rs = [data[(i, a, m)] for i in L]
            res[a] = dict(
                comp=sum(1 for r in rs if ac.complete(r)), net=g - lo, g=gl, lo=ll,
                share=(w + 0.5 * t) / (w + l + t) if (w + l + t) else 0.5, wlt=(w, l, t),
                ci=an.gm_ci(tr), stops=sum(1 for r in rs if r["rc"] in (5, 137)),
                e5=sum(1 for r in rs if r["rc"] == 5), e137=sum(1 for r in rs if r["rc"] == 137),
                rej=sum(1 for r in rs if r["verdict"] == "REJECTED"),
                tcheck=sum(1 for r in rs if r["verdict"] == "TIMEOUT-CHECK"),
                cerr=sum(1 for r in rs if r["verdict"] == "CHECK-ERROR"),
                unverified=sum(1 for r in rs if ac.complete(dict(r, trust=True)) and not ac.complete(r)))
        nb = max(abs(res[FLOOR]["net"]), 1)
        mg = abs(res[FLOOR]["share"] - 0.5) + 0.05
        sf = abs(res[FLOOR]["stops"] - res[BASE]["stops"])
        print("\n## %s, %d instances (D-0339 section 4's rule)\n" % (mode, len(L)))
        print("| arm | complete%s | gained / lost vs L | net | unfinished better / worse / equal (share) | time ratio where both complete [95 %%] | stops (exit 5 + 137) |%s" % (
            " and verified" if m == "P" else "", " rejected | check timeouts |" if m == "P" else ""))
        print("|---|---|---|---|---|---|---|%s" % ("---|---|" if m == "P" else ""))
        for a in ARMS:
            r = res[a]; ci = r["ci"]
            print("| %s | %d | +%d / -%d | %+d | %d / %d / %d (%.3f) | %s | %d (%d + %d) |%s" % (
                a, r["comp"], len(r["g"]), len(r["lo"]), r["net"], *r["wlt"], r["share"],
                "%.3f [%.3f, %.3f] n=%d" % ci if ci else "-", r["stops"], r["e5"], r["e137"],
                " %d | %d |" % (r["rej"], r["tcheck"]) if m == "P" else ""))
        print("\nnoise: nb = max(|net(Lb)|, 1) = %d, m = |share(Lb) - 0.5| + 0.05 = %.3f, stop floor = %d" % (nb, mg, sf))
        for a in CANDS:
            if a not in res:
                continue
            r = res[a]; ci = r["ci"]
            ca = r["share"] >= 0.5 + mg and r["net"] >= -nb
            ca2 = r["net"] > nb and r["share"] >= 0.5 - mg
            cc = not (ci and ci[1] > 1.0)
            cd = r["stops"] - res[BASE]["stops"] <= sf
            ce = r["rej"] == 0
            ok = (ca or ca2) and cc and cd and ce
            verdicts.setdefault(a, {})[m] = (ok, r["net"], r["share"])
            print("%s: (a) share %.3f >= %.3f and net %+d >= -%d: %s; (a') net %+d > %d and share %.3f >= %.3f: %s; "
                  "(c) time %s; (d) stops %d - %d <= %d: %s; (e) rejected %d: %s => %s" % (
                      a, r["share"], 0.5 + mg, r["net"], nb, "yes" if ca else "no", r["net"], nb, r["share"],
                      0.5 - mg, "yes" if ca2 else "no", "ok" if cc else "ENTIRELY ABOVE 1",
                      r["stops"], res[BASE]["stops"], sf, "ok" if cd else "NO", r["rej"], "ok" if ce else "NO",
                      "BEATS L" if ok else "does not beat L"))
        print("\ngained and lost against L:")
        for a in ARMS:
            if a == BASE:
                continue
            print("  %s gained: %s" % (a, ", ".join(res[a]["g"]) or "-"))
            print("  %s lost:   %s" % (a, ", ".join(res[a]["lo"]) or "-"))
        side(L, m, data, ext)
    print("")
    win = []
    for a in CANDS:
        v = verdicts.get(a, {})
        both = len(v) == 2 and all(x[0] for x in v.values())
        print("%s: BEATS L IN BOTH MODES: %s" % (a, "YES" if both else ("NO" if len(v) == 2 else "INCOMPLETE")))
        if both:
            win.append((v["P"][1], v["P"][2], a))
    if win:
        win.sort(reverse=True)
        print("CHOSEN (larger net with proof, then larger share with proof): %s" % win[0][2])
    else:
        print("CHOSEN: none, the defaults stay")


def side(L, m, data, ext):
    print("\nbeside the rule (%s):" % ("without proof" if m == "N" else "with proof"))
    hdr = "| arm | peak RSS MB of runs timing out in both (median / p90 / max) | RSS ratio vs L, median | evicted / added (sum) | learned width, median ratio vs L |"
    if m == "P":
        hdr += " checker s where both verify (sum arm / L, n) | checker time ratio (geo mean) | .pbp GB (sum over all runs, arm / L) | .pbp ratio where both time out (median) | complete but not verified |"
    print(hdr)
    print("|" + "---|" * (hdr.count("|") - 1))
    for a in ARMS:
        to = [i for i in L if not ac.complete(dict(data[(i, a, m)], trust=True))
              and not ac.complete(dict(data[(i, BASE, m)], trust=True))
              and data[(i, a, m)]["rc"] in (0, 124) and data[(i, BASE, m)]["rc"] in (0, 124)]
        rss = [ext[(i, a, m)]["rss"] for i in to if ext[(i, a, m)]["rss"]]
        rr = [ext[(i, a, m)]["rss"] / ext[(i, BASE, m)]["rss"] for i in to
              if ext[(i, a, m)]["rss"] and ext[(i, BASE, m)]["rss"]]
        ev = sum(ext[(i, a, m)]["evicted"] or 0 for i in L); ad = sum(ext[(i, a, m)]["added"] or 0 for i in L)
        wr = [ext[(i, a, m)]["width"] / ext[(i, BASE, m)]["width"] for i in L
              if ext[(i, a, m)]["width"] and ext[(i, BASE, m)]["width"]
              and data[(i, a, m)]["c"].get("conflicts", 0) >= 50 and data[(i, BASE, m)]["c"].get("conflicts", 0) >= 50]
        row = "| %s | %.0f / %.0f / %.0f (n=%d) | %.2f | %d / %d | %.2f (n=%d) |" % (
            a, med(rss), pct(rss, .9), max(rss) if rss else float("nan"), len(rss), med(rr), ev, ad, med(wr), len(wr))
        if m == "P":
            both = [i for i in L if ac.complete(data[(i, a, m)]) and ac.complete(data[(i, BASE, m)])
                    and ext[(i, a, m)]["vt"] is not None and ext[(i, BASE, m)]["vt"] is not None]
            sa = sum(ext[(i, a, m)]["vt"] for i in both); sl = sum(ext[(i, BASE, m)]["vt"] for i in both)
            vr = [max(ext[(i, a, m)]["vt"], 0.05) / max(ext[(i, BASE, m)]["vt"], 0.05) for i in both]
            pa = sum(ext[(i, a, m)]["pbp"] or 0 for i in L) / 1e9; pl = sum(ext[(i, BASE, m)]["pbp"] or 0 for i in L) / 1e9
            pr = [ext[(i, a, m)]["pbp"] / ext[(i, BASE, m)]["pbp"] for i in to
                  if ext[(i, a, m)]["pbp"] and ext[(i, BASE, m)]["pbp"]]
            unv = sum(1 for i in L if ac.complete(dict(data[(i, a, m)], trust=True)) and not ac.complete(data[(i, a, m)]))
            row += " %.0f / %.0f (n=%d) | %.2f | %.1f / %.1f | %.2f (n=%d) | %d |" % (sa, sl, len(both), gm(vr), pa, pl, med(pr), len(pr), unv)
        print(row)


def pilot(ids, data, ext):
    print("\n## side table: D-0343 section 2's seven instances, without proof, one run per arm (not part of the rule)\n")
    print("| instance | " + " | ".join(ARMS) + " |")
    print("|---|" + "---|" * len(ARMS))
    for i in ids:
        cells = []
        for a in ARMS:
            r = data.get((i, a, "N"))
            if not r:
                cells.append("-"); continue
            e = ext[(i, a, "N")]
            obj = r["obj"].split(":", 1)[1] if r["obj"] != "-" else ""
            st = {"OPT": "opt", "UNSAT": "unsat", "SAT": "sol", "UNKNOWN": "none", "TIMEOUT": "kill"}.get(r["status"], r["status"])
            if r["status"] == "SAT" and r["obj"] != "-":
                st = "best %s" % obj
            elif r["status"] == "OPT":
                st = "opt %s" % obj
            cells.append("%s %.0f s, %s confl%s" % (
                st, r["t"] or 0, r["c"].get("conflicts", "?"),
                ", %s ev" % e["evicted"] if e["evicted"] else ""))
        print("| %s | %s |" % (i.replace("pilot_", ""), " | ".join(cells)))


def main(argv):
    ids = [l.strip() for l in open(argv[1]) if l.strip() and not l.startswith("#")]
    out, fzn = argv[2], argv[3]
    data, ext = load(ids, out, fzn)
    print("arms %s, base L, floor Lb, candidates %s; runs read %d" % (" ".join(ARMS), " ".join(CANDS), len(data)))
    rule(ids, data, ext)
    if len(argv) > 4:
        pids = [l.strip() for l in open(argv[4]) if l.strip()]
        pd, pe = load(pids, out, fzn, "N")
        pilot(pids, pd, pe)


if __name__ == "__main__":
    main(sys.argv)
