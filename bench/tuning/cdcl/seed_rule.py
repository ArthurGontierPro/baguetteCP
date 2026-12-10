#!/usr/bin/env python3
"""D-0345 (agent-seed): the trajectory noise floor of the 400 held-out instances, and the rule that uses it.

    seed_rule.py IDS FAMILIES OUT_DIR FZN_DIR [--reread OUT_D0343]

The campaign `seed` has the arms L (BAGUETTE_SEED unset, the default), Lb (unset again: the noise of timing, D-0339's
floor) and S1, S2, S3 (BAGUETTE_SEED=1, 2, 3: the same solver whose last tie-break and LNS generator are drawn from a
seed, so the trajectory changes and nothing else does). The runs are read through analyse.py's own load_run and
arms_compare (complete, has_value, verdict), so the quantities are those D-0339 and D-0343 read.

Per mode, for each arm against L: complete (VERIFIED with proof), gained / lost, net, the share of the unfinished
optimisation instances where the arm's incumbent is better (a tie a half), the time ratio where both complete (geometric
mean, 95 % bootstrap interval), the stops (exit 5 or 137), rejected proofs, checks over 3 600 s; which instances move
under the seeds, by family; and whether the seed reached the search (complete runs whose conflict count differs).

The floor, written in D-0345 section 3 before the runs (A ranges over Lb, S1, S2, S3):
    nb_T = max(max_A |net(A)|, 1),  m_T = max_A |share(A) - 0.5| + 0.05,  sf_T = max_A |stops(A) - stops(L)|,
    F (the fragile set) = the instances whose completion under some S_k differs from L's.
The proposed rule is D-0339 section 4's conditions with nb_T, m_T and sf_T in place of Lb's.

--reread OUT_D0343 applies it to D-0343's campaign `nogoods` (arms L, Lb, K, M, KM): first its L against this
campaign's L (same answers up to timing?), then K, M and KM against D-0343's L with the floor
nb = max(nb_T, |net(Lb_343)|, 1), m = max(m_T, |share(Lb_343) - 0.5|) + 0.05, sf = max(sf_T, |stops(Lb_343) -
stops(L_343)|), and beside it, deciding nothing, each arm's net on F and off F."""
import os, sys, statistics
from collections import defaultdict

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import analyse as an  # noqa: E402  (inserts tools/compare and imports arms_compare)

ac = an.ac
SEEDS = ["S1", "S2", "S3"]
ARMS = ["L", "Lb"] + SEEDS
FLOORS = ["Lb"] + SEEDS
OLD = ["L", "Lb", "K", "M", "KM"]
OLD_CANDS = ["K", "M", "KM"]


def load(ids, out, fzn, arms):
    data = {}
    for i in ids:
        sense, objname = an.sense_of(os.path.join(fzn, i + ".baguette.fzn"))
        for a in arms:
            for m in "NP":
                n = os.path.join(out, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done"):
                    data[(i, a, m)] = an.load_run(n, sense, objname, m == "N")
    return data


def compare(ids, data, base, a, m, data_b=None):
    """a against base over ids in mode m; data_b holds base's runs when they come from another campaign"""
    db = data_b if data_b is not None else data
    g, lo, tr = [], [], []
    w = l = t = 0
    for i in ids:
        x, y = db[(i, base, m)], data[(i, a, m)]
        cx, cy = ac.complete(x), ac.complete(y)
        if cy and not cx: g.append(i)
        if cx and not cy: lo.append(i)
        if cx and cy and x["t"] and y["t"]:
            tr.append(max(y["t"], 0.05) / max(x["t"], 0.05))
        if cx or cy or not (ac.has_value(x) or ac.has_value(y)):
            continue
        v = ac.verdict(x, y); w += v > 0; l += v < 0; t += v == 0
    rs = [data[(i, a, m)] for i in ids]
    return dict(
        comp=sum(1 for r in rs if ac.complete(r)), g=g, lo=lo, net=len(g) - len(lo), wlt=(w, l, t),
        share=(w + 0.5 * t) / (w + l + t) if (w + l + t) else 0.5, ci=an.gm_ci(tr),
        stops=sum(1 for r in rs if r["rc"] in (5, 137)),
        rej=sum(1 for r in rs if r["verdict"] == "REJECTED"),
        tcheck=sum(1 for r in rs if r["verdict"] == "TIMEOUT-CHECK"))


def row(a, r, m):
    ci = r["ci"]
    return "| %s | %d | +%d / -%d | %+d | %d / %d / %d (%.3f) | %s | %d |%s" % (
        a, r["comp"], len(r["g"]), len(r["lo"]), r["net"], *r["wlt"], r["share"],
        "%.3f [%.3f, %.3f] n=%d" % ci if ci else "-", r["stops"],
        " %d | %d |" % (r["rej"], r["tcheck"]) if m == "P" else "")


def header(m, what="L"):
    print("| arm | complete%s | gained / lost vs %s | net | unfinished better / worse / equal (share) | time ratio where both complete [95 %%] | stops |%s" % (
        " and verified" if m == "P" else "", what, " rejected | checks over 3 600 s |" if m == "P" else ""))
    print("|---|---|---|---|---|---|---|%s" % ("---|---|" if m == "P" else ""))


def verdict(r, base_stops, nb, mg, sf):
    ci = r["ci"]
    ca = r["share"] >= 0.5 + mg and r["net"] >= -nb
    ca2 = r["net"] > nb and r["share"] >= 0.5 - mg
    cc = not (ci and ci[1] > 1.0)
    cd = r["stops"] - base_stops <= sf
    ce = r["rej"] == 0
    ok = (ca or ca2) and cc and cd and ce
    txt = ("(a) share %.3f >= %.3f and net %+d >= -%d: %s; (a') net %+d > %d and share %.3f >= %.3f: %s; (c) time %s; "
           "(d) stops %d - %d <= %d: %s; (e) rejected %d: %s => %s") % (
        r["share"], 0.5 + mg, r["net"], nb, "yes" if ca else "no", r["net"], nb, r["share"], 0.5 - mg,
        "yes" if ca2 else "no", "ok" if cc else "ENTIRELY ABOVE 1", r["stops"], base_stops, sf,
        "ok" if cd else "NO", r["rej"], "ok" if ce else "NO", "BEATS L" if ok else "does not beat L")
    return ok, txt


def fmt_run(r):
    if ac.complete(r):
        return "%s %.0fs" % (r["status"].lower(), r["t"] or 0)
    if r["status"] == "SAT" and r["obj"] != "-":
        return "best %s" % r["obj"].split(":", 1)[1]
    return {"TIMEOUT": "kill", "UNKNOWN": "none", "SAT": "sol"}.get(r["status"], r["status"].lower()) + (
        "" if r["verdict"] in ("-", "VERIFIED") else " (%s)" % r["verdict"])


def main(argv):
    args = argv[1:]
    reread = None
    if "--reread" in args:
        k = args.index("--reread"); reread = args[k + 1]; del args[k:k + 2]
    ids = [l.strip() for l in open(args[0]) if l.strip() and not l.startswith("#")]
    fam = {}
    for l in open(args[1]):
        f = l.rstrip("\n").split("\t")
        if len(f) >= 2: fam[f[0]] = f[1]
    out, fzn = args[2], args[3]
    data = load(ids, out, fzn, ARMS)
    print("campaign seed: arms %s, base L; runs read %d" % (" ".join(ARMS), len(data)))
    floor = {}
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        L = [i for i in ids if all((i, a, m) in data for a in ARMS)]
        if not L:
            continue
        res = {a: compare(L, data, "L", a, m) for a in ARMS}
        print("\n## %s, %d instances: each arm against L\n" % (mode, len(L)))
        header(m)
        for a in ARMS:
            print(row(a, res[a], m))
        nb = max(max(abs(res[a]["net"]) for a in FLOORS), 1)
        mg = max(abs(res[a]["share"] - 0.5) for a in FLOORS) + 0.05
        sf = max(abs(res[a]["stops"] - res["L"]["stops"]) for a in FLOORS)
        nb0 = max(abs(res["Lb"]["net"]), 1); mg0 = abs(res["Lb"]["share"] - 0.5) + 0.05
        sf0 = abs(res["Lb"]["stops"] - res["L"]["stops"])
        F = sorted({i for a in SEEDS for i in res[a]["g"] + res[a]["lo"]})
        floor[m] = dict(nb=nb, mg=mg, sf=sf, F=set(F), L=L)
        print("\nthe timing floor (Lb alone, D-0339): nb %d, m %.3f, stop floor %d" % (nb0, mg0, sf0))
        print("the trajectory floor (Lb, S1, S2, S3; D-0345): nb_T %d, m_T %.3f, stop floor %d; seed nets %s (mean %+.2f)" % (
            nb, mg, sf, " ".join("%+d" % res[a]["net"] for a in SEEDS),
            statistics.mean(res[a]["net"] for a in SEEDS)))
        print("\nthe fragile set F (completion under some seed differs from L's): %d instances" % len(F))
        print("| instance | family | L | Lb | S1 | S2 | S3 | seeds that lose / gain |")
        print("|---|---|---|---|---|---|---|---|")
        for i in F:
            nl = sum(1 for a in SEEDS if i in res[a]["lo"]); ng = sum(1 for a in SEEDS if i in res[a]["g"])
            print("| %s | %s | %s | %d / %d |" % (i, fam.get(i, "?"), " | ".join(fmt_run(data[(i, a, m)]) for a in ARMS), nl, ng))
        byf = defaultdict(lambda: [0, 0])
        for a in SEEDS:
            for i in res[a]["lo"]: byf[fam.get(i, "?")][0] += 1
            for i in res[a]["g"]: byf[fam.get(i, "?")][1] += 1
        print("\nby family, summed over the three seeds (lost / gained): " + ", ".join(
            "%s %d/%d" % (f, x, y) for f, (x, y) in sorted(byf.items(), key=lambda kv: (-kv[1][0] - kv[1][1], kv[0]))))
        print("\ndid the seed reach the search? instances both complete, with a conflict count different from L's:")
        for a in ["Lb"] + SEEDS:
            both = [i for i in L if ac.complete(data[(i, "L", m)]) and ac.complete(data[(i, a, m)])]
            diff = [i for i in both if data[(i, a, m)]["c"].get("conflicts") != data[(i, "L", m)]["c"].get("conflicts")]
            cr = [data[(i, a, m)]["c"]["conflicts"] / data[(i, "L", m)]["c"]["conflicts"] for i in L
                  if data[(i, "L", m)]["c"].get("conflicts", 0) >= 50 and data[(i, a, m)]["c"].get("conflicts", 0) >= 50]
            print("  %s: %d of %d; conflicts ratio over instances with >= 50 in both, median %.2f, p10 %.2f, p90 %.2f (n=%d)" % (
                a, len(diff), len(both), statistics.median(cr) if cr else float("nan"),
                sorted(cr)[len(cr) // 10] if cr else float("nan"), sorted(cr)[(9 * len(cr)) // 10] if cr else float("nan"), len(cr)))
    if reread and floor:
        old = load(ids, reread, fzn, OLD)
        print("\n\n# the re-read of D-0343's campaign `nogoods` with the trajectory floor (an application, D-0345 section 5)")
        print("runs read %d" % len(old))
        verdicts = {}
        for m, mode in (("N", "without proof"), ("P", "with proof")):
            if m not in floor:
                continue
            L = [i for i in floor[m]["L"] if all((i, a, m) in old for a in OLD)]
            print("\n## %s, %d instances\n" % (mode, len(L)))
            print("D-0343's L and Lb against this campaign's L (the same search up to timing?):\n")
            header(m, "L(D-0345)")
            for a in ["L", "Lb"]:
                r = compare(L, old, "L", a, m, data_b=data)
                print(row(a + "(D-0343)", r, m))
                print("    gained %s; lost %s" % (", ".join(r["g"]) or "-", ", ".join(r["lo"]) or "-"))
            res = {a: compare(L, old, "L", a, m) for a in OLD}
            print("\nD-0343's arms against its own L:\n")
            header(m)
            for a in OLD:
                print(row(a, res[a], m))
            fl = floor[m]
            nb = max(fl["nb"], abs(res["Lb"]["net"]), 1)
            mg = max(fl["mg"], abs(res["Lb"]["share"] - 0.5) + 0.05)
            sf = max(fl["sf"], abs(res["Lb"]["stops"] - res["L"]["stops"]))
            nb0 = max(abs(res["Lb"]["net"]), 1); mg0 = abs(res["Lb"]["share"] - 0.5) + 0.05
            sf0 = abs(res["Lb"]["stops"] - res["L"]["stops"])
            print("\nD-0343's floor (its Lb): nb %d, m %.3f, stop floor %d" % (nb0, mg0, sf0))
            print("the trajectory floor applied: nb %d, m %.3f, stop floor %d\n" % (nb, mg, sf))
            for a in OLD_CANDS:
                ok0, t0 = verdict(res[a], res["L"]["stops"], nb0, mg0, sf0)
                ok, t = verdict(res[a], res["L"]["stops"], nb, mg, sf)
                verdicts.setdefault(a, {})[m] = (ok, res[a]["net"], res[a]["share"])
                inF = sum(1 for i in res[a]["g"] if i in fl["F"]) - sum(1 for i in res[a]["lo"] if i in fl["F"])
                outF = res[a]["net"] - inF
                print("%s, D-0343's floor: %s" % (a, t0))
                print("%s, the trajectory floor: %s" % (a, t))
                print("%s, beside (deciding nothing): net on F %+d, off F %+d; lost in F: %s; lost off F: %s" % (
                    a, inF, outF, ", ".join(i for i in res[a]["lo"] if i in fl["F"]) or "-",
                    ", ".join(i for i in res[a]["lo"] if i not in fl["F"]) or "-"))
        print("")
        win = []
        for a in OLD_CANDS:
            v = verdicts.get(a, {})
            both = len(v) == 2 and all(x[0] for x in v.values())
            print("%s: BEATS L IN BOTH MODES under the trajectory floor: %s" % (a, "YES" if both else ("NO" if len(v) == 2 else "INCOMPLETE")))
            if both:
                win.append((v["P"][1], v["P"][2], a))
        if win:
            win.sort(reverse=True)
            print("CHOSEN (larger net with proof, then larger share with proof): %s" % win[0][2])
        else:
            print("CHOSEN: none")


if __name__ == "__main__":
    main(sys.argv)
