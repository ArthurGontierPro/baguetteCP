#!/usr/bin/env python3
"""D-0283 (M19-config-T12) step 1: what the two held-out campaigns already say about rec, classes and
probe, beyond the count of complete answers.

    python3 -I step1.py C1_OUT C2_OUT FZN_DIR HELDOUT.lst > step1.md

C1_OUT: D-0252's runs (camp/out.tgz of /cluster/arthur/baguette-results/compare, unpacked), arms off rec cls
bth (first campaign, interleaved) and off2 prb (probe addendum, interleaved, another binary, hours later).
C2_OUT: D-0267's runs (compare2), arms off offb rec cls prb fix, all interleaved.
FZN_DIR: compare2's flattened files, read for the objective's sense and name only (the same in both sets).

Ratios are ARM / BASE: below 1 the switch is faster (or explores fewer nodes). On instances both arms
complete (status only; 'with proof' does not require the check, which is the score's business, not the
speed's). Wall ratios only where the slower run took at least 1 s.
"""
import sys, os, math, pickle, statistics
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import runs as R


def gm(v):
    return math.exp(sum(math.log(x) for x in v) / len(v)) if v else float("nan")


def dist(v):
    """median [q1, q3] gm, >1.2, <0.8, n"""
    if not v: return "- | - | - | 0 | 0 | 0"
    s = sorted(v); n = len(s)
    return "%.2f | [%.2f, %.2f] | %.3f | %d | %d | %d" % (
        statistics.median(s), s[n // 4], s[(3 * n) // 4], gm(s), sum(1 for x in s if x > 1.2),
        sum(1 for x in s if x < 0.8), n)


def boot(v, n=4000, seed=283):
    """95 % bootstrap interval of the geometric mean of v (resampling instances)."""
    import random
    if len(v) < 5: return "-"
    rnd = random.Random(seed); L = [math.log(x) for x in v]; k = len(L); g = []
    for _ in range(n):
        g.append(math.exp(sum(L[rnd.randrange(k)] for _ in range(k)) / k))
    g.sort()
    return "[%.3f, %.3f]" % (g[int(0.025 * n)], g[int(0.975 * n) - 1])


def loadall(out, arms, fzn, ids, cache):
    if os.path.exists(cache):
        return pickle.load(open(cache, "rb"))
    data = {}
    for i in ids:
        z = os.path.join(fzn, i + ".baguette.fzn")
        sense, objname = R.sense_of(z) if os.path.exists(z) else ("-", "-")
        for a in arms:
            for m in "NP":
                n = os.path.join(out, "%s.%s%s" % (i, a, m))
                if os.path.exists(n + ".done") or os.path.exists(n + ".exit"):
                    data[(i, a, m)] = R.load(n, sense, objname)
    pickle.dump(data, open(cache, "wb"))
    return data


def pair_rows(data, ids, base, arm, m):
    bc, bi = [], []
    for i in ids:
        x, y = data.get((i, base, m)), data.get((i, arm, m))
        if not x or not y: continue
        if x["complete"] and y["complete"]: bc.append((i, x, y))
        elif not x["complete"] and not y["complete"]: bi.append((i, x, y))
    return bc, bi


def ratios(bc):
    w, nd, ins, same = [], [], [], 0
    for i, x, y in bc:
        if x["t"] and y["t"] and max(x["t"], y["t"]) >= 1.0: w.append(y["t"] / x["t"])
        nx, ny = x["stats"].get("nodes"), y["stats"].get("nodes")
        if nx and ny:
            nd.append(ny / nx)
            if nx == ny: same += 1
        if x["ins"] and y["ins"]: ins.append(y["ins"] / x["ins"])
    return w, nd, ins, same


def main(argv):
    c1, c2, fzn, lst = argv[1:5]
    rows = [l.rstrip("\n").split("\t") for l in open(lst) if l.strip() and not l.startswith("#")]
    fam = {r[0]: r[1] for r in rows}
    ids = sorted(fam)
    here = os.path.dirname(os.path.abspath(argv[0]))
    cache = os.environ.get("DIAG_CACHE", "/scratch/arthur/diag")
    d1 = loadall(c1, ["off", "rec", "cls", "bth", "off2", "prb"], fzn, ids, os.path.join(cache, "c1.pkl"))
    d2 = loadall(c2, ["off", "offb", "rec", "cls", "prb"], fzn, ids, os.path.join(cache, "c2.pkl"))
    kind = {}
    for (i, a, m), r in d2.items():
        kind[i] = {"min": "MIN", "max": "MAX"}.get(r["sense"], "SAT")
    pairs = [
        ("D-0267 (free default)", d2, [("offb", "off", "off-b vs off (NOISE)"), ("rec", "off", "rec vs off"),
                                       ("rec", "offb", "rec vs off-b"), ("cls", "off", "classes vs off"),
                                       ("cls", "offb", "classes vs off-b"), ("prb", "off", "probe vs off"),
                                       ("prb", "offb", "probe vs off-b")]),
        ("D-0252 (fixed default)", d1, [("off2", "off", "off2 vs off (noise, other binary, hours later)"),
                                        ("rec", "off", "rec vs off"), ("cls", "off", "classes vs off"),
                                        ("bth", "off", "rec+classes vs off"), ("prb", "off2", "probe vs off2")]),
    ]
    P = print
    P("# D-0283 step 1: the held-out campaigns, beyond the count of complete answers\n")
    P("Ratios are ARM / BASE (below 1: the switch is faster). Columns: median | [q1, q3] | geometric mean | "
      "count > 1.2 | count < 0.8 | n. Wall: pairs whose slower run took >= 1 s. Instructions: perf "
      "instructions:u of the solver process (load does not move them). 'same tree': both arms visited the "
      "same number of nodes.\n")
    for title, d, ps in pairs:
        P("## %s\n" % title)
        for m, mode in (("N", "--no-proof"), ("P", "with proof")):
            P("### %s, instances both arms complete\n" % mode)
            P("| pair | both complete | same tree | wall: med | [q1, q3] | gm | >1.2 | <0.8 | n | nodes: med | [q1, q3] | gm | >1.2 | <0.8 | n | instr: med | [q1, q3] | gm | >1.2 | <0.8 | n |")
            P("|---|---|---|" + "---|" * 18)
            for arm, base, lab in ps:
                bc, bi = pair_rows(d, ids, base, arm, m)
                w, nd, ins, same = ratios(bc)
                P("| %s | %d | %d | %s | %s | %s |" % (lab, len(bc), same, dist(w), dist(nd), dist(ins)))
            P("\n95 %% bootstrap interval of the geometric mean, both complete (%s):\n" % mode)
            P("| pair | wall gm | 95 %% | instr gm | 95 %% | nodes gm | 95 %% | instr/node gm | same tree: n, instr gm | tree changed: n, instr gm, nodes gm |")
            P("|---|---|---|---|---|---|---|---|---|---|")
            for arm, base, lab in ps:
                bc, bi = pair_rows(d, ids, base, arm, m)
                w, nd, ins, same = ratios(bc)
                ipn = [(y["ins"] / y["stats"]["nodes"]) / (x["ins"] / x["stats"]["nodes"]) for i, x, y in bc
                       if x["ins"] and y["ins"] and x["stats"].get("nodes") and y["stats"].get("nodes")]
                st = [y["ins"] / x["ins"] for i, x, y in bc if x["ins"] and y["ins"] and x["stats"].get("nodes") == y["stats"].get("nodes")]
                ch = [(y["ins"] / x["ins"], y["stats"]["nodes"] / x["stats"]["nodes"]) for i, x, y in bc
                      if x["ins"] and y["ins"] and x["stats"].get("nodes") and y["stats"].get("nodes") and x["stats"]["nodes"] != y["stats"]["nodes"]]
                P("| %s | %.3f | %s | %.3f | %s | %.3f | %s | %.3f | %d, %.3f | %d, %.3f, %.3f |" % (
                    lab, gm(w), boot(w), gm(ins), boot(ins), gm(nd), boot(nd), gm(ipn), len(st), gm(st),
                    len(ch), gm([a for a, b in ch]), gm([b for a, b in ch])))
            P("\n### %s, instances NEITHER arm completes (both ran to the limit)\n" % mode)
            P("| pair | n | nodes reached: med | [q1, q3] | gm | >1.2 | <0.8 | n | instr/node: med | [q1, q3] | gm | >1.2 | <0.8 | n | objective better/worse/same |")
            P("|---|---|" + "---|" * 12 + "---|")
            for arm, base, lab in ps:
                bc, bi = pair_rows(d, ids, base, arm, m)
                nd, ipn = [], []; bw = [0, 0, 0]
                for i, x, y in bi:
                    nx, ny = x["stats"].get("nodes"), y["stats"].get("nodes")
                    if nx and ny and nx > 1 and ny > 1:
                        nd.append(ny / nx)
                        if x["ins"] and y["ins"]: ipn.append((y["ins"] / ny) / (x["ins"] / nx))
                    v = R.better(x, y)
                    if x["obj"] is not None or y["obj"] is not None:
                        bw[0 if v > 0 else 1 if v < 0 else 2] += 1
                P("| %s | %d | %s | %s | %d/%d/%d |" % (lab, len(bi), dist(nd), dist(ipn), bw[0], bw[1], bw[2]))
            P("")
            # families and kinds, on both-complete wall ratios, the main pairs only
            P("### %s, families (both complete, wall ratio, slower run >= 1 s)\n" % mode)
            for arm, base, lab in ps:
                bc, _ = pair_rows(d, ids, base, arm, m)
                byf = defaultdict(list); byk = defaultdict(list)
                for i, x, y in bc:
                    if x["t"] and y["t"] and max(x["t"], y["t"]) >= 1.0:
                        byf[fam[i]].append(y["t"] / x["t"]); byk[kind.get(i, "?")].append(y["t"] / x["t"])
                g = {f: gm(v) for f, v in byf.items()}
                win = sorted((f for f in g if g[f] < 0.8), key=lambda f: g[f])
                lose = sorted((f for f in g if g[f] > 1.2), key=lambda f: -g[f])
                P("- %s: %d families; gm < 0.8 in %d, > 1.2 in %d, between in %d. By kind gm: %s. Faster: %s. Slower: %s" % (
                    lab, len(g), len(win), len(lose), len(g) - len(win) - len(lose),
                    ", ".join("%s %.2f (n=%d)" % (k, gm(v), len(v)) for k, v in sorted(byk.items())),
                    ", ".join("%s %.2f (%d)" % (f, g[f], len(byf[f])) for f in win[:8]) or "none",
                    ", ".join("%s %.2f (%d)" % (f, g[f], len(byf[f])) for f in lose[:8]) or "none"))
            P("")
        # what the switches change in the counters the runs carry
        P("### Learned clauses (all runs that learned, --no-proof): share of clauses the tiered policy keeps (LBD <= 6) and share of width >= 16\n")
        P("| arm | runs | learned (median) | LBD<=6 share: median | mean | width>=16 share: median | evicted/added (median) |")
        P("|---|---|---|---|---|---|---|")
        arms = sorted({a for (_, a, _) in d})
        for a in arms:
            lk, wd, ev, ln = [], [], [], []
            for i in ids:
                r = d.get((i, a, "N"))
                if not r or not r["lbd"]: continue
                tot = sum(r["lbd"].values())
                if tot < 100: continue
                lk.append(sum(v for k, v in r["lbd"].items() if k <= 6) / tot)
                tw = sum(r["width"].values()) or 1
                wd.append(sum(v for k, v in r["width"].items() if k >= 16) / tw)
                ad = r["stats"].get("ret_added")
                if ad: ev.append(r["stats"].get("ret_evicted", 0) / ad)
                ln.append(tot)
            if lk:
                P("| %s | %d | %d | %.3f | %.3f | %.3f | %.3f |" % (a, len(lk), statistics.median(ln), statistics.median(lk),
                                                                   sum(lk) / len(lk), statistics.median(wd),
                                                                   statistics.median(ev) if ev else float("nan")))
        P("")
        P("### Propagator runs per node by cost class (--no-proof, instances where both arms ran, class by family name; arity <= 2 instances are Cheap in the engine but are counted under their family here)\n")
        P("| arm vs base | n | Cheap runs/node ratio gm | Row | Learned_row | Global | all runs/node ratio gm | Global share of runs base -> arm (median) |")
        P("|---|---|---|---|---|---|---|---|")
        for arm, base, lab in ps:
            rc = defaultdict(list); tot = []; gsh = ([], [])
            for i in ids:
                x, y = d.get((i, base, "N")), d.get((i, arm, "N"))
                if not x or not y or not x["fam"] or not y["fam"]: continue
                cx = defaultdict(float); cy = defaultdict(float)
                for f, (_, rpn, _) in x["fam"].items(): cx[R.CLASS.get(f, "other")] += rpn
                for f, (_, rpn, _) in y["fam"].items(): cy[R.CLASS.get(f, "other")] += rpn
                for c in ("Cheap", "Row", "Learned_row", "Global"):
                    if cx[c] > 0.5 and cy[c] > 0.5: rc[c].append(cy[c] / cx[c])
                sx, sy = sum(cx.values()), sum(cy.values())
                if sx > 0 and sy > 0:
                    tot.append(sy / sx)
                    if cx["Global"] > 0: gsh[0].append(cx["Global"] / sx); gsh[1].append(cy["Global"] / sy)
            P("| %s | %d | %s | %s | %s | %s | %.3f | %s |" % (
                lab, len(tot), *["%.3f (%d)" % (gm(rc[c]), len(rc[c])) if rc[c] else "-" for c in ("Cheap", "Row", "Learned_row", "Global")],
                gm(tot), "%.3f -> %.3f (%d)" % (statistics.median(gsh[0]), statistics.median(gsh[1]), len(gsh[0])) if gsh[0] else "-"))
        P("")


if __name__ == "__main__":
    main(sys.argv)
