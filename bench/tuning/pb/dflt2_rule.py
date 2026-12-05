#!/usr/bin/env python3
"""D-0323 section 4 and D-0324 (agent-defaults2): the two rules of the campaign `dflt2`, as the records write them
before the runs, in counts of instances.

    python3 -I dflt2_rule.py CAMPAIGN_DIR

CAMPAIGN_DIR holds out/ (the runs, as bench/tuning/cdcl/job.sh writes them: <id>.<ARM><N|P>.*), fzn/ (one
<id>.baguette.fzn per instance) and lists/ (heldout.ids, codes.ids, guards.ids, affected.ids: the held-out
instances whose model the rung form changes, r_gc.ids: the guards and codes where it does, gapcodes.ids: the six
codes of bench/gap). Arms: L (the default), Lb (the same again, the floor), A (BAGUETTE_PB_GATE=auto), T
(BAGUETTE_PB_SLACK=true), AT (both), R (BAGUETTE_REIF_REASON=rung).

Part 1, D-0323 section 4: A, T and AT against L on the 400 held-out instances, each mode; NOT WORSE (n1)-(n7) in
both modes and BETTER (b1)-(b3) in one. Part 2, D-0324: R against L on affected.ids, D-0307's rule (a)-(e) in
bench/reif/README.md, and (f) on r_gc.ids restricted to bench/gap's guards and codes; the checker's columns beside.
A comparison uses the instances every arm of it finished in that mode; the counts say how many that is, so a
partial campaign reads as partial. Standard library and the repository's own readers only; read-only."""
import os, sys, statistics

here = os.path.dirname(os.path.abspath(__file__))
# bench/tuning/pb holds a signal.py that would shadow the standard library's module.
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != here]
sys.path.insert(0, os.path.abspath(os.path.join(here, "../cdcl")))
import analyse as an  # noqa: E402  bench/tuning/cdcl/analyse.py: sense_of, load_run, gm_ci (and arms_compare)

ac = an.ac
C = sys.argv[1]
OUT, FZN, LST = (os.path.join(C, d) for d in ("out", "fzn", "lists"))


def ids(name):
    p = os.path.join(LST, name)
    if not os.path.exists(p):
        return []
    return [l.split("\t")[0].strip() for l in open(p) if l.strip() and not l.startswith("#")]


HO, CODES, GUARDS, AFF, RGC, GAPC = (ids(n) for n in (
    "heldout.ids", "codes.ids", "guards.ids", "affected.ids", "r_gc.ids", "gapcodes.ids"))
ARMS = ["L", "Lb", "A", "T", "AT", "R"]
data, extra = {}, {}
for i in dict.fromkeys(HO + CODES + GUARDS):
    sense, objname = an.sense_of(os.path.join(FZN, i + ".baguette.fzn"))
    for a in ARMS:
        for m in "NP":
            n = os.path.join(OUT, "%s.%s%s" % (i, a, m))
            if os.path.exists(n + ".done"):
                data[(i, a, m)] = an.load_run(n, sense, objname, m == "N")
                vt = an.rd(n + ".vtime").split()
                b = [an.rd(n + s).strip() for s in (".pbpsize", ".opbsize")]
                extra[(i, a, m)] = dict(vtime=float(vt[1]) if len(vt) > 1 and vt[0] == "VTIME" else None,
                                        bytes=sum(int(x) for x in b if x.isdigit()) if any(x.isdigit() for x in b) else None)


def done(L, arms, m):
    return [i for i in L if all((i, a, m) in data for a in arms)]


def comp(i, a, m):
    return ac.complete(data[(i, a, m)])


def compare(L, x, m, base="L"):
    """X against base on L: gained, lost, time ratios, w/l/t on the unfinished, stops, rejected."""
    g, lo, tr = [], [], []
    w = l = t = 0
    for i in L:
        rx, ry = data[(i, base, m)], data[(i, x, m)]
        cx, cy = ac.complete(rx), ac.complete(ry)
        if cy and not cx: g.append(i)
        if cx and not cy: lo.append(i)
        if cx and cy and rx["t"] and ry["t"]:
            tr.append(max(ry["t"], 0.05) / max(rx["t"], 0.05))
        if cx or cy or not (ac.has_value(rx) or ac.has_value(ry)):
            continue
        v = ac.verdict(rx, ry); w += v > 0; l += v < 0; t += v == 0
    n = w + l + t
    rs = [data[(i, x, m)] for i in L]
    return dict(g=g, lo=lo, net=len(g) - len(lo), ci=an.gm_ci(tr), w=w, l=l, t=t,
                share=(w + 0.5 * t) / n if n else 0.5,
                stops=sum(1 for r in rs if r["rc"] in (5, 137)),
                rej=sum(1 for r in rs if r["verdict"] == "REJECTED"),
                comp=sum(1 for i in L if comp(i, x, m)),
                compall=sum(1 for r in rs if ac.complete(dict(r, trust=True))))


def fci(ci):
    return "-" if not ci else "%.3f [%.3f, %.3f] n=%d" % ci


def pbrate(L, a, m):
    xs = [data[(i, a, m)]["c"] for i in L]
    xs = [c.get("pb_rows", 0) / c["conflicts"] for c in xs if c.get("conflicts", 0) >= 50]
    return statistics.median(xs) if xs else float("nan")


def table(L, arms, m, base="L"):
    print("| arm | complete | verified | rejected | gained / lost vs %s | time ratio where both complete | unfinished: better / worse / equal (share) | stops | PB rows per conflict (median) |" % base)
    print("|---|---|---|---|---|---|---|---|---|")
    res = {}
    for a in arms:
        r = res[a] = compare(L, a, m, base)
        print("| %s | %d | %s | %d | +%d / -%d | %s | %d / %d / %d (%.3f) | %d | %.3f |" % (
            a, r["compall"], r["comp"] if m == "P" else "-", r["rej"], len(r["g"]), len(r["lo"]), fci(r["ci"]),
            r["w"], r["l"], r["t"], r["share"], r["stops"], pbrate(L, a, m)))
    for a in arms:
        if a == base: continue
        print("  %s gained: %s" % (a, ", ".join(res[a]["g"]) or "-"))
        print("  %s lost:   %s" % (a, ", ".join(res[a]["lo"]) or "-"))
    return res


def lost_controls(L, x, m, need_floor=True):
    return [i for i in L if comp(i, "L", m) and (not need_floor or comp(i, "Lb", m)) and not comp(i, x, m)]


MODES = (("N", "without proof"), ("P", "with proof"))
all_rej = sum(1 for r in data.values() if r["verdict"] == "REJECTED")
print("campaign %s: %d runs read, %d REJECTED proofs in all" % (C, len(data), all_rej))

# ---------------------------------------------------------------- D-0323 section 4
print("\n# D-0323 section 4: the PB gate and the slack, against L\n")
CANDS = ["A", "T", "AT"]
PB = ["L", "Lb"] + CANDS
ok = {x: {} for x in CANDS}
for m, mode in MODES:
    L = done(HO, PB, m)
    print("## held-out, %s: %d of %d instances with every arm\n" % (mode, len(L), len(HO)))
    if not L:
        continue
    res = table(L, PB, m)
    fl = res["Lb"]
    floor, fsh = abs(fl["net"]), fl["share"]
    cL = done(CODES, PB, m); gL = done(GUARDS, PB, m)
    cres = {a: compare(cL, a, m) for a in PB}
    print("\ncodes (%d of %d with every arm): complete L %d, Lb %d, A %d, T %d, AT %d; time Lb/L %s" % (
        len(cL), len(CODES), *[cres[a]["comp" if m == "P" else "compall"] for a in PB], fci(cres["Lb"]["ci"])))
    gres = {a: compare(gL, a, m) for a in PB}
    print("guards (%d of %d with every arm): complete L %d, Lb %d, A %d, T %d, AT %d" % (
        len(gL), len(GUARDS), *[gres[a]["comp" if m == "P" else "compall"] for a in PB]))
    print("\nthe rule (%s): floor |net(Lb)| = %d, share(Lb) = %.3f, stops L %d Lb %d" % (
        mode, floor, fsh, res["L"]["stops"], fl["stops"]))
    for x in CANDS:
        r = res[x]; ci = r["ci"]
        cl = lost_controls(cL, x, m); gl = lost_controls(gL, x, m)
        cci, fci_ = cres[x]["ci"], cres["Lb"]["ci"]
        n = dict(n1=all_rej == 0, n2=r["net"] >= -floor, n3=r["share"] >= min(fsh, 1 - fsh),
                 n4=not (ci and ci[1] > 1.0), n5=r["stops"] - res["L"]["stops"] <= abs(fl["stops"] - res["L"]["stops"]),
                 n6=not cl and not (cci and fci_ and cci[1] > fci_[2]), n7=not gl)
        b = dict(b1=r["net"] > floor, b2=bool(ci and ci[2] < 1.0), b3=r["share"] >= max(fsh, 1 - fsh) + 0.05)
        ok[x][m] = (all(n.values()), any(b.values()), r)
        print("%s: NOT WORSE %s (%s); BETTER %s (%s); codes lost %s, codes time %s; guards lost %s" % (
            x, "yes" if all(n.values()) else "NO", " ".join(k for k, v in n.items() if not v) or "all hold",
            "yes" if any(b.values()) else "no", " ".join(k for k, v in b.items() if v) or "none",
            ",".join(cl) or "none", fci(cci), ",".join(gl) or "none"))
    print("")
print("## D-0323 verdict\n")
passing = []
for x in CANDS:
    if len(ok[x]) < 2:
        print("%s: incomplete (modes read: %s)" % (x, "".join(ok[x]) or "none")); continue
    p = ok[x]["N"][0] and ok[x]["P"][0] and (ok[x]["N"][1] or ok[x]["P"][1])
    print("%s: %s" % (x, "PASSES" if p else "does not pass"))
    if p: passing.append(x)
if passing:
    key = lambda x: (-ok[x]["P"][2]["net"], ok[x]["P"][2]["ci"][0] if ok[x]["P"][2]["ci"] else 1.0)
    print("the default becomes: %s" % sorted(passing, key=key)[0])
elif all(len(ok[x]) == 2 for x in CANDS):
    print("none passes: the defaults stay")

# ---------------------------------------------------------------- D-0324
print("\n# D-0324: BAGUETTE_REIF_REASON=rung (R = clr) against L (= def), floor Lb (= defb)\n")
RR = ["L", "Lb", "R"]
gapgc = [i for i in RGC if i in set(GUARDS) | set(GAPC)]
rok = {}
rej_r = sum(1 for (i, a, m), r in data.items() if a in RR and r["verdict"] == "REJECTED")
for m, mode in MODES:
    L = done(AFF, RR, m)
    print("## affected held-out, %s: %d of %d instances with every arm\n" % (mode, len(L), len(AFF)))
    if not L:
        continue
    res = table(L, RR, m)
    r, fl, d = res["R"], res["Lb"], res["L"]
    gL = done(gapgc, RR, m)
    fl_lost = lost_controls(gL, "R", m, need_floor=False)
    c = dict(a=r["share"] >= fl["share"] + 0.05, b=r["net"] >= -abs(fl["net"]), c=not (r["ci"] and r["ci"][1] > 1.0),
             d=r["stops"] - d["stops"] <= abs(fl["stops"] - d["stops"]), e=rej_r == 0, f=not fl_lost)
    rok[m] = all(c.values())
    print("\nthe rule (%s): (a) share %.3f against %.3f + 0.05 %s; (b) net %+d against -%d %s; (c) time %s %s; "
          "(d) stops %d against %d (floor %d) %s; (e) rejected %d %s; (f) bench/gap guards and codes (%d of %d with every arm) lost: %s %s" % (
              mode, r["share"], fl["share"], "ok" if c["a"] else "FAIL", r["net"], abs(fl["net"]), "ok" if c["b"] else "FAIL",
              fci(r["ci"]), "ok" if c["c"] else "WORSE", r["stops"], d["stops"], fl["stops"], "ok" if c["d"] else "WORSE",
              rej_r, "ok" if c["e"] else "FAIL", len(gL), len(gapgc), ",".join(fl_lost) or "none", "ok" if c["f"] else "FAIL"))
    others = done([i for i in RGC if i not in gapgc], RR, m)
    if others:
        print("beside the rule, the other codes instances the rung form changes (%d): lost under R %s" % (
            len(others), ",".join(lost_controls(others, "R", m, need_floor=False)) or "none"))
    if m == "P":
        print("\nthe checker, beside the rule (with proof, the affected held-out instances):")
        print("| arm | complete | verified | not verified within the hour | rejected | veripb s (verified) | veripb time ratio vs L where both verify | bytes ratio vs L where both complete |")
        print("|---|---|---|---|---|---|---|---|")
        for a in RR:
            rs = [(i, data[(i, a, m)]) for i in L]
            cc = [(i, x) for i, x in rs if ac.complete(dict(x, trust=True))]
            vv = [(i, x) for i, x in cc if x["verdict"] == "VERIFIED"]
            vt, br = [], []
            for i, x in cc:
                y = data[(i, "L", m)]
                if not ac.complete(dict(y, trust=True)):
                    continue
                ex, ey = extra[(i, a, m)], extra[(i, "L", m)]
                if x["verdict"] == "VERIFIED" and y["verdict"] == "VERIFIED" and ex["vtime"] and ey["vtime"]:
                    vt.append(max(ex["vtime"], 0.05) / max(ey["vtime"], 0.05))
                if ex["bytes"] and ey["bytes"]:
                    br.append(ex["bytes"] / ey["bytes"])
            print("| %s | %d | %d | %d | %d | %.0f | %s | %s |" % (
                a, len(cc), len(vv), sum(1 for _, x in cc if x["verdict"] not in ("VERIFIED", "REJECTED")),
                sum(1 for _, x in rs if x["verdict"] == "REJECTED"),
                sum(extra[(i, a, m)]["vtime"] or 0 for i, _ in vv), fci(an.gm_ci(vt)), fci(an.gm_ci(br))))
    print("")
print("## D-0324 verdict\n")
if len(rok) == 2:
    print("R: %s" % ("PASSES: the default becomes rung" if all(rok.values()) else "does not pass: the default stays bound"))
else:
    print("R: incomplete")
