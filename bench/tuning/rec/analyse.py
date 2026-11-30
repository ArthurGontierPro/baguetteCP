#!/usr/bin/env python3
"""D-0292 (M19-config-T15): the rec campaign's tables. Stdlib only.

    python3 -I analyse.py /scratch/arthur/rec/out instances.lst FZN_DIR [FZN_DIR2] > results.md

Arms: d* the default search, c* the CDCL loop (BAGUETTE_CDCL=1); off, offb (the same setting again, the noise
floor), rec. Modes N (--no-proof) and P (--proof). A COMPLETE answer is OPT, UNSAT, or SAT on a satisfaction
model; with proof it counts only when veripb said VERIFIED.

The rule, fixed before the runs (D-0292): `rec` is a candidate default under a search if, against `off` under
that search, in BOTH modes, (a) it loses no complete verified answer beyond the noise floor, read as
n(rec) >= n(off) - |n(off) - n(offb)|, and (b) the geometric mean of time(rec)/time(off) on the instances both
complete is under 0.97 with its 95 % bootstrap interval (instances resampled, 10 000 draws, seed 0) wholly
under 1.
"""
import math
import os
import random
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "diag"))
import runs  # noqa: E402

CDCL = re.compile(r"^cdcl-stats: (.*)$")


def cdcl_stats(prefix):
    p = prefix + ".stderr"
    if not os.path.exists(p):
        return {}
    for l in open(p, errors="replace"):
        m = CDCL.match(l.strip())
        if m:
            d = {}
            for kv in m.group(1).split():
                k, _, v = kv.partition("=")
                if v.isdigit():
                    d[k] = int(v)
            return d
    return {}


def gm_ci(xs, reps=10000):
    if not xs:
        return None
    lg = [math.log(x) for x in xs]
    g = math.exp(sum(lg) / len(lg))
    rnd = random.Random(0)
    bs = sorted(math.exp(sum(rnd.choice(lg) for _ in lg) / len(lg)) for _ in range(reps))
    return g, bs[int(0.025 * reps)], bs[int(0.975 * reps) - 1]


def fmt_ci(c):
    return "-" if c is None else "%.3f [%.3f, %.3f]" % c


def solved(r, mode):
    return r is not None and r["complete"] and (mode == "N" or r["ver"] == "VERIFIED")


def main(argv):
    out, lst, dirs = argv[1], argv[2], argv[3:]
    ids = [l.split("\t")[0] for l in open(lst) if l.strip() and not l.startswith("#")]
    R = {}
    for i in ids:
        z = next(os.path.join(d, i + ".baguette.fzn") for d in dirs
                 if os.path.exists(os.path.join(d, i + ".baguette.fzn")))
        sense, obj = runs.sense_of(z)
        for s in "dc":
            for a in ("off", "offb", "rec"):
                for m in "NP":
                    n = os.path.join(out, "%s.%s%s%s" % (i, s, a, m))
                    if os.path.exists(n + ".done"):
                        r = runs.load(n, sense, obj)
                        r["cdcl"] = cdcl_stats(n)
                        r["pbp"] = sum(int(open(n + e).read().strip() or 0)
                                       for e in (".pbpsize", ".opbsize") if os.path.exists(n + e))
                        R[(i, s + a + m)] = r
    print("# D-0292 rec campaign\n")
    print("%d runs read of %d; proofs written %.2f GB (deleted after their check)\n"
          % (len(R), 12 * len(ids), sum(r["pbp"] for r in R.values()) / 1e9))
    bad = [(k, r["ver"]) for k, r in R.items() if r["ver"] in ("REJECTED", "UNCHECKED")]
    print("veripb: %d VERIFIED, %d REJECTED, %d unchecked (timeout or error): %s\n" % (
        sum(r["ver"] == "VERIFIED" for r in R.values()), sum(v == "REJECTED" for _, v in bad),
        sum(v == "UNCHECKED" for _, v in bad), " ".join("%s.%s" % k for k, _ in bad)))
    # answers that disagree across arms (objective of OPT, UNSAT against a solution)
    dis = []
    for i in ids:
        opt = {r["obj"] for (j, _), r in R.items() if j == i and r["status"] == "OPT"}
        uns = any(r["status"] == "UNSAT" for (j, _), r in R.items() if j == i)
        sat = any(r["status"] in ("SAT", "OPT") for (j, _), r in R.items() if j == i)
        if len(opt) > 1 or (uns and sat):
            dis.append(i)
    print("answers disagreeing across arms: %s\n" % (", ".join(dis) or "none"))

    verdict = {}
    for s, sname in (("d", "default search"), ("c", "--cdcl")):
        print("## %s\n" % sname)
        print("| mode | arm | complete (verified) | both / only off / only arm | time ratio gm [95 %] (n) "
              "| instr ratio gm [95 %] | unfinished opt: arm better / off better / equal |")
        print("|---|---|---|---|---|---|---|")
        for m in "NP":
            n = {a: sum(solved(R.get((i, s + a + m)), m) for i in ids) for a in ("off", "offb", "rec")}
            res = {}
            for a in ("offb", "rec"):
                both = [i for i in ids if solved(R.get((i, s + "off" + m)), m) and solved(R.get((i, s + a + m)), m)]
                only_o = sum(solved(R.get((i, s + "off" + m)), m) and not solved(R.get((i, s + a + m)), m) for i in ids)
                only_a = sum(solved(R.get((i, s + a + m)), m) and not solved(R.get((i, s + "off" + m)), m) for i in ids)
                tr = [max(R[(i, s + a + m)]["t"], 0.01) / max(R[(i, s + "off" + m)]["t"], 0.01) for i in both]
                ir = [R[(i, s + a + m)]["ins"] / R[(i, s + "off" + m)]["ins"] for i in both
                      if R[(i, s + a + m)]["ins"] and R[(i, s + "off" + m)]["ins"]]
                w = [0, 0, 0]
                for i in ids:
                    x, y = R.get((i, s + "off" + m)), R.get((i, s + a + m))
                    if x is None or y is None or x["sense"] == "-" or x["complete"] or y["complete"]:
                        continue
                    b = runs.better(x, y)
                    w[0 if b > 0 else 1 if b < 0 else 2] += 1
                tc = gm_ci(tr)
                res[a] = tc
                print("| %s | %s | %d (off %d) | %d / %d / %d | %s (%d) | %s | %d / %d / %d |" % (
                    m, a, n[a], n["off"], len(both), only_o, only_a, fmt_ci(tc), len(tr), fmt_ci(gm_ci(ir)),
                    w[0], w[1], w[2]))
            floor = abs(n["off"] - n["offb"])
            ok_a = n["rec"] >= n["off"] - floor
            tc = res["rec"]
            ok_b = tc is not None and tc[0] < 0.97 and tc[2] < 1.0
            verdict[(s, m)] = (ok_a, ok_b)
        print()
        passes = all(all(verdict[(s, m)]) for m in "NP")
        print("Rule: " + "; ".join("%s answers %s, time %s" % (m, "ok" if verdict[(s, m)][0] else "LOST",
                                                               "ok" if verdict[(s, m)][1] else "no")
                                   for m in "NP") + (" -> PASSES\n" if passes else " -> does not pass\n"))

    # LBD before and after minimisation, the same conflicts (rec arms, no proof)
    print("## LBD and asserting level, the same conflicts with and without `rec` (rec arms, no proof)\n")
    print("| search | instances | LBD <= 2 raw / rec | LBD <= 6 raw / rec | mean LBD raw / rec "
          "| clauses whose asserting level moved | levels dropped per moved clause |")
    print("|---|---|---|---|---|---|---|")
    for s in "dc":
        H0 = [0] * 17
        H1 = [0] * 17
        k = 0
        moved = drop = learned = 0
        per = []
        for i in ids:
            r = R.get((i, s + "recN"))
            if not r or "lbd" not in r["diag"]:
                continue
            d = r["diag"]["lbd"]
            h0 = [int(x) for x in str(d["raw"]).split(",")]
            h1 = [int(x) for x in str(d["min"]).split(",")]
            tot = sum(h0)
            if tot < 100:
                continue
            k += 1
            H0 = [a + b for a, b in zip(H0, h0)]
            H1 = [a + b for a, b in zip(H1, h1)]
            moved += int(d["asserting_moved"])
            drop += int(d["asserting_drop"])
            learned += tot
            per.append((sum(h0[:7]) / tot, sum(h1[:7]) / tot))
        if not k:
            continue
        T = sum(H0)
        mean = lambda H: sum(j * c for j, c in enumerate(H)) / sum(H)
        print("| %s | %d | %.1f %% / %.1f %% | %.1f %% / %.1f %% | %.2f / %.2f (16 = 16+) | %.2f %% | %.2f |" % (
            s, k, 100 * sum(H0[:3]) / T, 100 * sum(H1[:3]) / T, 100 * sum(H0[:7]) / T, 100 * sum(H1[:7]) / T,
            mean(H0), mean(H1), 100 * moved / learned, drop / moved if moved else 0))
    print()
    print("Pooled histograms (LBD 0..16+), rec arms, no proof:\n")
    for s in "dc":
        H0 = [0] * 17
        H1 = [0] * 17
        for i in ids:
            r = R.get((i, s + "recN"))
            if r and "lbd" in r["diag"]:
                H0 = [a + int(b) for a, b in zip(H0, str(r["diag"]["lbd"]["raw"]).split(","))]
                H1 = [a + int(b) for a, b in zip(H1, str(r["diag"]["lbd"]["min"]).split(","))]
        print("- %s raw: %s\n- %s rec: %s" % (s, ",".join(map(str, H0)), s, ",".join(map(str, H1))))
    print()

    # backjump length under --cdcl
    print("## Backjump (cdcl-stats, no proof; per run: levels skipped below d-1 / resumes; under d the skip is the decision closure's)\n")
    print("| arm | runs | mean jump (pooled) | mean jump, median per instance | share of resumes that skip a level "
          "| paired instances: rec jumps further / shorter / same (mean per instance) |")
    print("|---|---|---|---|---|---|")
    for s, a in [(s, a) for s in "cd" for a in ("off", "offb", "rec")]:
        rs = [(i, R.get((i, s + a + "N"))) for i in ids]
        rs = [(i, r) for i, r in rs if r and r["cdcl"].get("resumes", 0) >= 100]
        S = sum(r["cdcl"]["skipped"] for _, r in rs)
        Rn = sum(r["cdcl"]["resumes"] for _, r in rs)
        F = sum(r["cdcl"]["far"] for _, r in rs)
        per = sorted(r["cdcl"]["skipped"] / r["cdcl"]["resumes"] for _, r in rs)
        pm = per[len(per) // 2] if per else float("nan")
        cmp = "-"
        if a != "off":
            g = l = e = 0
            for i, r in rs:
                o = R.get((i, s + "offN"))
                if not o or o["cdcl"].get("resumes", 0) < 100:
                    continue
                x = r["cdcl"]["skipped"] / r["cdcl"]["resumes"]
                y = o["cdcl"]["skipped"] / o["cdcl"]["resumes"]
                if abs(x - y) <= 0.01 * max(x, y, 1e-9):
                    e += 1
                elif x > y:
                    g += 1
                else:
                    l += 1
            cmp = "%d / %d / %d" % (g, l, e)
        print("| %s%s | %d | %.3f | %.3f | %.1f %% | %s |" % (s, a, len(rs), S / Rn if Rn else 0, pm,
                                                            100 * F / Rn if Rn else 0, cmp))
    print()


if __name__ == "__main__":
    main(sys.argv)
