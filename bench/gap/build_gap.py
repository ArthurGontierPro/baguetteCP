#!/usr/bin/env python3
"""bench/gap/build_gap.py -- the gap table (M25-gap-T1, D-0316).

    python3 -I bench/gap/build_gap.py [--root CHECKOUT] [--results DIR] [--archive DIR] [--out DIR]

Reads the recorded Challenge tables (nothing is run) and writes, in --out (default bench/gap):

  gap.tsv      one row per Challenge instance that is NOT in bench/tuning/heldout.lst
  SUMMARY.md   the counts per class, and per family

The sources, all at 1 200 s on the sixteen editions (paths relative to --results, default
/cluster/arthur/baguette-results):

  bn   baguette, free search, --no-proof      series4/tables/results_C.tsv        (D-0306)
  bp   baguette, free search, proof + veripb  series5/tables/results_A.tsv        (D-0310)
  bf   baguette, --fixed-search --no-proof    series-20261128/results_D.tsv       (D-0266)
  ch   Chuffed -f                             readme/free-d0281/results_H.tsv     (D-0281)
  gcs  GCS -f, with proof                     readme/free-d0281/results_G.tsv     (D-0281)
  off  the best official entrant of the fd and free categories (one thread), from
       <archive>/results/<YEAR>.json, joined on the `idx` column of bench/challenge/<YEAR>.lst

The rows are compare_run.sh's: id solver status wall_s objective nsols fzn opb pbp verdict check_s
detail. COMPLETE means OPT, UNSAT, or SAT on a satisfaction problem. Times are solve wall times
without the flatten.

THE CLASSES are flags computed from these columns alone, an instance can carry several:

  A  Chuffed complete in under 60 s and baguette (bn) not complete in 1 200 s
  B  both complete, baguette (bn) more than 10 times slower than Chuffed
  C  baguette complete without proof (bn) and not complete with proof (bp)
  D  baguette complete with proof (bp) and the proof not VERIFIED within the hour
  E  baguette REFUSED (the encoding or the heap budget) in bn or in bp
  F  optimisation, bn not complete, Chuffed holds a better objective at the limit (or holds one
     and bn none); Chuffed may be complete
  G  baguette ahead: bn complete and Chuffed not; or both complete and bn at least as fast; or
     neither complete and bn's objective strictly better (or bn holds one and Chuffed none)

The column `class` is the PRIMARY one, the first flag in the order E A B C D F G. Two residual
values close the partition: `s` (both complete, baguette slower by at most 10 times) and `n`
(nothing to compare: neither complete with equal or no objectives, no Chuffed row, or an instance
that MiniZinc does not flatten for baguette in the series).

`gap` is the size used to rank: for A 1200 / Chuffed's time (a lower bound of the ratio), for B
the time ratio, for F the relative objective distance |bn - ch| / max(1, |ch|) (9.99 when bn
holds no solution), for C, D and E 1, for G, s and n 0. It ranks inside a class. Across classes
the ledger ranks by class first (bench/gap/README.md).

Python 3.8+, standard library only.
"""
import collections
import glob
import json
import os
import sys

ORDER = "EABCDFG"


def opt(argv, name, default):
    for i, a in enumerate(argv):
        if a == name and i + 1 < len(argv):
            return argv[i + 1]
    return default


def read_lists(root):
    inst = {}
    for f in sorted(glob.glob(os.path.join(root, "bench/challenge/20*.lst"))):
        for l in open(f):
            if l.startswith("#") or not l.strip():
                continue
            p = l.rstrip("\n").split("\t")
            inst[p[0]] = {"id": p[0], "model": p[1], "data": p[2], "idx": int(p[3]),
                          "family": p[4], "kind": p[5], "edition": p[0][:4]}
    return inst


def read_ids(path):
    return [l.split("\t")[0].strip() for l in open(path) if l.strip() and not l.startswith("#")]


def read_table(path, solver):
    """id -> row dict. A row of another solver name (the flatten failures are written under
    `baguette` in every table) is kept only when the instance has no row of `solver`."""
    rows = {}
    for l in open(path):
        p = l.rstrip("\n").split("\t")
        if len(p) < 10 or p[0].startswith("DONE"):
            continue
        p += [""] * (12 - len(p))
        r = {"status": p[2], "time": p[3], "obj": p[4], "nsols": p[5], "verdict": p[9],
             "check": p[10], "detail": p[11]}
        if p[1] == solver or p[0] not in rows:
            rows[p[0]] = r
    return rows


def objval(o):
    if not o or ":" not in o:
        return None
    v = o.split(":", 1)[1]
    try:
        return int(v)
    except ValueError:
        try:
            return float(v)
        except ValueError:
            return None


def complete(r, kind):
    return r is not None and (r["status"] in ("OPT", "UNSAT") or (r["status"] == "SAT" and kind == "SAT"))


def ftime(r):
    try:
        return float(r["time"])
    except (TypeError, ValueError):
        return None


def better(a, b, kind):
    """a strictly better than b as an objective of a MIN or MAX problem."""
    return a < b if kind == "MIN" else a > b


def official_best(archive, inst):
    """id -> (solver, status, seconds, objective) of the best one-thread official entrant."""
    best = {}
    by_year = collections.defaultdict(dict)
    for i in inst.values():
        by_year[i["edition"]][i["idx"]] = i
    for year, rows in by_year.items():
        path = os.path.join(archive, "results", year + ".json")
        if not os.path.exists(path):
            continue
        R = json.load(open(path))["results"]
        secs = int(year) <= 2012
        for idx, i in rows.items():
            top = None
            for s, name in enumerate(R["solvers"]):
                if not (name.endswith("-fd") or name.endswith("-free")):
                    continue
                st = str(R["results"][s][idx]).strip()
                t = str(R["times"][s][idx]).strip()
                try:
                    t = float(t) * (1.0 if secs else 0.001)
                except ValueError:
                    t = 1200.0
                o = R["objectives"][s][idx]
                try:
                    o = int(str(o).strip())
                except ValueError:
                    try:
                        o = float(str(o).strip())
                    except ValueError:
                        o = None
                if st in ("SC", "C", "UC") or (st == "S" and i["kind"] == "SAT"):
                    key = (2, 0, -t)
                elif st == "S" and o is not None:
                    key = (1, -o if i["kind"] == "MIN" else o, -t)
                else:
                    continue
                if top is None or key > top[0]:
                    top = (key, name, st, t, o)
            if top:
                best[i["id"]] = top[1:]
    return best


def classify(kind, bn, bp, ch):
    """(flags, primary, gap, ratio)."""
    flags = set()
    ratio = None
    if bn is None or bn["status"] == "FLATTEN-FAIL":
        return "-", "n", 0.0, None
    bn_c, bp_c, ch_c = complete(bn, kind), complete(bp, kind), complete(ch, kind)
    tb, tc = ftime(bn) if bn else None, ftime(ch) if ch else None
    ob, oc = objval(bn["obj"]) if bn else None, objval(ch["obj"]) if ch else None
    sizes = {}
    if any(r is not None and r["status"] == "REFUSED" for r in (bn, bp)):
        flags.add("E")
        sizes["E"] = 1.0
    if ch_c and tc is not None and tc < 60 and not bn_c:
        flags.add("A")
        sizes["A"] = 1200.0 / max(tc, 0.01)
    if ch_c and bn_c and tb is not None and tc is not None:
        ratio = max(tb, 0.01) / max(tc, 0.01)
        if ratio > 10:
            flags.add("B")
            sizes["B"] = ratio
    if bn_c and not bp_c:
        flags.add("C")
        sizes["C"] = 1.0
    if bp_c and not (bp["verdict"] or "").startswith("VERIFIED"):
        flags.add("D")
        sizes["D"] = 1.0
    if kind != "SAT" and not bn_c and ch is not None and oc is not None:
        if ob is None:
            flags.add("F")
            sizes["F"] = 9.99
        elif better(oc, ob, kind):
            flags.add("F")
            sizes["F"] = min(9.99, abs(ob - oc) / max(1.0, abs(oc)))
    if ch is not None and ch["status"] != "FLATTEN-FAIL" and bn is not None:
        if bn_c and not ch_c:
            flags.add("G")
        elif bn_c and ch_c and ratio is not None and ratio <= 1.0:
            flags.add("G")
        elif not bn_c and not ch_c and kind != "SAT" and ob is not None and (oc is None or better(ob, oc, kind)):
            flags.add("G")
    primary = next((c for c in ORDER if c in flags), None)
    if primary is None:
        primary = "s" if (bn_c and ch_c) else "n"
    return "".join(c for c in ORDER if c in flags) or "-", primary, sizes.get(primary, 0.0), ratio


COLS = ["id", "family", "edition", "kind", "tuning", "family_in_heldout",
        "bn_status", "bn_time", "bn_obj",
        "bp_status", "bp_time", "bp_obj", "bp_verdict", "bp_check_s",
        "bf_status", "bf_time", "bf_obj",
        "ch_status", "ch_time", "ch_obj",
        "gcs_status", "gcs_time", "gcs_obj", "gcs_verdict",
        "off_solver", "off_status", "off_time", "off_obj",
        "class", "flags", "gap", "ratio_bn_ch", "bn_detail"]


def cell(r, k):
    return "-" if r is None or r.get(k) in (None, "") else str(r[k])


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    root = opt(argv, "--root", os.path.dirname(os.path.dirname(here)))
    res = opt(argv, "--results", "/cluster/arthur/baguette-results")
    archive = opt(argv, "--archive", os.path.join(res, "mznc-archive"))
    out = opt(argv, "--out", here)
    inst = read_lists(root)
    held = set(read_ids(os.path.join(root, "bench/tuning/heldout.lst")))
    tuning = set(read_ids(os.path.join(root, "bench/tuning/set.lst")))
    held_fam = {inst[i]["family"] for i in held}
    T = {
        "bn": read_table(os.path.join(res, "series4/tables/results_C.tsv"), "baguette"),
        "bp": read_table(os.path.join(res, "series5/tables/results_A.tsv"), "baguette"),
        "bf": read_table(os.path.join(res, "series-20261128/results_D.tsv"), "baguette"),
        "ch": read_table(os.path.join(res, "readme/free-d0281/results_H.tsv"), "chuffed"),
        "gcs": read_table(os.path.join(res, "readme/free-d0281/results_G.tsv"), "gcs"),
    }
    off = official_best(archive, inst)
    rows = []
    for i in sorted(inst.values(), key=lambda x: x["id"]):
        if i["id"] in held:
            continue
        r = {k: T[k].get(i["id"]) for k in T}
        flags, primary, gap, ratio = classify(i["kind"], r["bn"], r["bp"], r["ch"])
        o = off.get(i["id"])
        det = (r["bn"] or {}).get("detail", "") if (r["bn"] or {}).get("status") == "REFUSED" else ""
        if not det and (r["bp"] or {}).get("status") == "REFUSED":
            det = "bp " + r["bp"]["detail"]
        rows.append([
            i["id"], i["family"], i["edition"], i["kind"],
            "1" if i["id"] in tuning else "0", "1" if i["family"] in held_fam else "0",
            cell(r["bn"], "status"), cell(r["bn"], "time"), cell(r["bn"], "obj"),
            cell(r["bp"], "status"), cell(r["bp"], "time"), cell(r["bp"], "obj"),
            cell(r["bp"], "verdict"), cell(r["bp"], "check"),
            cell(r["bf"], "status"), cell(r["bf"], "time"), cell(r["bf"], "obj"),
            cell(r["ch"], "status"), cell(r["ch"], "time"), cell(r["ch"], "obj"),
            cell(r["gcs"], "status"), cell(r["gcs"], "time"), cell(r["gcs"], "obj"), cell(r["gcs"], "verdict"),
            o[0] if o else "-", o[1] if o else "-", "%.1f" % o[2] if o else "-",
            str(o[3]) if o and o[3] is not None else "-",
            primary, flags, "%.2f" % gap, "%.2f" % ratio if ratio is not None else "-",
            det[:90].replace("\t", " ") or "-"])
    assert not held & {r[0] for r in rows}
    with open(os.path.join(out, "gap.tsv"), "w") as f:
        f.write("# bench/gap/build_gap.py (D-0316). Classes and columns: the script's docstring\n")
        f.write("# " + "\t".join(COLS) + "\n")
        for r in rows:
            f.write("\t".join(r) + "\n")
    ci = COLS.index("class")
    per = collections.Counter(r[ci] for r in rows)
    flagc = collections.Counter(c for r in rows for c in r[ci + 1] if c != "-")
    fam = collections.defaultdict(collections.Counter)
    for r in rows:
        fam[r[1]][r[ci]] += 1
    names = {"E": "refused or stopped on memory", "A": "Chuffed under 60 s, baguette not complete",
             "B": "both complete, baguette over 10 times slower", "C": "complete without proof, lost with proof",
             "D": "complete, not verified in the hour", "F": "worse objective than Chuffed at the limit",
             "G": "baguette ahead", "s": "both complete, baguette slower by at most 10 times",
             "n": "nothing to compare"}
    with open(os.path.join(out, "SUMMARY.md"), "w") as f:
        f.write("# The gap table in numbers (written by build_gap.py, do not edit)\n\n")
        f.write("%d Challenge instances outside `bench/tuning/heldout.lst`, %d families. " % (len(rows), len(fam)))
        f.write("%d of these families have no held-out instance.\n\n" % sum(1 for x in fam if x not in held_fam))
        f.write("| Class | Meaning | Primary | Carrying the flag |\n|---|---|---|---|\n")
        for c in ORDER + "sn":
            f.write("| %s | %s | %d | %s |\n" % (c, names[c], per[c], flagc[c] if c in ORDER else "-"))
        f.write("\nA to F together: %d instances with a gap, G %d, s %d, n %d.\n\n" % (
            sum(per[c] for c in "EABCDF"), per["G"], per["s"], per["n"]))
        f.write("## Per family (primary class)\n\n| Family | n | E | A | B | C | D | F | G | s | n |\n")
        f.write("|---|---|---|---|---|---|---|---|---|---|---|\n")
        for x in sorted(fam, key=lambda x: (-sum(fam[x][c] for c in "EABCDF"), x)):
            f.write("| %s%s | %d | %s |\n" % (x, "" if x in held_fam else " (*)", sum(fam[x].values()),
                                             " | ".join(str(fam[x][c] or "") for c in ORDER + "sn")))
        f.write("\n(*) a family with no instance in the held-out set.\n")
    print("rows %d" % len(rows), " ".join("%s=%d" % (c, per[c]) for c in ORDER + "sn"))


if __name__ == "__main__":
    main(sys.argv[1:])
