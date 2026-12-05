#!/usr/bin/env python3
"""M21-memory-T6 (D-0334): the verdict of BAGUETTE_HEAP_READ=live by the rule of D-0334 section 4.

    analyse.py SET:OUT_DIR:FZN_DIR [SET:OUT_DIR:FZN_DIR ...]

SET is m (the 37 runs D-0326's `def` saw stopped by the heap budget), n (the other instances of
bench/gc/memory.lst, both modes) or h (the held-out sample, both modes). Runs are OUT_DIR/<id>.<set><arm><N|P> as
bench/heap2/job.sh writes them, arms def, defb (the noise floor) and live.

Per run: complete (an optimum, UNSAT, or a satisfaction problem's solution, as the solver claims it); memory stop
(the heap budget, the resident reading of D-0308, the encoding estimate); death (the runtime died: `Fatal error`,
an uncaught Out_of_memory, rc 137); the last objective printed; nodes; peak RSS; full collections forced.

X against def on one instance and mode: X wins when X is complete and def is not, or neither is complete and X has
a solution and def none, or both have an incumbent and X's is strictly better; def wins symmetrically. net = wins
minus losses. floor(S) = |net(defb against def on S)|.
"""
import math
import re
import sys
from collections import defaultdict

MEMSTOP = re.compile(r"heap budget is exhausted|more resident than at its start|encoding needs at least|"
                     r"an allocation failed \(Out_of_memory\)")
# at a line's start: the budget's own message names `Fatal error: allocation failure` inside a sentence
DEATH = re.compile(r"^Fatal error", re.M)


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def sense_of(fzn):
    with open(fzn, "rb") as fh:
        fh.seek(0, 2)
        n = fh.tell()
        w = 65536
        while True:
            fh.seek(max(0, n - w))
            s = fh.read().decode(errors="replace")
            k = s.rfind("\nsolve")
            if k >= 0 or w >= n:
                break
            w *= 4
        if k >= 0:
            s = s[k + 1:]
    m = re.search(r"^solve\b.*?\b(minimize|maximize)\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", s, re.M | re.S)
    if not m:
        return "-", "-"
    return ("min" if m.group(1) == "minimize" else "max"), m.group(2)


def load(n, sense, objname):
    rc = int(rd(n + ".exit").strip() or -1)
    out, err = rd(n + ".stdout"), rd(n + ".stderr")
    lines = [x.strip() for x in out.splitlines()]
    nsols = sum(1 for x in lines if x == "----------")
    unsat = "=====UNSATISFIABLE=====" in lines
    done = "==========" in lines
    obj = None
    if objname != "-":
        pat = re.compile(r"^" + re.escape(objname) + r"\s*=\s*(-?\d+)\s*;")
        for x in lines:
            m = pat.match(x)
            if m:
                obj = int(m.group(1))
    complete = rc == 0 and ((unsat and nsols == 0) or (done and nsols > 0) or (sense == "-" and nsols > 0))
    death = rc in (137, -1) or bool(DEATH.search(err)) or (rc == 2 and "baguette:" not in err)
    memstop = bool(MEMSTOP.search(err))
    t = next((x.split() for x in rd(n + ".time").splitlines() if x.startswith("TIME ")), [])
    rss = int(t[4]) if len(t) >= 5 else None
    m = re.search(r"^stats: nodes\s+(\d+)", err, re.M) or re.search(r"^limit: .*?\bnodes=(\d+)", err, re.M)
    nodes = int(m.group(1)) if m else None
    m = re.search(r"^forced_major_collections: (\d+)", err, re.M)
    forced = int(m.group(1)) if m else None
    limit = (not complete) and (not memstop) and rc == 0 and "limit: reached time-limit" in err
    return dict(rc=rc, complete=complete, death=death, memstop=memstop, limit=limit, nsols=nsols, obj=obj,
                sense=sense, rss=rss, nodes=nodes, forced=forced)


def beats(a, b):
    """1 if run a is better than run b, -1 if worse, 0 otherwise (the record's definition of a win)"""
    if a["complete"] != b["complete"]:
        return 1 if a["complete"] else -1
    if a["complete"]:
        return 0
    sa, sb = a["nsols"] > 0, b["nsols"] > 0
    if sa != sb:
        return 1 if sa else -1
    if sa and a["obj"] is not None and b["obj"] is not None and a["obj"] != b["obj"]:
        better = a["obj"] < b["obj"] if a["sense"] == "min" else a["obj"] > b["obj"]
        return 1 if better else -1
    return 0


def gm(xs):
    xs = [x for x in xs if x and x > 0]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else None


def main():
    R = {}  # (set, id, mode) -> {arm: run}
    for spec in sys.argv[1:]:
        s, out, fzn = spec.split(":")
        import glob
        import os
        names = defaultdict(dict)
        for p in glob.glob(os.path.join(out, "*.done")):
            n = os.path.basename(p)[:-5]
            iid, tail = n.rsplit(".", 1)
            if not tail.startswith(s):
                continue
            arm, mode = tail[len(s):-1], tail[-1]
            names[(iid, mode)][arm] = os.path.join(out, n)
        for (iid, mode), arms in names.items():
            sense, objname = sense_of(os.path.join(fzn, iid + ".baguette.fzn"))
            R[(s, iid, mode)] = {a: load(p, sense, objname) for a, p in arms.items()}
    sets = sorted({k[0] for k in R})
    verdict = {}
    for S in sets + ["n+h"]:
        keys = [k for k in R if (k[0] == S or (S == "n+h" and k[0] in "nh")) and {"def", "defb", "live"} <= set(R[k])]
        if not keys:
            continue
        print(f"\n## set {S}: {len(keys)} instance x mode with all three arms")
        for mode in ("N", "P", "both"):
            ks = [k for k in keys if mode == "both" or k[2] == mode]
            if not ks:
                continue
            row = {}
            for a in ("def", "defb", "live"):
                rs = [R[k][a] for k in ks]
                row[a] = dict(complete=sum(r["complete"] for r in rs), memstop=sum(r["memstop"] for r in rs),
                              death=sum(r["death"] for r in rs), sols=sum(r["nsols"] > 0 for r in rs),
                              rss=gm([r["rss"] for r in rs]), forced=sum(r["forced"] or 0 for r in rs))
            net = {}
            for a in ("defb", "live"):
                w = sum(beats(R[k][a], R[k]["def"]) == 1 for k in ks)
                lo = sum(beats(R[k][a], R[k]["def"]) == -1 for k in ks)
                net[a] = (w, lo, w - lo)
            lost = [k for k in ks if R[k]["def"]["complete"] and R[k]["defb"]["complete"]
                    and not R[k]["live"]["complete"]]
            rnodes = gm([R[k]["live"]["nodes"] / R[k]["def"]["nodes"] for k in ks
                         if R[k]["live"]["limit"] and R[k]["def"]["limit"] and R[k]["def"]["nodes"]
                         and R[k]["live"]["nodes"] and R[k]["def"]["nodes"] >= 10])
            print(f"{mode}: " + "; ".join(
                f"{a} complete {row[a]['complete']} memstop {row[a]['memstop']} death {row[a]['death']} "
                f"with-solution {row[a]['sols']} rss-gm {row[a]['rss'] and row[a]['rss'] / 1048576:.2f} GiB "
                f"forced {row[a]['forced']}" for a in ("def", "defb", "live")))
            print(f"   net defb/def {net['defb'][0]}-{net['defb'][1]}={net['defb'][2]}, "
                  f"live/def {net['live'][0]}-{net['live'][1]}={net['live'][2]}; lost complete {len(lost)} "
                  f"{[k[1] + '.' + k[2] for k in lost]}; nodes live/def at the limit gm "
                  f"{rnodes if rnodes is None else round(rnodes, 3)}")
            if mode == "both":
                verdict[S] = dict(row=row, net=net, lost=lost)
            if S in ("m",) and mode == "both":
                for k in sorted(ks):
                    d, b, lv = R[k]["def"], R[k]["defb"], R[k]["live"]
                    f = lambda r: (f"{'C' if r['complete'] else ('M' if r['memstop'] else ('D' if r['death'] else 'L'))}"
                                   f" s{r['nsols']} o{r['obj']} n{r['nodes']} {r['rss'] and r['rss'] // 1048576}G")
                    print(f"   {k[1][:44]:44s} {k[2]} def[{f(d)}] defb[{f(b)}] live[{f(lv)}] f{lv['forced']}")
    # the rule
    deaths = sum(R[k]["live"]["death"] for k in R if "live" in R[k])
    ok_d = deaths == 0
    m = verdict.get("m")
    nh = verdict.get("n+h")
    ok_m = bool(m) and m["row"]["live"]["memstop"] < m["row"]["def"]["memstop"] \
        and m["net"]["live"][2] > abs(m["net"]["defb"][2])
    ok_n = bool(nh) and nh["net"]["live"][2] >= -max(1, abs(nh["net"]["defb"][2])) and not nh["lost"]
    print(f"\nrule: (d) deaths of live {deaths} -> {'holds' if ok_d else 'FAILS'}; "
          f"(m) {'holds' if ok_m else 'FAILS'}; (n) {'holds' if ok_n else 'FAILS'}; "
          f"(p) the model suites, checked apart. live {'PASSES' if ok_d and ok_m and ok_n else 'does not pass'} "
          f"(d), (m), (n)")


if __name__ == "__main__":
    main()
