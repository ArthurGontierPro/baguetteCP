#!/usr/bin/env python3
"""bench/gap/read_gap.py -- read a gap pass against the cached references (M25-gap-T1, D-0316).

    read_gap.py collect JOBS OUT.tsv [--limit S]     job outputs -> one table (run_gap.sh, run_refs.sh)
    read_gap.py refs REFS_DIR OUT.tsv                the four reference tables -> bench/gap/refs.tsv
    read_gap.py report DIR [--prev DIR] [--noproof DIR] [--refs FILE] [--families] [--tsv]

`collect` reads the files job.sh wrote for every line of JOBS (solver, arm, id, fzn, outdir) and
writes: id solver arm status time obj nodes fails rss_kb pbp_bytes check_s verdict. status is
OPT, UNSAT, SAT (complete only on a satisfaction problem), TIMEOUT, REFUSED (baguette exit 2, 3
or 5), MEM (killed by the cgroup or the address-space limit, or baguette's heap budget exhausted
during the search, which exits 0 with its incumbent) or ERROR. nodes and fails are the
solver's own counters: `%%%mzn-stat: nodes` and `failures` for Chuffed and Gecode, `stats: nodes`
and `stats: conflicts` for baguette. They do not count the same thing in the three solvers, so a
ratio between them is a first cut and never a measurement of the tree.

`report` prints one line per instance of DIR/results.tsv (a baguette pass) against refs.tsv:

  status      baguette's, and Chuffed's under the free search (C+ complete, C- not)
  t/Ch        time ratio to Chuffed free. `>x` is a lower bound (baguette not complete, Chuffed
              complete: the limit over Chuffed's time), `<x` an upper bound (the reverse)
  nodes/Ch    baguette's node count over Chuffed's, fails/Ch the same for conflicts
  cpn/Ch      cost per node ratio, (time / nodes) of baguette over Chuffed's
  t/Ge        time ratio to Gecode under the FIXED search (same search annotation, no learning),
              which is the per-node comparison of D-0169
  vs prev     with --prev: status change and time ratio against that earlier label
  DIAGNOSIS   the first cut, in this order:
    memory          REFUSED or MEM
    checker         (proof pass) complete, the proof not VERIFIED in the check limit
    proof overhead  (proof pass, with --noproof DIR) complete without proof and not with it, or
                    more than twice slower with it
    ahead           baguette complete and Chuffed not, or both complete and t/Ch <= 1.5
    more nodes      the gap is in the tree (search, learning or propagation strength): both
                    complete and nodes/Ch >= cpn/Ch; or baguette not complete after MORE nodes
                    than Chuffed needed; or neither complete, a worse objective, and cpn/Ch <= 3
    slower per node the gap is in the implementation: both complete and cpn/Ch > nodes/Ch; or
                    baguette not complete after FEWER nodes than Chuffed needed; or neither
                    complete, a worse objective, and cpn/Ch > 3
    both            both complete, nodes/Ch > 3 and cpn/Ch > 3
    no reference    Chuffed has no usable row (refused, error, no statistics)
    -               a guard or a codes instance: no reference is cached for it, read `vs prev`
    even            none of the above
  A diagnosis is where to look first. It is not an explanation (README.md, the protocol).

--families adds the table per family that LEDGER.md is built from. --tsv prints the instance
lines tab separated. Python 3.8+, standard library only.
"""
import collections
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TAIL = 4 << 20


def tail(path):
    try:
        with open(path, "rb") as f:
            f.seek(0, 2)
            n = f.tell()
            f.seek(max(0, n - TAIL))
            return f.read().decode("utf-8", errors="replace")
    except OSError:
        return ""


def meta(path):
    d = {}
    try:
        for l in open(path):
            k, _, v = l.rstrip("\n").partition("=")
            d[k] = v
    except OSError:
        pass
    return d


def stat_of(text, pat):
    m = None
    for m in re.finditer(pat, text, re.M):
        pass
    return m.group(1) if m else "-"


def parse_job(solver, arm, iid, fzn, outdir, limit):
    base = os.path.join(outdir, iid)
    m = meta(base + ".meta")
    if not m:
        return None
    try:
        sense, objname = open(fzn[:-4] + ".sense").read().split()[:2]
    except (OSError, ValueError):
        sense, objname = "sat", "-"
    out, err = tail(base + ".out"), tail(base + ".err")
    rc = int(m.get("rc", "1") or 1)
    wall = float(m.get("wall", "0") or 0)
    obj = "-"
    if sense != "sat":
        v = stat_of(out, r"^" + re.escape(objname) + r" = (-?\d+);")
        obj = "%s:%s" % (sense, v) if v != "-" else "-"
    if "=====UNSATISFIABLE=====" in out:
        st = "UNSAT"
    elif "==========" in out and sense != "sat":
        st = "OPT"
    elif sense == "sat" and "----------" in out:
        st = "SAT"
    elif solver == "baguette" and rc in (2, 3, 5):
        st = "REFUSED"
    elif solver == "baguette" and "the heap budget is exhausted" in err:
        st = "MEM"
    elif rc == 137 or re.search(r"bad_alloc|Out of memory|out of memory", err):
        st = "MEM"
    elif wall >= limit - 2 or rc == 124:
        st = "TIMEOUT"
    else:
        st = "ERROR"
    if solver == "baguette":
        nodes = stat_of(err, r"^stats: nodes\s+(\d+)")
        fails = stat_of(err, r"^stats: conflicts\s+(\d+)")
    else:
        nodes = stat_of(out, r"^%%%mzn-stat: nodes=(\d+)")
        fails = stat_of(out, r"^%%%mzn-stat: failures=(\d+)")
    verdict = "-"
    if arm == "proof":
        v = m.get("verdict", "")
        if v.startswith("s VERIFIED"):
            verdict = "VERIFIED"
        elif "error at" in v:
            verdict = "REJECTED"
        elif m.get("check_rc") in ("124", "137"):
            verdict = "TIMEOUT-CHECK"
        elif "check_rc" in m:
            verdict = "CHECK-ERROR"
        else:
            verdict = "NO-PROOF-FILE"
    return [iid, solver, arm, st, "%.3f" % wall, obj, nodes, fails, m.get("rss_kb", "-"),
            m.get("pbp_bytes", "-"), m.get("check_s", "-"), verdict]


def collect(jobs, dst, limit):
    n = 0
    with open(dst, "w") as f:
        f.write("# id\tsolver\tarm\tstatus\ttime\tobj\tnodes\tfails\trss_kb\tpbp_bytes\tcheck_s\tverdict\n")
        for l in open(jobs):
            p = l.rstrip("\n").split("\t")
            if len(p) < 5:
                continue
            r = parse_job(p[0], p[1], p[2], p[3], p[4], limit)
            if r:
                f.write("\t".join(r) + "\n")
                n += 1
    print("collect: %d rows -> %s" % (n, dst))


def load(path):
    rows = collections.OrderedDict()
    for l in open(path):
        if l.startswith("#") or not l.strip():
            continue
        p = l.rstrip("\n").split("\t")
        rows[(p[0], p[1], p[2])] = dict(zip(
            ["id", "solver", "arm", "status", "time", "obj", "nodes", "fails", "rss", "pbp", "check_s", "verdict"], p))
    return rows


def refs(refdir, dst):
    with open(dst, "w") as f:
        f.write("# bench/gap/refs.tsv: the reference solvers on core.lst, cached (run_refs.sh, D-0316)\n")
        f.write("# id\tsolver\tarm\tstatus\ttime\tobj\tnodes\tfails\trss_kb\tpbp_bytes\tcheck_s\tverdict\n")
        for name in ("chuffed-free", "chuffed-fixed", "gecode-free", "gecode-fixed"):
            p = os.path.join(refdir, name, "results.tsv")
            if os.path.exists(p):
                f.write("".join(l for l in open(p) if not l.startswith("#")))


def num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def done(r, kind):
    return r is not None and (r["status"] in ("OPT", "UNSAT") or (r["status"] == "SAT" and kind == "SAT"))


def objv(r):
    if r is None or ":" not in r["obj"]:
        return None
    return num(r["obj"].split(":")[1])


def worse(a, b, kind):
    """objective a strictly worse than b."""
    return a > b if kind == "MIN" else a < b


def fmt(x, bound=""):
    if x is None:
        return "-"
    return bound + ("%.2f" % x if x < 10 else "%.0f" % x)


def diagnose(kind, b, ch, limit, noproof=None, core=True):
    """(diagnosis, t_ratio, bound, nodes_ratio, fails_ratio, cpn_ratio) of one baguette row."""
    tb, nb, fb = num(b["time"]), num(b["nodes"]), num(b["fails"])
    bc = done(b, kind)
    tr = bound = nr = fr = cpn = None
    if ch is not None:
        tc, nc, fc = num(ch["time"]), num(ch["nodes"]), num(ch["fails"])
        cc = done(ch, kind)
        if nb and nc:
            nr = nb / nc
            cpn = (max(tb, 0.01) / nb) / (max(tc, 0.01) / nc)
        if fb and fc:
            fr = fb / fc
        if bc and cc:
            tr, bound = max(tb, 0.01) / max(tc, 0.01), ""
        elif cc:
            tr, bound = limit / max(tc, 0.01), ">"
        elif bc:
            tr, bound = max(tb, 0.01) / limit, "<"
    res = (tr, bound, nr, fr, cpn)
    if b["status"] in ("REFUSED", "MEM"):
        return ("memory",) + res
    if b["arm"] == "proof":
        if bc and b["verdict"] != "VERIFIED":
            return ("checker",) + res
        if noproof is not None and done(noproof, kind):
            tn = num(noproof["time"])
            if not bc or (tn and tb / max(tn, 0.01) > 2 and tb > 5):
                return ("proof overhead",) + res
    if ch is None and not core:
        return ("-",) + res
    if ch is None or ch["status"] in ("ERROR", "MEM", "REFUSED"):
        return ("no reference",) + res
    if bc and (not cc or tr <= 1.5):
        return ("ahead",) + res
    if bc and cc:
        if nr is None:
            return ("no reference",) + res
        if nr > 3 and cpn > 3:
            return ("both",) + res
        return ("more nodes" if nr >= cpn else "slower per node",) + res
    if cc:
        if nr is None:
            return ("no reference",) + res
        return ("more nodes" if nr >= 1 else "slower per node",) + res
    ob, oc = objv(b), objv(ch)
    if kind != "SAT" and oc is not None and (ob is None or worse(ob, oc, kind)):
        if cpn is None:
            return ("no reference",) + res
        return ("slower per node" if cpn > 3 else "more nodes",) + res
    return ("even",) + res


def read_lists():
    info = {}
    for name in ("core", "guard", "codes"):
        p = os.path.join(HERE, name + ".lst")
        if not os.path.exists(p):
            continue
        for l in open(p):
            if l.startswith("#") or not l.strip():
                continue
            q = l.rstrip("\n").split("\t")
            info[q[0]] = {"list": name, "family": q[1], "kind": q[2], "class": q[3]}
    return info


def gmean(xs):
    xs = [x for x in xs if x and x > 0]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else None


def report(argv):
    d = argv[0]

    def optv(name):
        return argv[argv.index(name) + 1] if name in argv else None

    def table(x):
        return load(x if os.path.isfile(x) else os.path.join(x, "results.tsv"))

    limit = float(optv("--limit") or 300)
    cur = table(d)
    prev = table(optv("--prev")) if optv("--prev") else {}
    nop = table(optv("--noproof")) if optv("--noproof") else {}
    R = load(optv("--refs") or os.path.join(HERE, "refs.tsv")) if os.path.exists(
        optv("--refs") or os.path.join(HERE, "refs.tsv")) else {}
    info = read_lists()
    tsv = "--tsv" in argv
    head = ["id", "list", "class", "status", "Ch", "time", "t/Ch", "nodes/Ch", "fails/Ch", "cpn/Ch", "t/Ge",
            "prev", "t/prev", "diagnosis"]
    lines, fam = [], collections.defaultdict(list)
    for (iid, solver, arm), b in cur.items():
        i = info.get(iid, {"list": "?", "family": "?", "kind": "SAT", "class": "?"})
        kind = i["kind"]
        ch = R.get((iid, "chuffed", "free"))
        ge = R.get((iid, "gecode", "fixed"))
        np_ = next((r for k, r in nop.items() if k[0] == iid), None)
        diag, tr, bound, nr, fr, cpn = diagnose(kind, b, ch, limit, np_, i["list"] == "core")
        tge = None
        if ge is not None and done(ge, kind) and done(b, kind):
            tge = max(num(b["time"]), 0.01) / max(num(ge["time"]), 0.01)
        p = next((r for k, r in prev.items() if k[0] == iid), None)
        pst, ptr = "-", None
        if p is not None:
            pst = "=" if p["status"] == b["status"] else p["status"] + ">"
            if done(p, kind) and done(b, kind):
                ptr = max(num(b["time"]), 0.01) / max(num(p["time"]), 0.01)
        st = b["status"] + ("" if b["verdict"] in ("-", "VERIFIED") else "/" + b["verdict"])
        lines.append([iid, i["list"], i["class"], st,
                      "-" if ch is None else ("C+" if done(ch, kind) else "C-"),
                      "%.1f" % num(b["time"]), fmt(tr, bound or ""), fmt(nr), fmt(fr), fmt(cpn), fmt(tge),
                      pst, fmt(ptr), diag])
        fam[(i["list"], i["family"])].append((i, b, ch, diag, tr, bound, nr, cpn))
    if tsv:
        print("\t".join(head))
        for l in lines:
            print("\t".join(l))
    else:
        w = [max(len(head[k]), max((len(l[k]) for l in lines), default=0)) for k in range(len(head))]
        print("  ".join(h.ljust(w[k]) for k, h in enumerate(head)))
        for l in lines:
            print("  ".join(c.ljust(w[k]) for k, c in enumerate(l)))
    for name in ("core", "guard", "codes"):
        rows = [l for l in lines if l[1] == name]
        if rows:
            c = collections.Counter(l[-1] for l in rows)
            comp = sum(1 for l in rows if l[3].split("/")[0] in ("OPT", "UNSAT") or
                       (l[3].split("/")[0] == "SAT" and info[l[0]]["kind"] == "SAT"))
            print("\n%s: %d instances, %d complete. %s" % (
                name, len(rows), comp, ", ".join("%s %d" % kv for kv in c.most_common())))
            if prev:
                ch_ = [l for l in rows if l[11] not in ("=", "-")]
                print("%s against the previous label: %d status changes%s" % (
                    name, len(ch_), "".join("\n  %s %s%s" % (l[0], l[11], l[3]) for l in ch_)))
    if "--families" in argv:
        print("\n# per family (core): family, classes, n, complete, Chuffed complete, gap, diagnosis")
        out = []
        for (lst, f), xs in fam.items():
            if lst != "core":
                continue
            ratios = [x[4] for x in xs if x[4] is not None and x[5] != "<"]
            g = gmean(ratios)
            lower = any(x[5] == ">" for x in xs)
            diags = collections.Counter(x[3] for x in xs)
            out.append((-(g or 0), f, "".join(sorted({x[0]["class"] for x in xs})), len(xs),
                        sum(1 for x in xs if done(x[1], x[0]["kind"])),
                        sum(1 for x in xs if done(x[2], x[0]["kind"])),
                        (">" if lower else "") + fmt(g) if g else "-",
                        ", ".join("%s %d" % kv for kv in diags.most_common())))
        for o in sorted(out):
            print("\t".join(str(c) for c in o[1:]))


def main(argv):
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    if argv[0] == "collect":
        lim = float(argv[argv.index("--limit") + 1]) if "--limit" in argv else 300.0
        collect(argv[1], argv[2], lim)
    elif argv[0] == "refs":
        refs(argv[1], argv[2])
    elif argv[0] == "report":
        report(argv[1:])
    else:
        sys.stderr.write("read_gap.py: unknown command %s\n" % argv[0])
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
