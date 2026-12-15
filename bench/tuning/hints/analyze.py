#!/usr/bin/env python3
"""agent-hints (D-0397): where the checker's time goes on one proof, by the propagator that wrote
each trace line. D-0386's analyze.py (bench/tuning/checkcost/) with the trace categories split by
the propagator the origin names (BAGUETTE_PROOF_ORIGINS on a binary of D-0397: "trace: [<builtin>]
<claim> from N fact(s)" and "trace: conflict from N fact(s) [<builtin>]").

  analyze.py PREFIX [--top N] [--us]

PREFIX.prof.lines is veripb-prof's record per executed rule (line u32, kind u8, time u32, database
length u32); the build 636c884c writes MICROseconds (--us, the default here), D-0386's first build
nanoseconds (--ns). PREFIX.origins is the run's origins file.
"""
import re
import sys

import numpy as np

import importlib.util  # noqa: E402
import os  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "checkcost_analyze", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "checkcost", "analyze.py"))
_cc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_cc)
KINDS, ADDS, REC, base_category = _cc.KINDS, _cc.ADDS, _cc.REC, _cc.category

TR = re.compile(r"^trace: \[([^\]]*)\] (.*) from (\d+) fact")
TC = re.compile(r"^trace: conflict from (\d+) fact\(s\) \[([^\]]*)\]")


def category(o):
    o = o.strip()
    m = TR.match(o)
    if m:
        prop, claim, rest = m.group(1), m.group(2), o[m.end():]
        shape = "settled" if "settled over" in rest else ("hole/gap" if "\\/" in claim else "bound")
        return f"trace {shape} [{prop}]"
    m = TC.match(o)
    if m:
        return f"trace conflict [{m.group(2)}]"
    return base_category(o)


def main():
    argv = sys.argv[1:]
    top = 15
    scale = 1000.0
    if "--top" in argv:
        j = argv.index("--top"); top = int(argv[j + 1]); del argv[j:j + 2]
    if "--ns" in argv:
        argv.remove("--ns"); scale = 1.0
    if "--us" in argv:
        argv.remove("--us")
    prefix = argv[0]
    recs = np.fromfile(prefix + ".prof.lines", dtype=REC)
    ns = recs["ns"].astype(np.float64) * scale
    kind = recs["kind"].astype(np.int64)
    total = ns.sum()
    print(f"rules {len(recs)}  rule time {total * 1e-9:.1f} s")
    print("kind\tlines\ts\tshare\tmedian_us\tp99_us")
    for k in np.unique(kind):
        m = kind == k
        v = np.sort(ns[m])
        t = v.sum()
        print(f"{KINDS[k]}\t{m.sum()}\t{t * 1e-9:.1f}\t{t / total:.3f}\t{np.median(v) / 1e3:.1f}\t"
              f"{v[int(len(v) * 0.99)] / 1e3 if len(v) > 1 else v[0] / 1e3:.1f}")
    names, index, ids, cats = [], {}, [], []
    with open(prefix + ".origins", "rb") as f:
        for raw in f:
            try:
                i, o = raw.decode("utf-8", "replace").rstrip("\n").split("\t", 1)
            except ValueError:
                continue
            c = category(o)
            j = index.get(c)
            if j is None:
                j = index[c] = len(names)
                names.append(c)
            ids.append(int(i)); cats.append(j)
    ids = np.array(ids, dtype=np.int64)
    cat_of_id = np.full(int(max(ids.max(), recs["db"].max())) + 2, -1, dtype=np.int32)
    cat_of_id[ids] = np.array(cats, dtype=np.int32)
    cid = recs["db"].astype(np.int64) - 1
    adds = np.isin(kind, list(ADDS))
    cat = np.where(adds, cat_of_id[np.clip(cid, 0, len(cat_of_id) - 1)], -2)
    names.append("(no origin)"); names.append("(adds nothing)")
    cat = np.where(cat == -1, len(names) - 2, cat)
    cat = np.where(cat == -2, len(names) - 1, cat)
    key = kind * len(names) + cat
    sums = np.bincount(key, weights=ns, minlength=len(KINDS) * len(names))
    cnts = np.bincount(key, minlength=len(KINDS) * len(names))
    rows = [(sums[x], cnts[x], KINDS[x // len(names)], names[x % len(names)]) for x in np.nonzero(cnts)[0]]
    rows.sort(reverse=True)
    print("\nkind\tcategory\tlines\ts\tshare\tus_per_line")
    for s, c, k, n in rows[:30]:
        print(f"{k}\t{n}\t{c}\t{s * 1e-9:.1f}\t{s / total:.3f}\t{s / c / 1e3:.1f}")
    order = np.argsort(ns)[::-1][:top]
    print("\ncostliest lines: file_line kind ms id category")
    for x in order:
        c = int(recs["db"][x]) - 1
        n = names[cat_of_id[c]] if kind[x] in ADDS and 0 <= c < len(cat_of_id) and cat_of_id[c] >= 0 else ""
        print(f"{int(recs['line'][x]) + 1}\t{KINDS[kind[x]]}\t{ns[x] / 1e6:.1f}\t{c if kind[x] in ADDS else '-'}\t{n}")


if __name__ == "__main__":
    main()
