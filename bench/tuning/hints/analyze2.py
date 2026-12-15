#!/usr/bin/env python3
"""agent-hints (D-0397): analyze.py restricted to the lines that matter, for large origins files.
Reads PREFIX.prof.lines (veripb-prof 636c884c, microseconds), keeps the records of rules that add a
constraint, and streams PREFIX.origins categorising only the ids those records name (the trace
categories split by the propagator the origin names, as analyze.py does).
  analyze2.py PREFIX [--top N]
"""
import sys
import numpy as np
import importlib.util
import os

_here = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("hints_analyze", os.path.join(_here, "analyze.py"))
_an = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_an)
KINDS, ADDS, REC, category = _an.KINDS, _an.ADDS, _an.REC, _an.category


def main():
    argv = sys.argv[1:]
    top = 30
    if "--top" in argv:
        j = argv.index("--top"); top = int(argv[j + 1]); del argv[j:j + 2]
    prefix = argv[0]
    recs = np.fromfile(prefix + ".prof.lines", dtype=REC)
    us = recs["ns"].astype(np.float64)
    kind = recs["kind"].astype(np.int64)
    total = us.sum()
    print(f"rules {len(recs)}  rule time {total * 1e-6:.1f} s")
    for k in np.unique(kind):
        m = kind == k
        print(f"  {KINDS[k]}\t{m.sum()}\t{us[m].sum() * 1e-6:.1f} s\t{us[m].sum() / total:.3f}")
    adds = np.isin(kind, list(ADDS))
    cid = recs["db"].astype(np.int64) - 1
    ids = cid[adds]
    t_add = us[adds]
    k_add = kind[adds]
    n = int(ids.max()) + 2
    slot = np.full(n, -1, dtype=np.int64)
    slot[ids] = np.arange(len(ids))
    cat_of = np.full(len(ids), -1, dtype=np.int32)
    names, index = [], {}
    with open(prefix + ".origins", "rb") as f:
        for raw in f:
            tab = raw.find(b"\t")
            if tab < 0:
                continue
            try:
                i = int(raw[:tab])
            except ValueError:
                continue
            if i >= n:
                break
            s = slot[i]
            if s < 0:
                continue
            c = category(raw[tab + 1:].decode("utf-8", "replace").rstrip("\n"))
            j = index.get(c)
            if j is None:
                j = index[c] = len(names); names.append(c)
            cat_of[s] = j
    names.append("(no origin)")
    cat_of[cat_of < 0] = len(names) - 1
    key = k_add * len(names) + cat_of
    sums = np.bincount(key, weights=t_add, minlength=len(KINDS) * len(names))
    cnts = np.bincount(key, minlength=len(KINDS) * len(names))
    rows = [(sums[x], cnts[x], KINDS[x // len(names)], names[x % len(names)]) for x in np.nonzero(cnts)[0]]
    rows.sort(reverse=True)
    print("kind\tcategory\tlines\ts\tshare\tus_per_line")
    for s, c, k, nm in rows[:top]:
        print(f"{k}\t{nm}\t{c}\t{s * 1e-6:.1f}\t{s / total:.3f}\t{s / c:.1f}")


if __name__ == "__main__":
    main()
