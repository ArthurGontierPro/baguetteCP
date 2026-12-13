#!/usr/bin/env python3
"""agent-checkcost (D-0386): where the checker's time goes on one proof.

  analyze.py PREFIX [ORIGINS] [--top N]

PREFIX.prof.lines is veripb-prof's record per executed rule (line u32, kind u8, time u32, database
length u32, 13 bytes); the time is in nanoseconds, or microseconds when PREFIX.prof.bin exists. A rule that adds a constraint adds it at id = database length - 1, which is
the @c<id> label baguette wrote on the line (checked on 2011_depot-placement_ts225_6), so ORIGINS,
BAGUETTE_PROOF_ORIGINS's "<id>\\t<origin>" file of the same run, ties each line to the code that wrote
it. Origins are reduced to a CATEGORY by replacing names and numbers (see [category]).
Prints the time by rule kind, by category within each kind, and the N costliest lines.
"""
import os
import re
import sys
from collections import defaultdict

import numpy as np

KINDS = ["rup-unhinted", "rup-hinted", "pol", "ia", "red", "del", "comment", "sol/soli", "obju",
         "conclusion/output/end", "header/f", "core", "set-level", "other"]
ADDS = {0, 1, 2, 3, 4, 7}
REC = np.dtype({"names": ["line", "kind", "ns", "db"], "formats": ["<u4", "u1", "<u4", "<u4"],
                "offsets": [0, 4, 5, 9], "itemsize": 13})

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*[0-9_][A-Za-z0-9_]*")
NUM = re.compile(r"[0-9]+")
RULES = [
    (re.compile(r"^trace: conflict from"), "trace: conflict line"),
    (re.compile(r"^trace: .*settled over"), "trace: pruning, settled over holes"),
    (re.compile(r"^trace: .*\\/.* from"), "trace: pruning, hole or gap claim"),
    (re.compile(r"^trace: "), "trace: pruning (bound claim)"),
    (re.compile(r"^bits trace: objective"), "bits trace: objective"),
    (re.compile(r"^bits trace: conflict"), "bits trace: conflict line"),
    (re.compile(r"^bits trace"), "bits trace: pruning"),
    (re.compile(r"1UIP learned clause"), "learned clause (1UIP, rup)"),
    (re.compile(r"learned PB row"), "learned PB row"),
    (re.compile(r"^PB analysis: the reason"), "PB analysis: a reason as a clause"),
    (re.compile(r"^PB analysis: the conflict"), "PB analysis: the conflict as a clause"),
    (re.compile(r"^PB analysis"), "PB analysis: other"),
    (re.compile(r"improving solution"), "solution (soli)"),
    (re.compile(r"objective (bridge|floor)"), "objective bound over bits"),
    (re.compile(r"^combine\("), "justify: combine (pol)"),
    (re.compile(r"^linear"), "justify: linear"),
    (re.compile(r"^clause\("), "justify: clause"),
    (re.compile(r"^channel "), "encoding: channel (red)"),
    (re.compile(r"^link "), "encoding: link"),
    (re.compile(r"^atom "), "encoding: atom"),
    (re.compile(r"^bridge "), "encoding: bridge"),
    (re.compile(r"^at-least-one"), "encoding: at-least-one"),
    (re.compile(r"^bound lines"), "encoding: bound lines"),
    (re.compile(r"root lemma"), "root lemma"),
]


def category(o):
    o = o.strip()
    for r, name in RULES:
        if r.search(o):
            return name
    n = NUM.sub("N", IDENT.sub("V", o))
    for sep in (":", "("):
        if sep in n[:48]:
            n = n.split(sep, 1)[0] + sep
            break
    return "other: " + " ".join(n.split()[:5])


def main():
    argv = sys.argv[1:]
    top = 15
    if "--top" in argv:
        j = argv.index("--top")
        top = int(argv[j + 1])
        del argv[j:j + 2]
    args = argv
    prefix = args[0]
    recs = np.fromfile(prefix + ".prof.lines", dtype=REC)
    ns = recs["ns"].astype(np.float64)
    # profcheck2.sh writes PREFIX.prof.bin, and its checker build (636c884c) writes microseconds.
    if os.path.exists(prefix + ".prof.bin"):
        ns *= 1000.0
    kind = recs["kind"].astype(np.int64)
    total = ns.sum()
    print(f"rules {len(recs)}  rule time {total * 1e-9:.1f} s")
    print("kind\tlines\ts\tshare\tmedian_us\tp99_us\tshare_of_kind_in_top1%_lines")
    for k in np.unique(kind):
        m = kind == k
        v = np.sort(ns[m])
        t = v.sum()
        n1 = max(1, len(v) // 100)
        print(f"{KINDS[k]}\t{m.sum()}\t{t * 1e-9:.1f}\t{t / total:.3f}\t{np.median(v) / 1e3:.1f}\t"
              f"{v[int(len(v) * 0.99)] / 1e3 if len(v) > 1 else v[0] / 1e3:.1f}\t{v[-n1:].sum() / max(t, 1):.3f}")
    cat_of_id = None
    names = []
    if len(args) > 1:
        ids, cats = [], []
        index = {}
        with open(args[1], "rb") as f:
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
                ids.append(int(i))
                cats.append(j)
        ids = np.array(ids, dtype=np.int64)
        cat_of_id = np.full(int(max(ids.max(), recs["db"].max())) + 2, -1, dtype=np.int32)
        cat_of_id[ids] = np.array(cats, dtype=np.int32)
        cid = recs["db"].astype(np.int64) - 1
        adds = np.isin(kind, list(ADDS))
        cat = np.where(adds, cat_of_id[np.clip(cid, 0, len(cat_of_id) - 1)], -2)
        names.append("(no origin: model row id or not written by fresh)")
        names.append("(adds nothing)")
        cat = np.where(cat == -1, len(names) - 2, cat)
        cat = np.where(cat == -2, len(names) - 1, cat)
        key = kind * len(names) + cat
        sums = np.bincount(key, weights=ns, minlength=len(KINDS) * len(names))
        cnts = np.bincount(key, minlength=len(KINDS) * len(names))
        rows = [(sums[x], cnts[x], KINDS[x // len(names)], names[x % len(names)])
                for x in np.nonzero(cnts)[0]]
        rows.sort(reverse=True)
        print("\nkind\tcategory\tlines\ts\tshare\tus_per_line")
        for s, c, k, n in rows[:40]:
            print(f"{k}\t{n}\t{c}\t{s * 1e-9:.1f}\t{s / total:.3f}\t{s / c / 1e3:.1f}")
    order = np.argsort(ns)[::-1][:top]
    print("\ncostliest lines: file_line kind ms id category")
    for x in order:
        cid = int(recs["db"][x]) - 1
        c = ""
        if cat_of_id is not None and kind[x] in ADDS and cid < len(cat_of_id) and cat_of_id[cid] >= 0:
            c = names[cat_of_id[cid]]
        print(f"{int(recs['line'][x]) + 1}\t{KINDS[kind[x]]}\t{ns[x] / 1e6:.1f}\t{cid if kind[x] in ADDS else '-'}\t{c}")


if __name__ == "__main__":
    main()
