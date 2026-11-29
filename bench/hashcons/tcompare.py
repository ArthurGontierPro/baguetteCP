#!/usr/bin/env python3
"""D-0277: the table by part, side by side over several probe files (MB), plus live heap,
the expl.hashcons kind and the written-node count. usage: tcompare.py LABEL=FILE ..."""
import sys

cols = []
for a in sys.argv[1:]:
    lab, path = a.split("=", 1)
    parts, kinds, live = {}, {}, None
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if f[0] == "tpart":
            parts[f[-3]] = (int(f[-2]), int(f[-1]))
        elif f[0] == "kind" and len(f) > 5 and (f[1].startswith("atnode") or f[1] == "exit"):
            kinds[f[4]] = int(f[5]) * 8
        elif f[0] == "gc" and (f[1].startswith("atnode") or f[1] == "exit") and f[4] == "live_words":
            live = int(f[5]) * 8
    cols.append((lab, parts, kinds, live))

groups = [
    ("node blocks", lambda k: k.endswith(".node")),
    ("line blocks", lambda k: k.endswith(".line")),
    ("Combine summand cells", lambda k: k == "combine.cell"),
    ("Term (1, node) blocks", lambda k: k == "term.node1"),
    ("other Term blocks", lambda k: k in ("term.nodec", "term.row", "term.row.mrow", "term.thunk1", "term.thunkc", "term.other")),
    ("Rows, Defining, Linear_term", lambda k: k in ("rows", "defining", "lterm", "lterm.rec") or k.startswith("lterm.cited") or k.startswith("defining.")),
    ("Clause literal cells", lambda k: k == "clause.cell"),
    ("Clause literals (Lit.t + pbvar)", lambda k: k in ("clause.litrec", "clause.pbvar")),
    ("Weaken (block, cells, pairs)", lambda k: k in ("weaken", "weaken.cell", "weaken.pair")),
    ("Weaken literals (Lit.t + pbvar)", lambda k: k in ("weaken.litrec", "weaken.pbvar")),
    ("Linear/Resolve terms", lambda k: k.startswith("linear.") and not k.endswith((".node", ".line")) or k.startswith("resolve.") and not k.endswith((".node", ".line"))),
]
print("| part | " + " | ".join(c[0] for c in cols) + " |")
print("|---|" + "---|" * len(cols))
seen = set()
for name, pred in groups:
    row = []
    for lab, parts, kinds, live in cols:
        s = sum(b for k, (c, b) in parts.items() if pred(k) and not k.endswith(".n") and "distinct" not in k)
        row.append("%.0f" % (s / 1e6))
    for lab, parts, kinds, live in cols:
        for k in parts:
            if pred(k):
                seen.add(k)
    print("| %s | %s |" % (name, " | ".join(row)))
row = []
for lab, parts, kinds, live in cols:
    rest = sum(b for k, (c, b) in parts.items() if k not in seen and not k.endswith(".n") and "distinct" not in k and k != "combine.summands")
    row.append("%.0f" % (rest / 1e6))
print("| other | %s |" % " | ".join(row))
tot = []
nodes = []
per = []
for lab, parts, kinds, live in cols:
    t = sum(b for k, (c, b) in parts.items() if not k.endswith(".n") and "distinct" not in k)
    n = sum(c for k, (c, b) in parts.items() if k.endswith(".node"))
    tot.append("%.0f" % (t / 1e6))
    nodes.append("%d" % n)
    per.append("%d" % (t / n) if n else "-")
print("| **table, all parts** | %s |" % " | ".join(tot))
print("| written nodes in the table | %s |" % " | ".join(nodes))
print("| bytes per written node | %s |" % " | ".join(per))
print("| `expl.hashcons` kind (all the table reaches first) | %s |" % " | ".join("%.0f" % (c[2].get("expl.hashcons", 0) / 1e6) for c in cols))
print("| live heap | %s |" % " | ".join("%.0f" % (c[3] / 1e6) if c[3] else "-" for c in cols))
