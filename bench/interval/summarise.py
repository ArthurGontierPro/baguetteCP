#!/usr/bin/env python3
"""D-0282: the report's tables from run.sh's results.tsv. Usage: summarise.py results.tsv"""

import collections
import sys

rows = []
with open(sys.argv[1]) as f:
    head = f.readline().rstrip("\n").split("\t")
    for line in f:
        rows.append(dict(zip(head, line.rstrip("\n").split("\t"))))

widths = sorted({int(r["w"]) for r in rows})

print("## verdicts: ok variants must be V, mutations R (one letter per width)\n")
cells = collections.OrderedDict()
for r in rows:
    k = (r["arm"], r["scenario"], r["links"], r["variant"])
    cells.setdefault(k, {})[int(r["w"])] = r["verdict"]
for k, v in cells.items():
    print(" ".join(k), "".join(v.get(w, "-") for w in widths))

print("\n## lines of the ok proof: mint / link / prop (prop_pol), per width\n")
for r in rows:
    if r["variant"] != "ok":
        continue
    if r["arm"] == "interval" and r["links"] != "rup":
        continue
    print(r["w"], r["arm"], r["scenario"], f"{r['mint']}/{r['link']}/{r['prop']}({r['prop_pol']})",
          r["opb_bytes"], r["pbp_bytes"], r["wall_s"], r["rss_kb"])

print("\n## mutations refused, and their wording\n")
words = collections.Counter()
bad = []
for r in rows:
    ok_variant = r["variant"] in ("ok", "nohole", "nopol")
    if ok_variant:
        continue
    words[(r["verdict"], r["wording"].split(" at ")[0])] += 1
for (v, wd), n in sorted(words.items()):
    print(v, n, wd)
