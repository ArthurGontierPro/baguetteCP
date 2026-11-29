#!/usr/bin/env python3
"""D-0277: the hash-consing table by part, from a probe file's tpart/table/tread lines,
plus the live heap and the census kinds. usage: tparts.py PROBE.tsv [PROBE.tsv...]"""
import sys

for path in sys.argv[1:]:
    parts = {}
    kinds = {}
    tread = {}
    live = None
    hdr = None
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if f[0] == "tpart":
            hdr = f[1]
            parts[f[-3]] = (int(f[-2]), int(f[-1]))
        elif f[0] == "tread":
            tread[f[-2]] = int(f[-1])
        elif f[0] == "kind" and f[1].startswith("atnode"):
            kinds[f[4]] = int(f[5]) * 8 if len(f) > 5 else 0
        elif f[0] == "gc" and f[1].startswith("atnode") and f[4] == "live_words":
            live = int(f[5]) * 8
    print("==", path.split("/")[-1], hdr, "live MB", live and live // 10**6)
    top = sorted(kinds.items(), key=lambda kv: -kv[1])[:8]
    print("   kinds:", ", ".join("%s %d" % (k, v // 10**6) for k, v in top))
    tot = sum(b for (c, b) in parts.values())
    print("   table total MB %.1f" % (tot / 1e6))
    for k in sorted(parts, key=lambda k: -parts[k][1]):
        c, b = parts[k]
        print("   %-34s %12d %10.1f MB" % (k, c, b / 1e6))
    if tread:
        print("   tread:", tread)
