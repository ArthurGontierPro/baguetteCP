#!/usr/bin/env python3
"""D-0275: the hash-consing table census of a probe file (last probe point): live heap, the
table kind, per constructor (entries, node bytes, tree bytes), the read counters.
usage: tsum.py FILE..."""
import sys
for f in sys.argv[1:]:
    rows = [l.rstrip('\n').split('\t') for l in open(f)]
    tags = [r[1] for r in rows if r[0] == 'phase']
    if not tags:
        print(f, 'empty'); continue
    tag = tags[-1]
    live = hc = 0
    tab = []
    rd = {}
    for r in rows:
        if len(r) < 2 or r[1] != tag:
            continue
        if r[0] == 'gc' and r[4] == 'live_words':
            live = int(r[5]) * 8
        if r[0] == 'kind' and r[4] == 'expl.hashcons':
            hc = int(r[5]) * 8
        if r[0] == 'table':
            d = dict(x.split('=', 1) for x in r[5:])
            tab.append((r[4], int(d['n']), int(d['node_bytes']), int(d['tree_bytes'])))
        if r[0] == 'tread':
            rd[r[4]] = int(r[5])
    n = sum(t[1] for t in tab); nb = sum(t[2] for t in tab); tb = sum(t[3] for t in tab)
    print(f"{f.split('/')[-3]}/{f.split('/')[-1][:-11]} {tag}: live {live/1e6:.0f} MB, table kind {hc/1e6:.0f} MB; "
          f"{n} nodes, node {nb/1e6:.0f} MB, tree {tb/1e6:.0f} MB ({tb/max(n,1):.0f} B/node)")
    for k, c, a, b in sorted(tab, key=lambda t: -t[3]):
        print(f"    {k:8s} n={c:9d} node {a/1e6:7.1f} MB  tree {b/1e6:8.1f} MB  ({b/max(c,1):.0f} B each)")
    print("    reads: " + ", ".join(f"{k}={v}" for k, v in rd.items()))
