#!/usr/bin/env python3
"""D-0275: per-propagator trail table, before and after, from probe files at equal nodes.
usage: ptable.py OLDFILE NEWFILE [MINMB]
Prints live heap and trail, then per propagator (entries, mean, max bytes; old -> new) for the
propagators holding at least MINMB (default 5) MB in either file."""
import sys


def load(f):
    rows = [l.rstrip('\n').split('\t') for l in open(f)]
    tags = [r[1] for r in rows if r[0] == 'phase']
    tag = tags[-1]
    live = 0
    trail = 0
    ent = {}
    nodes = None
    for r in rows:
        if len(r) < 2 or r[1] != tag:
            continue
        if len(r) > 3: nodes = r[3]
        if r[0] == 'gc' and r[4] == 'live_words':
            live = int(r[5]) * 8
        if r[0] == 'kind' and r[4] == 'store.trail':
            trail = int(r[5]) * 8
        if r[0] == 'entries':
            d = dict(x.split('=', 1) for x in r[5:])
            ent[r[4]] = d
    return tag, nodes, live, trail, ent


old, new = sys.argv[1], sys.argv[2]
minmb = float(sys.argv[3]) if len(sys.argv) > 3 else 5
to, no, lo, tro, eo = load(old)
tn, nn, ln, trn, en = load(new)
print(f"probe {to}/{tn} nodes {no}/{nn}: live {lo/1e6:.0f} -> {ln/1e6:.0f} MB, trail {tro/1e6:.0f} -> {trn/1e6:.0f} MB")
names = sorted(set(eo) | set(en), key=lambda k: -max(int(eo.get(k, {}).get('bytes', 0)), int(en.get(k, {}).get('bytes', 0))))
for k in names:
    a = eo.get(k, {})
    b = en.get(k, {})
    ba = int(a.get('bytes', 0)); bb = int(b.get('bytes', 0))
    if max(ba, bb) < minmb * 1e6:
        continue
    print(f"  {k:22s} n {a.get('n','-'):>8s} / {b.get('n','-'):>8s}  bytes {ba/1e6:8.1f} -> {bb/1e6:8.1f} MB"
          f"  mean {a.get('mean','-'):>8s} -> {b.get('mean','-'):>7s}  max {a.get('max','-'):>10s} -> {b.get('max','-'):>9s}")
