#!/usr/bin/env python3
"""Summarise a D-0275 probe file at its last probe point (or the tag given).
usage: psum.py FILE [TAG] [--shapes]"""
import sys, collections
f = sys.argv[1]
want = sys.argv[2] if len(sys.argv) > 2 and not sys.argv[2].startswith('-') else None
shapes = '--shapes' in sys.argv
rows = [l.rstrip('\n').split('\t') for l in open(f)]
tags = [r[1] for r in rows if r[0] == 'phase']
tag = want or (tags[-1] if tags else None)
live = 0
kinds = []
for r in rows:
    if len(r) < 2 or r[1] != tag:
        continue
    if r[0] == 'gc' and r[4] == 'live_words':
        live = int(r[5]) * 8
    if r[0] == 'kind':
        kinds.append((r[4], int(r[5]) * 8))
print(f"{f}  probe={tag}  live={live/1e6:.0f} MB")
kinds.sort(key=lambda x: -x[1])
print("  kinds: " + ", ".join(f"{k}={v/1e6:.0f}MB" for k, v in kinds[:8]))
ent = []
for r in rows:
    if r[0] == 'entries' and r[1] == tag:
        d = dict(x.split('=', 1) for x in r[5:])
        ent.append((r[4], d))
ent.sort(key=lambda x: -int(x[1]['bytes']))
tot = sum(int(d['bytes']) for _, d in ent)
print(f"  trail entries: {sum(int(d['n']) for _,d in ent)}  bytes={tot/1e6:.0f} MB")
parts = collections.defaultdict(dict)
for r in rows:
    if r[0] == 'epart' and r[1] == tag:
        parts[r[4]][r[5]] = (int(r[6]), int(r[7]))
sh = collections.defaultdict(list)
for r in rows:
    if r[0] == 'eshape' and r[1] == tag:
        sh[(r[4], r[5])].append((r[6], int(r[7]), int(r[8])))
for name, d in ent[:8]:
    b = int(d['bytes'])
    if b < tot * 0.01 and b < 50e6:
        continue
    print(f"  {name:22s} n={d['n']:>9s} {b/1e6:8.0f} MB mean={d['mean']:>7s} max={d['max']:>8s} "
          f"def={d['deferred']} forced={d['forced']} rel={d['released']} inner={d['with_inner']} "
          f"bulk={d['bulk']} later={d['later']} hist={d['hist']}")
    for p, (w, m) in sorted(parts[name].items(), key=lambda x: -x[1][0]):
        print(f"      {p:10s} {w/1e6:9.1f} MB  mean {m}")
        if shapes:
            for s, n, by in sh[(name, p)][:4]:
                print(f"          {s:14s} n={n} {by/1e6:.1f} MB")
