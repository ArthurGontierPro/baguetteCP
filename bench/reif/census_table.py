#!/usr/bin/env python3
"""D-0314 (agent-reif): the census read back.

    census_table.py [--list]

For every instance of /scratch/arthur/reif/census: is the .opb the same under bigm and under clauses
(Linear's reasons) at 300 nodes, and when it is not, which `stats:` counters of the two runs differ (clocks
and memory lines apart), and by how much the model shrinks. --list prints the affected instances' names."""
import glob, os, re, sys
from collections import Counter

W = '/scratch/arthur/reif/census'
CLOCK = re.compile(r'time|wall|cpu|second|rss|heap|bytes| MB|alloc|GC|minor|major|compact|words|peak', re.I)


def stats(path):
    d = {}
    try:
        for l in open(path, errors='replace'):
            if not l.startswith('stats:'):
                continue
            t = l.split()
            if len(t) < 3 or CLOCK.search(l):
                continue
            d.setdefault(t[1], []).append(' '.join(t[2:4]))
    except OSError:
        pass
    return d


rows = []
for f in sorted(glob.glob(W + '/*.tsv')):
    t = open(f).read().rstrip('\n').split('\t')
    if len(t) >= 15:
        rows.append(t)
held = set(l.split('\t')[0] for l in open('/cluster/arthur/baguette-results/reif/camp/heldout.lst') if l.strip() and not l.startswith('#'))
alist = set(l.strip() for l in open('/cluster/arthur/baguette-results/reif/camp/a_instances.lst') if l.strip())
aff = [r for r in rows if r[9] == 'DIFF']
if '--list' in sys.argv:
    for r in aff:
        if r[0] in held:
            print(r[0])
    sys.exit(0)
for name, S in (('held-out', held), ("D-0311's list", alist)):
    R = [r for r in rows if r[0] in S]
    A = [r for r in R if r[9] == 'DIFF']
    U = [r for r in R if r[9] == 'same']
    print('%s: %d instances, %d with a changed .opb, %d with the same .opb' % (name, len(R), len(A), len(U)))
    print('  same .opb: %d also the same .pbp, stdout and counters; others: %s' % (
        sum(1 for r in U if r[10] == r[11] == r[12] == 'same'),
        [r[0] for r in U if not (r[10] == r[11] == r[12] == 'same')]))
    print('  changed .opb: stdout the same in %d of %d; rc pairs %s' % (
        sum(1 for r in A if r[11] == 'same'), len(A), dict(Counter((r[1], r[2]) for r in A))))
    keys = Counter(); nodiff = 0
    for r in A:
        a, b = stats('%s/%s.bigm.err' % (W, r[0])), stats('%s/%s.clauses.err' % (W, r[0]))
        ks = sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k))
        if not ks:
            nodiff += 1
        for k in ks:
            keys[k] += 1
    print('  changed .opb: counters that differ (instances): %s; none differs on %d' % (dict(keys), nodiff))
    tb = sum(float(r[7]) for r in A); tc = sum(float(r[8]) for r in A)
    bb = sum(float(r[3]) for r in A); bc = sum(float(r[4]) for r in A)
    if A:
        ratios = sorted(float(r[8]) / max(float(r[7]), 1) for r in A if float(r[7]) > 0)
        print('  changed .opb: terms %.1f M -> %.1f M, bytes %.1f GB -> %.1f GB; per-instance term ratio median %.3f, min %.3f, max %.3f' % (
            tb / 1e6, tc / 1e6, bb / 1e9, bc / 1e9, ratios[len(ratios) // 2], ratios[0], ratios[-1]))
        print('  setup+300 nodes wall: bigm %.0f s, clauses %.0f s (sum over the changed)' % (sum(float(r[13]) for r in A), sum(float(r[14]) for r in A)))
