#!/usr/bin/env python3
# agent-proofcost2 (D-0391). mvsum.py DIR BUDGET: B (new) over A (old) per instance and by family, one paired round with
# proof at equal nodes: cycles, user time, peak RSS, .pbp bytes and lines, whether nodes and stdout agree.
import sys, os, collections, math
d, budget = sys.argv[1], sys.argv[2]
def summ(f):
    r = {}
    if not os.path.exists(f): return r
    for kv in open(f).read().split():
        k, _, v = kv.partition('='); r[k] = v
    return r
def pstat(f):
    r = {}
    if not os.path.exists(f): return r
    for l in open(f):
        p = l.strip().split(',')
        if len(p) > 3 and p[0].replace('.', '').isdigit(): r[p[2]] = float(p[0])
    return r
fam = collections.defaultdict(list); rows = []
print('%-46s %7s %6s %6s %6s %6s %6s %s' % ('instance', 'nodes', 'cyc', 'user', 'rss', 'bytes', 'lines', 'same'))
for l in open(budget):
    id = l.split('\t')[0]; f = l.split('\t')[2].split('_', 1)[1]
    a, b = summ(f'{d}/{id}.A.r1.sum'), summ(f'{d}/{id}.B.r1.sum')
    pa, pb = pstat(f'{d}/{id}.A.r1.pstat'), pstat(f'{d}/{id}.B.r1.pstat')
    if not a or not b or 'cycles:u' not in pa or 'cycles:u' not in pb: continue
    def r(x, y): return y / x if x > 0 else float('nan')
    v = [r(pa['cycles:u'], pb['cycles:u']), r(float(a['user']), float(b['user'])), r(float(a['rss_kb']), float(b['rss_kb'])),
         r(float(a['pbp_bytes']), float(b['pbp_bytes'])), r(float(a['pbp_lines']), float(b['pbp_lines']))]
    same = 'yes' if a['nodes'] == b['nodes'] and a['md5_out'] == b['md5_out'] else 'NO'
    print('%-46s %7s %6.3f %6.3f %6.3f %6.3f %6.3f %s' % (id[:46], b['nodes'], *v, same))
    fam[f].append(v); rows.append(v)
g = lambda xs: math.exp(sum(math.log(x) for x in xs if x == x and x > 0) / max(1, len([x for x in xs if x == x and x > 0])))
print('\nby family (geometric means): family n cycles user rss bytes lines')
for f, vs in sorted(fam.items(), key=lambda kv: -len(kv[1])):
    print('%-28s %2d ' % (f[:28], len(vs)) + ' '.join('%6.3f' % g([v[i] for v in vs]) for i in range(5)))
print('%-28s %2d ' % ('all', len(rows)) + ' '.join('%6.3f' % g([v[i] for v in rows]) for i in range(5)))
