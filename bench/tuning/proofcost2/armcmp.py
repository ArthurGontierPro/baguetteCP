#!/usr/bin/env python3
# agent-proofcost2 (D-0391). armcmp.py BASE_DIR ARM_DIR... : per instance, each arm over the base arm (same node budget,
# runs of one batch each): cycles:u, user, peak RSS, promoted words, major collections, nodes and stdout agreement;
# the geometric mean over the instances present in every arm.
import sys, os, glob, math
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
def gc(f):
    r = {}
    if not os.path.exists(f): return r
    for l in open(f, errors='replace'):
        p = l.strip().split(': ')
        if len(p) == 2 and p[0] in ('promoted_words', 'major_collections', 'minor_collections', 'top_heap_words'):
            try: r[p[0]] = float(p[1])
            except ValueError: pass
    return r
base = sys.argv[1]; arms = sys.argv[2:]
mode = os.environ.get('MODE', 'proof')
ids = sorted(os.path.basename(f)[:-len(f'.{mode}.sum')] for f in glob.glob(f'{base}/*.{mode}.sum'))
acc = {a: [] for a in arms}
print('%-40s ' % 'instance' + ' '.join('%-34s' % os.path.basename(a) for a in arms))
for id in ids:
    b = summ(f'{base}/{id}.{mode}.sum'); pb = pstat(f'{base}/{id}.{mode}.pstat'); gb = gc(f'{base}/{id}.{mode}.err')
    cells = []
    for a in arms:
        s = summ(f'{a}/{id}.{mode}.sum'); ps = pstat(f'{a}/{id}.{mode}.pstat'); gs = gc(f'{a}/{id}.{mode}.err')
        if not s or 'cycles:u' not in ps or 'cycles:u' not in pb: cells.append('-'); continue
        v = (ps['cycles:u'] / pb['cycles:u'], float(s['user']) / float(b['user']), float(s['rss_kb']) / float(b['rss_kb']),
             gs.get('promoted_words', 0) / max(1, gb.get('promoted_words', 1)), gs.get('major_collections', 0) / max(1, gb.get('major_collections', 1)))
        same = s.get('nodes') == b.get('nodes') and s.get('md5_out') == b.get('md5_out')
        acc[a].append(v)
        cells.append('c%.3f u%.3f m%.2f p%.2f M%.2f%s' % (*v, '' if same else ' DIFF'))
    print('%-40s ' % id[:40] + ' '.join('%-34s' % c for c in cells))
g = lambda xs: math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float('nan')
print('%-40s ' % 'geomean' + ' '.join('%-34s' % ('c%.3f u%.3f m%.2f p%.2f M%.2f n%d' % (*(g([v[i] for v in acc[a] if v[i] > 0]) for i in range(5)), len(acc[a]))) for a in arms))
