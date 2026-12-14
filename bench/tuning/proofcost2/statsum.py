#!/usr/bin/env python3
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). statsum.py DIR: per instance, B/A of cycles:u, instructions:u (perf stat, PREFIX.pstat) and
# user time, summed over the rounds both sides finished, whether every round gave the same md5s and nodes, and the
# geometric mean of the ratios over the instances.
import sys, os, re, glob, math, collections
d = sys.argv[1]
def pstat(f):
    r = {}
    if not os.path.exists(f): return r
    for l in open(f):
        p = l.strip().split(',')
        if len(p) > 3 and p[0].replace('.', '').isdigit():
            r[p[2]] = float(p[0])
    return r
def summ(f):
    r = {}
    for kv in open(f).read().split():
        k, _, v = kv.partition('='); r[k] = v
    return r
ids = sorted({os.path.basename(f).split('.A.r')[0] for f in glob.glob(f'{d}/*.A.r*.sum')})
lc = []; li = []; lu = []
print('%-50s %2s %7s %7s %7s %s' % ('instance', 'n', 'cyc', 'ins', 'user', 'identical'))
for id in ids:
    a = collections.Counter(); b = collections.Counter(); n = 0; same = True
    for fa in glob.glob(f'{d}/{id}.A.r*.sum'):
        r = fa.split('.A.r')[1].split('.')[0]; fb = f'{d}/{id}.B.r{r}.sum'
        if not os.path.exists(fb): continue
        sa, sb = summ(fa), summ(fb)
        pa, pb = pstat(fa[:-4] + '.pstat'), pstat(fb[:-4] + '.pstat')
        if 'cycles:u' not in pa or 'cycles:u' not in pb: continue
        n += 1
        for k in ('cycles:u', 'instructions:u'): a[k] += pa[k]; b[k] += pb[k]
        a['user'] += float(sa['user']); b['user'] += float(sb['user'])
        if any(sa.get(k) != sb.get(k) for k in ('md5_out', 'md5_opb', 'md5_pbp', 'nodes')): same = False
    if n == 0: continue
    rc, ri, ru = b['cycles:u'] / a['cycles:u'], b['instructions:u'] / a['instructions:u'], b['user'] / a['user']
    lc.append(rc); li.append(ri); lu.append(ru)
    print('%-50s %2d %7.3f %7.3f %7.3f %s' % (id[:50], n, rc, ri, ru, 'yes' if same else 'NO'))
g = lambda l: math.exp(sum(math.log(x) for x in l) / len(l)) if l else float('nan')
print('geomean over %d instances: cycles %.3f, instructions %.3f, user %.3f' % (len(lc), g(lc), g(li), g(lu)))
