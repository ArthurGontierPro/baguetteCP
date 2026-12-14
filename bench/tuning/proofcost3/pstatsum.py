#!/usr/bin/env python3
"""agent-proofcost3 (D-0393). pstatsum.py DIR: pstat.sh's rounds summed per instance, new over old: cycles:u,
instructions:u (perf stat), peak RSS (geometric mean of the rounds' ratios), and whether stdout, nodes, .opb and
.pbp md5 are the same in every pair (identity). Geometric means over the instances at the end."""
import glob, math, os, re, sys, collections
d = sys.argv[1]
def pst(p):
    out = {}
    try:
        for ln in open(p):
            f = ln.strip().split(',')
            if len(f) > 3 and f[0].replace('.', '').isdigit():
                out[f[2]] = float(f[0])
    except OSError:
        pass
    return out
def sm(p):
    try:
        return dict(x.split('=', 1) for x in open(p).read().split())
    except OSError:
        return {}
acc = collections.defaultdict(lambda: dict(co=0, cn=0, io=0, in_=0, rss=[], same=True, n=0))
for r in sorted(glob.glob(os.path.join(d, 'r*'))):
    for f in glob.glob(os.path.join(r, '*.old.sum')):
        i = os.path.basename(f)[:-8]
        so, sn = sm(f), sm(os.path.join(r, i + '.new.sum'))
        po, pn = pst(os.path.join(r, i + '.old.pstat')), pst(os.path.join(r, i + '.new.pstat'))
        if not sn or 'cycles:u' not in po or 'cycles:u' not in pn:
            continue
        a = acc[i]; a['n'] += 1
        a['co'] += po['cycles:u']; a['cn'] += pn['cycles:u']
        a['io'] += po['instructions:u']; a['in_'] += pn['instructions:u']
        if so.get('rss_kb') and sn.get('rss_kb'):
            a['rss'].append(float(sn['rss_kb']) / float(so['rss_kb']))
        for k in ('md5_out', 'nodes', 'md5_opb', 'md5_pbp', 'rc'):
            if so.get(k) != sn.get(k):
                a['same'] = False
g = lambda xs: math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float('nan')
C, I, R = [], [], []
print('instance\trounds\tcycles\tinstructions\tpeakRSS\tidentical')
for i in sorted(acc):
    a = acc[i]
    c, ins, rs = a['cn'] / a['co'], a['in_'] / a['io'], g(a['rss'])
    C.append(c); I.append(ins); R.append(rs)
    print(f"{i}\t{a['n']}\t{c:.3f}\t{ins:.3f}\t{rs:.3f}\t{a['same']}")
print(f"GEOMEAN {len(C)}\t\t{g(C):.3f}\t{g(I):.3f}\t{g(R):.3f}\tall identical: {all(acc[i]['same'] for i in acc)}")
