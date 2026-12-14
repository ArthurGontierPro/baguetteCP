#!/usr/bin/env python3
# agent-proofcost2 (D-0391), section 4 (c): per instance of a gcc.sh arm directory, def (A) and the arm (B): exit code,
# memory stop or not, nodes, wall; the counts and the progress ratio on the instances refused in both.
import sys, os, glob, math, re
d = sys.argv[1]
def summ(f):
    r = {}
    if not os.path.exists(f): return r
    for kv in open(f).read().split():
        k, _, v = kv.partition('='); r[k] = v
    return r
MEM = re.compile(r'heap budget is exhausted|resident|Out_of_memory|allocation failure|Fatal error|will not fit', re.I)
def stop(prefix, s):
    if s.get('rc') == '137': return True
    try: err = open(prefix + '.err', errors='replace').read()
    except OSError: return False
    return s.get('rc') not in ('0', '124') and bool(MEM.search(err))
def secs(w):
    t = 0.0
    for x in w.split(':'): t = t * 60 + float(x)
    return t
na = nb = 0; prog = []; worse = []
for fa in sorted(glob.glob(f'{d}/*.A.r1.sum')):
    id = os.path.basename(fa)[:-len('.A.r1.sum')]
    a, b = summ(fa), summ(f'{d}/{id}.B.r1.sum')
    if not b: continue
    sa, sb = stop(fa[:-4], a), stop(f'{d}/{id}.B.r1', b)
    na += sa; nb += sb
    if sb and not sa: worse.append(id)
    pa = float(a['nodes']) if a.get('nodes') else secs(a['wall'])
    pb = float(b['nodes']) if b.get('nodes') else secs(b['wall'])
    kind = 'nodes' if a.get('nodes') and b.get('nodes') else 'secs'
    if sa and sb and pa > 0: prog.append(pb / pa)
    print('%-55s A rc=%-3s stop=%d %s=%-9g | B rc=%-3s stop=%d %g  rss %s/%s' % (id[:55], a['rc'], sa, kind, pa, b['rc'], sb, pb, a['rss_kb'], b['rss_kb']))
g = math.exp(sum(math.log(x) for x in prog) / len(prog)) if prog else float('nan')
print(f'memory stops: def {na}, arm {nb}; arm stops where def does not: {worse}; progress at refusal (both refused, {len(prog)}): {g:.3f}')
