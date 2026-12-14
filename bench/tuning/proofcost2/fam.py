#!/usr/bin/env python3
# agent-proofcost2 (D-0391). fam.py DECOMP.tsv [GC.tsv]: decomp.py's per-instance rows averaged by family, in D-0384
# section 1's columns: ratio (proof wall over no-proof wall at equal nodes, mean), extra (the proof run's extra samples,
# % of the proof run), expl (explanation, store, propagators' and stdlib code), justify, trace, write (text, writer,
# encoding, proof_other, libc), gc (runtime), kernel, MB/s and klines/s of proof. With GC.tsv (gcstat.py), the mean
# allocated words of the proof run over the run without proof.
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
h = rows[0]; ix = {k: i for i, k in enumerate(h)}
gc = {}
if len(sys.argv) > 2:
    for l in open(sys.argv[2]):
        p = l.split('\t')
        if p[0] != 'id': gc[p[0]] = p
fams = collections.OrderedDict()
for r in rows[1:]:
    if 'd_gc_runtime' not in ix or len(r) <= ix['d_gc_runtime']: continue
    fam = r[ix['family']].split('_', 1)[1]
    fams.setdefault(fam, []).append(r)
def f(r, k): return float(r[ix[k]])
cols = ['ratio', 'extra', 'expl', 'justify', 'trace', 'write', 'gc', 'kernel', 'MB/s', 'klines/s']
print('| family | n | ' + ' | '.join(cols) + (' | alloc ratio | promoted ratio |' if gc else ' |'))
print('|---|---|' + '---|' * len(cols) + ('---|---|' if gc else ''))
def line(name, rs):
    v = collections.defaultdict(float)
    for r in rs:
        d = {k[2:]: f(r, k) for k in h if k.startswith('d_')}
        v['ratio'] += f(r, 'ratio'); v['extra'] += sum(d.values())
        v['expl'] += d['explanation'] + d['store'] + d['core_other'] + d['stdlib'] + d['other'] + d['pb_analysis'] + d['retention']
        v['justify'] += d['justify']; v['trace'] += d['trace']
        v['write'] += d['text'] + d['writer'] + d['encoding'] + d['proof_other'] + d['libc']
        v['gc'] += d['gc_runtime']; v['kernel'] += d['kernel']
        v['MB/s'] += f(r, 'MB_per_s'); v['klines/s'] += f(r, 'klines_per_s')
    n = len(rs)
    s = f'| {name} | {n} | ' + ' | '.join(f'{v[c]/n:.2f}' if c == 'ratio' else (f'{v[c]/n:.0f}' if c in ('MB/s', 'klines/s') else f'{v[c]/n:.1f}') for c in cols) + ' |'
    if gc:
        a = [float(gc[r[0]][1]) for r in rs if r[0] in gc and gc[r[0]][1] != '-']
        p = [float(gc[r[0]][2]) for r in rs if r[0] in gc and gc[r[0]][2] != '-']
        s += (f' {sum(a)/len(a):.2f} |' if a else ' - |') + (f' {sum(p)/len(p):.2f} |' if p else ' - |')
    print(s)
allr = []
for fam, rs in sorted(fams.items(), key=lambda kv: -len(kv[1])):
    allr += rs
    if len(rs) >= 2: line(fam, rs)
single = [r for fam, rs in fams.items() if len(rs) == 1 for r in rs]
if single: line(f'{len(single)} other families, one instance each', single)
line('all', allr)
