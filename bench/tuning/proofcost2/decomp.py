#!/usr/bin/env python3
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). decomp.py DIR BUDGET: per instance, the proof run's extra samples over the
# no-proof run at the same node budget, by category of symbol (flat self samples, perf record -F 499).
import sys, os, re, collections
d, budget = sys.argv[1], sys.argv[2]
def cat(dso, sym):
    s = sym[4:] if sym[:4] in ('[.] ', '[k] ') else sym
    if sym.startswith('[k]') or dso.startswith('[kernel'): return 'kernel'
    if s.startswith('Baguette_proof.Text') or s.startswith('Baguette_proof.Lit') or s.startswith('Baguette_proof.Pol') or s.startswith('Baguette_proof.Opb'): return 'text'
    if s.startswith('Baguette_proof.Writer'): return 'writer'
    if s.startswith('Baguette_proof.Encoding') or s.startswith('Baguette_proof.Name_tbl'): return 'encoding'
    if s.startswith('Baguette_proof'): return 'proof_other'
    if s.startswith('Baguette_core.Justify'): return 'justify'
    if s.startswith('Baguette_core.Trace'): return 'trace'
    if s.startswith('Baguette_core.Explanation') or s.startswith('Baguette_core.Reason') or s.startswith('Baguette_core.Order_reason'): return 'explanation'
    if s.startswith('Baguette_core.Pb_analysis') or s.startswith('Baguette_core.Reduce') or s.startswith('Baguette_core.Ladder'): return 'pb_analysis'
    if s.startswith('Baguette_core.Retention') or s.startswith('Baguette_core.Learned'): return 'retention'
    if s.startswith('Baguette_core.Store'): return 'store'
    if s.startswith('Baguette_core.') : return 'core_other'
    if re.match(r'(caml_|do_some_marking|oldify|pool_|mark|sweep|major_|minor_|alloc_|try_update|ephe|compact|large_|mem_|caml)', s): return 'gc_runtime'
    if 'libc' in dso or s.startswith('__') or s in ('memcpy','memmove','write'): return 'libc'
    if s.startswith('Stdlib') or s.startswith('Camlinternal'): return 'stdlib'
    return 'other'
CATS = ['explanation','justify','trace','text','writer','encoding','proof_other','pb_analysis','retention','store','core_other','stdlib','gc_runtime','libc','kernel','other']
def load(f):
    c = collections.Counter()
    if not os.path.exists(f): return None
    for l in open(f):
        p = l.rstrip('\n').split('\t')
        if len(p) < 3: continue
        try: n = int(p[0])
        except: continue
        c[cat(p[1], p[2])] += n
    return c
def summ(f):
    r = {}
    if not os.path.exists(f): return r
    for kv in open(f).read().split():
        k, _, v = kv.partition('='); r[k] = v
    return r
def secs(w):
    p = w.split(':'); s = 0.0
    for x in p: s = s * 60 + float(x)
    return s
print('id\tfamily\tnodes_p\tnodes_n\tsame_out\twall_p\twall_n\tuser_p\tsys_p\tuser_n\tratio\tGB\tMlines\tMB_per_s\tklines_per_s\t' + '\t'.join('d_' + c for c in CATS))
for l in open(budget):
    c = l.rstrip('\n').split('\t'); id, fam = c[0], c[2]
    sp, sn = summ(f'{d}/{id}.proof.sum'), summ(f'{d}/{id}.noproof.sum')
    if not sp or not sn: continue
    P, N = load(f'{d}/{id}.proof.sym'), load(f'{d}/{id}.noproof.sym')
    wp, wn = secs(sp['wall']), secs(sn['wall'])
    gb = int(sp['pbp_bytes']) / 1e9; ml = int(sp['pbp_lines']) / 1e6
    row = [id, fam, sp.get('nodes',''), sn.get('nodes',''), 'yes' if sp.get('md5_out') == sn.get('md5_out') else 'NO',
           f'{wp:.1f}', f'{wn:.1f}', sp['user'], sp['sys'], sn['user'], f'{wp/max(wn,0.01):.2f}', f'{gb:.2f}', f'{ml:.2f}',
           f'{gb*1000/max(wp,0.01):.0f}', f'{ml*1000/max(wp,0.01):.0f}']
    if P and N:
        tp = sum(P.values()); tn = sum(N.values()); extra = tp - tn
        row += [f'{(P[k]-N[k])/max(tp,1)*100:.1f}' for k in CATS]
    print('\t'.join(row))
