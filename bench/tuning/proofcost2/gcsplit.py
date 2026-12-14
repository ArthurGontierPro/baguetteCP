#!/usr/bin/env python3
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). gcsplit.py DIR BUDGET: the runtime's extra samples (proof minus no proof), split.
import sys, os, re, collections
d, budget = sys.argv[1], sys.argv[2]
def k(sym):
    s = sym[4:]
    if re.match(r'(oldify|caml_empty_minor|caml_oldify|caml_minor|minor_)', s): return 'minor'
    if re.match(r'(do_some_marking|mark|caml_darken|ephe_mark|caml_mark)', s): return 'mark'
    if re.match(r'(pool_sweep|caml_sweep|sweep|large_)', s): return 'sweep'
    if re.match(r'(caml_shared_try_alloc|pool_|alloc_shared|caml_alloc_shr|try_update_object)', s): return 'promote_alloc'
    if re.match(r'(caml_|major_|alloc_)', s): return 'rt_other'
    return None
print('id\ttotal_p\tminor\tmark\tsweep\tpromote_alloc\trt_other')
for l in open(budget):
    id = l.split('\t')[0]
    acc = {}
    for m in ('proof', 'noproof'):
        f = f'{d}/{id}.{m}.sym'; c = collections.Counter(); t = 0
        if not os.path.exists(f): break
        for x in open(f):
            p = x.rstrip('\n').split('\t')
            if len(p) < 3 or not p[0].isdigit(): continue
            n = int(p[0]); t += n
            kk = k(p[2])
            if kk: c[kk] += n
        acc[m] = (t, c)
    if len(acc) < 2: continue
    tp, P = acc['proof']; tn, N = acc['noproof']
    print('\t'.join([id[:34], str(tp)] + [f'{(P[x]-N[x])/tp*100:.1f}' for x in ('minor','mark','sweep','promote_alloc','rt_other')]))
