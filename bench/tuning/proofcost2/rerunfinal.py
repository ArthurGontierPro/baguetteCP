#!/usr/bin/env python3
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). rerunfinal.py OUTDIR: the reruns' rows (copied under OUTDIR/rows/<run>/), per run and tag the
# count of complete and VERIFIED answers, and the instances complete in any run.
import sys, os, glob, collections
out = sys.argv[1]
R = collections.defaultdict(dict)
for f in glob.glob(f'{out}/rows/*/*.row'):
    run = f.split('/')[-2][:2]  # rr, rn, rf
    for l in open(f):
        p = l.rstrip('\n').split('\t')
        if len(p) < 7: continue
        id, tag, status, verdict, ct, vb, summ = p[:7]
        kv = dict(x.split('=', 1) for x in summ.split() if '=' in x)
        R[id][f'{run}:{tag}'] = (status, verdict, ct, kv.get('wall', '-'))
keys = ['rf:old', 'rf:new', 'rr:old', 'rr:new', 'rn:new9']
comp = lambda v: v[0] in ('OPT', 'UNSAT') or (v[0] == 'SAT' and v[1] != '-')
for k in keys:
    n = sum(1 for r in R.values() if k in r)
    c = [i for i, r in R.items() if k in r and comp(r[k])]
    v = [i for i in c if R[i][k][1] == 'VERIFIED']
    to = [i for i in c if R[i][k][1] == 'TIMEOUT-CHECK']
    print(f'{k:8s} runs {n:3d}  complete {len(c):3d}  verified {len(v):3d}  check-timeout {len(to)}  other verdicts {collections.Counter(R[i][k][1] for i in c if R[i][k][1] not in ("VERIFIED","TIMEOUT-CHECK"))}')
print()
print('| instance | ' + ' | '.join(keys) + ' |')
print('|---|' + '---|' * len(keys))
for i in sorted(R):
    r = R[i]
    if not any(k in r and comp(r[k]) for k in keys): continue
    cells = []
    for k in keys:
        if k not in r: cells.append('-'); continue
        s, v, ct, w = r[k]
        if comp(r[k]):
            m, x = w.split(':') if ':' in w else ('0', w)
            cells.append(f'{s} {int(m)*60+float(x):.0f} s, {v} {ct} s')
        else:
            cells.append(s)
    print(f'| {i} | ' + ' | '.join(cells) + ' |')
