#!/usr/bin/env python3
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). rerunsum.py ROWS...: per tag, how many runs completed (OPT, UNSAT, SAT on a satisfaction
# model) and how many of those were VERIFIED, with the instances that differ between tags.
import sys, collections
rows = collections.defaultdict(dict)
for f in sys.argv[1:]:
    for l in open(f):
        p = l.rstrip('\n').split('\t')
        if len(p) < 7: continue
        id, tag, status, verdict, ct, vb, summ = p[:7]
        kv = dict(x.split('=', 1) for x in summ.split() if '=' in x)
        rows[id][tag] = (status, verdict, ct, kv.get('wall', '-'), kv.get('nodes', '-'), kv.get('pbp_bytes', '0'))
tags = sorted({t for r in rows.values() for t in r})
for t in tags:
    comp = [i for i, r in rows.items() if t in r and r[t][0] in ('OPT', 'UNSAT', 'SAT') and r[t][1] != '-']
    ver = [i for i in comp if rows[i][t][1] == 'VERIFIED']
    n = sum(1 for r in rows.values() if t in r)
    st = collections.Counter(r[t][0] for r in rows.values() if t in r)
    vd = collections.Counter(rows[i][t][1] for i in comp)
    print(f'{t}: {n} runs, complete {len(comp)}, verified {len(ver)}; statuses {dict(st)}; verdicts {dict(vd)}')
print()
for i in sorted(rows):
    r = rows[i]
    if any(r[t][0] in ('OPT', 'UNSAT', 'SAT') for t in r):
        print(i[:55].ljust(55), '  '.join(f'{t}:{r[t][0]}/{r[t][1]}/check {r[t][2]}s/wall {r[t][3]}' for t in tags if t in r))
