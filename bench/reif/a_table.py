#!/usr/bin/env python3
"""D-0314 (agent-reif): campaign A's table, one row per instance of D-0311's reified list.

    a_table.py [--md]

Reads /scratch/arthur/reif/runA/{bigm,clauses,rung}/NAME.{gen,chk}. Per arm: the solver's wall time (or
`limit` at 1 200 s), the model's size, the proof's size, veripb's verdict and time (3 600 s at most).
The summary counts, per arm, complete answers and answers verified within the hour."""
import os, sys

W = '/scratch/arthur/reif/' + os.environ.get('A_RUN', 'runA')
ARMS = ['bigm', 'clauses', 'rung']
names = [l.strip() for l in open('/cluster/arthur/baguette-results/reif/camp/a_instances.lst') if l.strip()]


def kv(path):
    d = {}
    try:
        for l in open(path, errors='replace'):
            if '=' in l:
                k, v = l.rstrip('\n').split('=', 1)
                d[k] = v
    except OSError:
        pass
    return d


def cell(n, a):
    g, c = kv('%s/%s/%s.gen' % (W, a, n)), kv('%s/%s/%s.chk' % (W, a, n))
    if not g:
        return None
    r = dict(rc=g.get('rc'), wall=float(g.get('wall', 0)), complete=g.get('complete') == '1',
             opb=int(g.get('opb_bytes', 0)), pbp=int(g.get('pbp_bytes', 0)), nodes=g.get('nodes'), conflicts=g.get('conflicts'),
             verdict='-', check=None)
    if r['complete'] and c:
        v = c.get('verdict', '')
        r['check'] = float(c.get('check_wall', 0))
        if 'VERIFIED' in v:
            r['verdict'] = 'VERIFIED'
        elif 'rror' in v:
            r['verdict'] = 'REJECTED'
        elif c.get('rc') == '124':
            r['verdict'] = 'limit'
        else:
            r['verdict'] = 'rc ' + c.get('rc', '?')
    return r


def fmt_solve(r):
    if r is None:
        return 'not run'
    if r['complete']:
        return '%.0f' % r['wall']
    return 'limit' if r['rc'] == '124' else 'rc %s (%.0f)' % (r['rc'], r['wall'])


def fmt_check(r):
    if r is None or not r['complete']:
        return '-'
    if r['verdict'] == 'VERIFIED':
        return '**%.0f**' % r['check']
    return r['verdict']


print('| instance | `.opb` MB bigm / clauses | solve s: bigm | clauses | rung | proof GB: bigm | clauses | rung | check s: bigm | clauses | rung |')
print('|---|---|---|---|---|---|---|---|---|---|---|')
S = {a: dict(complete=0, verified=0, rejected=0, limit=0) for a in ARMS}
both = []
for n in names:
    R = {a: cell(n, a) for a in ARMS}
    for a in ARMS:
        r = R[a]
        if r and r['complete']:
            S[a]['complete'] += 1
            S[a]['verified'] += r['verdict'] == 'VERIFIED'
            S[a]['rejected'] += r['verdict'] == 'REJECTED'
            S[a]['limit'] += r['verdict'] == 'limit'
    b, c = R['bigm'], R['clauses']
    if b and c and b['complete'] and c['complete']:
        both.append((n, b, c))
    print('| %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |' % (
        n, '%.0f / %.0f' % (b['opb'] / 1e6, c['opb'] / 1e6) if b and c else '-',
        fmt_solve(R['bigm']), fmt_solve(R['clauses']), fmt_solve(R['rung']),
        *['%.2f' % (R[a]['pbp'] / 1e9) if R[a] else '-' for a in ARMS],
        fmt_check(R['bigm']), fmt_check(R['clauses']), fmt_check(R['rung'])))
print()
for a in ARMS:
    print('%s: complete %d, verified within the hour %d, check at its limit %d, REJECTED %d' % (
        a, S[a]['complete'], S[a]['verified'], S[a]['limit'], S[a]['rejected']))
if both:
    import math
    rs = [c['wall'] / b['wall'] for _, b, c in both if b['wall'] > 0]
    print('both complete (bigm, clauses): %d instances; solve time ratio clauses/bigm, geometric mean %.3f; same proof size to 0.1 %% on %d' % (
        len(both), math.exp(sum(math.log(x) for x in rs) / len(rs)),
        sum(1 for _, b, c in both if abs(b['pbp'] - c['pbp']) <= 0.001 * max(b['pbp'], 1))))
    same_nodes = sum(1 for _, b, c in both if b['nodes'] == c['nodes'] and b['conflicts'] == c['conflicts'])
    print('both complete: the same nodes and conflicts on %d of %d' % (same_nodes, len(both)))
