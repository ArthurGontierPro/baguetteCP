#!/usr/bin/env python3
"""agent-inverse (D-0396 section 4): the five criteria over the rows pair.sh wrote.
   decide.py DIR_S DIR_K DIR_K2   (each holding <id>.off.row and <id>.on.row)"""
import glob, os, statistics, sys

def wall(s):
    p = [float(x) for x in s.split(':')]
    return p[0] * 3600 + p[1] * 60 + p[2] if len(p) == 3 else p[0] * 60 + p[1]

def row(f):
    c = open(f).read().rstrip('\n').split('\t')
    st, verdict, ct = c[3].split(' ')
    npw, npn, npmd5, npdig = c[5].split(' ')
    kv = dict(x.split('=', 1) for x in c[6].split(' '))
    return dict(id=c[0], n=c[2], status=st, verdict=verdict, ct=None if ct == '-' else float(ct),
                dig=c[4], npwall=None if npw == '-' else wall(npw), npnodes=npn, npmd5=npmd5, npdig=npdig,
                rc=int(kv['rc']), wall=wall(kv['wall']), rss=int(kv['rss_kb']), nodes=kv['nodes'],
                bytes=int(kv['pbp_bytes']), out=kv['md5_out'])

def load(d):
    ids = sorted({os.path.basename(f).rsplit('.', 2)[0] for f in glob.glob(d + '/*.off.row')})
    return [(i, row(f'{d}/{i}.off.row'), row(f'{d}/{i}.on.row')) for i in ids if os.path.exists(f'{d}/{i}.on.row')]

def verified(r): return r['verdict'] == 'VERIFIED' and r['ct'] is not None and r['ct'] <= 3600
def complete(r, sense='min'): return r['status'] in ('OPT', 'UNSAT') or (r['status'] == 'SAT')

sets = dict(zip(['S', 'K', 'K2'], sys.argv[1:4]))
ok = {c: True for c in range(1, 6)}
for name, d in sets.items():
    rows = load(d)
    print(f'== {name}: {len(rows)} instances')
    if not rows: continue
    same = [i for i, a, b in rows if a['out'] == b['out'] and a['dig'] == b['dig'] and a['nodes'] == b['nodes']
            and a['npmd5'] == b['npmd5'] and a['npdig'] == b['npdig']]
    diff = [i for i, a, b in rows if i not in same]
    print(f'  1. same stdout and counters, proof and no-proof: {len(same)} of {len(rows)}; differing: {diff}')
    if diff: ok[1] = False
    refused = [i for i, a, b in rows if b['verdict'] not in ('VERIFIED', 'TIMEOUT-CHECK', '-')]
    print(f'  2. new arm verdicts other than VERIFIED or the check limit: {[(i, b["verdict"]) for i, a, b in rows if i in refused]}')
    if refused: ok[2] = False
    if name == 'S':
        cnt = lambda r: r['wall'] <= 1200 and complete(r) and verified(r)
        co = [i for i, a, b in rows if cnt(a)]; cn = [i for i, a, b in rows if cnt(b)]
        print(f'  3. complete within 1 200 s and verified within 3 600 s: main {len(co)} {co}, new {len(cn)} {cn}')
        if len(cn) < len(co) + 3: ok[3] = False
    else:
        lost = [i for i, a, b in rows if verified(a) and not verified(b)]
        both = [(a['ct'], b['ct']) for i, a, b in rows if verified(a) and verified(b)]
        so = sum(x for x, _ in both); sn = sum(y for _, y in both)
        print(f'  4. verified by main and not by new: {lost}; check time where both verify {sn:.0f} s / {so:.0f} s = {sn / so if so else float("nan"):.3f} ({len(both)} proofs)')
        if lost or (so and sn / so > 1.0): ok[4] = False
    wo = sum(a['wall'] for i, a, b in rows); wn = sum(b['wall'] for i, a, b in rows)
    med = statistics.median(b['rss'] / a['rss'] for i, a, b in rows)
    print(f'  5. solve time {wn:.0f} s / {wo:.0f} s = {wn / wo:.3f}; median peak RSS ratio {med:.3f}')
    if wn / wo > 1.05 or med > 1.10: ok[5] = False
    by = sum(b['bytes'] for i, a, b in rows) / max(1, sum(a['bytes'] for i, a, b in rows))
    print(f'     proof bytes new/old {by:.3f}')
    for i, a, b in rows:
        f = lambda r: f"{r['status']} {r['wall']:.0f}s {r['verdict']} {'-' if r['ct'] is None else '%.0f' % r['ct']}s {r['bytes'] / 1e9:.2f}GB {r['rss'] / 1e6:.2f}GB"
        print(f'     {i} N={a["n"]} nodes={a["nodes"]}/{b["nodes"]} | main {f(a)} | new {f(b)}')
print('criteria:', ' '.join(f'{c}:{"holds" if v else "FAILS"}' for c, v in ok.items()))
