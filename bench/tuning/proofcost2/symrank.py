#!/usr/bin/env python3
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). symrank.py DIR LIST [N]: mean over the instances of LIST of each symbol's extra samples
# (proof minus no proof) as a share of the proof run, and in how many instances it is over 1 %.
import sys, collections, os
d, lst = sys.argv[1], sys.argv[2]; n = int(sys.argv[3]) if len(sys.argv) > 3 else 60
def load(f):
    c = collections.Counter(); t = 0
    for x in open(f):
        p = x.rstrip('\n').split('\t')
        if len(p) < 3 or not p[0].isdigit(): continue
        c[p[2]] += int(p[0]); t += int(p[0])
    return c, t
S = collections.Counter(); over = collections.Counter(); k = 0
for id in open(lst).read().split():
    fp, fn = f'{d}/{id}.proof.sym', f'{d}/{id}.noproof.sym'
    if not (os.path.exists(fp) and os.path.exists(fn)): continue
    P, tp = load(fp); N, tn = load(fn)
    if tp < 1000: continue
    k += 1
    for s in set(P) | set(N):
        v = (P[s] - N[s]) / tp * 100
        S[s] += v
        if v > 1: over[s] += 1
print(f'# {k} instances')
for s, v in S.most_common(n):
    print(f'{v/k:6.2f}  {over[s]:3d}  {s[:110]}')
