#!/usr/bin/env python3
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). symdelta.py DIR ID [N]: the symbols with the largest extra samples (proof minus no proof),
# as a share of the proof run's samples.
import sys, collections
d, id = sys.argv[1], sys.argv[2]; n = int(sys.argv[3]) if len(sys.argv) > 3 else 40
def load(f):
    c = collections.Counter(); t = 0
    for x in open(f):
        p = x.rstrip('\n').split('\t')
        if len(p) < 3 or not p[0].isdigit(): continue
        c[p[2]] += int(p[0]); t += int(p[0])
    return c, t
P, tp = load(f'{d}/{id}.proof.sym'); N, tn = load(f'{d}/{id}.noproof.sym')
print(f'# {id}: proof {tp} samples, no proof {tn} ({tn/tp*100:.1f} %)')
for s in sorted(set(P) | set(N), key=lambda s: -(P[s] - N[s]))[:n]:
    print(f'{(P[s]-N[s])/tp*100:6.2f}  {P[s]/tp*100:6.2f}  {s[:110]}')
