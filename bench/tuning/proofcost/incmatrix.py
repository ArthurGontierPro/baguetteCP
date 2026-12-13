#!/usr/bin/env python3
# agent-proofcost (D-0384). incmatrix.py AGG...: a table of chosen functions' inclusive shares across profiles.
import sys, re
F = sys.argv[1].split(',')
files = sys.argv[2:]
print('%-28s ' % 'instance' + ' '.join('%7s' % f.split('.')[-1][:7] for f in F))
for fn in files:
    d = {}
    for l in open(fn):
        if l.startswith('#'): continue
        p = l.strip().split(None, 1)
        if len(p) == 2: d[p[1]] = float(p[0])
    if not d: continue
    print('%-28s ' % fn.split('/')[-1][:28] + ' '.join('%7.1f' % d.get(f, 0.0) for f in F))
