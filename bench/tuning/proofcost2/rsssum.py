#!/usr/bin/env python3
# agent-proofcost2 (D-0391). rsssum.py DIR: geometric mean over the instances of B's peak RSS over A's (pairs.sh rounds,
# per instance the mean ratio over the rounds), and the largest.
import sys, glob, os, math, collections
d = sys.argv[1]; r = collections.defaultdict(list)
def summ(f):
    x = {}
    for kv in open(f).read().split():
        k, _, v = kv.partition('='); x[k] = v
    return x
for fa in glob.glob(f'{d}/*.A.r*.sum'):
    fb = fa.replace('.A.r', '.B.r')
    if not os.path.exists(fb): continue
    a, b = summ(fa), summ(fb)
    r[os.path.basename(fa).split('.A.r')[0]].append(float(b['rss_kb']) / float(a['rss_kb']))
v = {k: sum(x) / len(x) for k, x in r.items()}
g = math.exp(sum(math.log(x) for x in v.values()) / len(v))
mx = max(v.items(), key=lambda kv: kv[1])
print(f'{d}: peak RSS B/A geomean {g:.3f} over {len(v)} instances, largest {mx[1]:.3f} ({mx[0][:40]})')
