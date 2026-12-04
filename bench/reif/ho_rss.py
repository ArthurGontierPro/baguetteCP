#!/usr/bin/env python3
"""D-0314 (agent-reif): peak resident memory of the solver, clauses against bigm, on the held-out campaign
(the `TIME wall rss_kb` line of /usr/bin/time in NAME.ARM.time). Geometric mean of the ratio per mode, the
second bigm arm as the noise floor, and the instances where the ratio is furthest from 1."""
import glob, math, os, re
O = '/scratch/arthur/reif/ho/out'


def rss(n, a):
    try:
        m = re.search(r'TIME ([\d.]+) (\d+)', open('%s/%s.%s.time' % (O, n, a)).read())
        return int(m.group(2)) if m else None
    except OSError:
        return None


names = sorted(set(os.path.basename(f).rsplit('.', 2)[0] for f in glob.glob(O + '/*.offN.time')))
for mode in 'NP':
    for arm in ('offb', 'cl'):
        rs = []
        for n in names:
            a, b = rss(n, 'off' + mode), rss(n, arm + mode)
            if a and b:
                rs.append((b / a, n, a, b))
        g = math.exp(sum(math.log(r[0]) for r in rs) / len(rs))
        rs.sort()
        print('%s %s/off: n=%d geometric mean %.3f, median %.3f, min %.3f (%s), max %.3f (%s); above 1.10: %d, below 0.90: %d' % (
            mode, arm, len(rs), g, rs[len(rs) // 2][0], rs[0][0], rs[0][1], rs[-1][0], rs[-1][1],
            sum(1 for r in rs if r[0] > 1.10), sum(1 for r in rs if r[0] < 0.90)))
