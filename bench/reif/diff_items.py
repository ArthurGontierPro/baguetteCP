#!/usr/bin/env python3
"""D-0314 (agent-reif): WHICH items differ between a kept differential-lane run and the reference.

    diff_items.py KEEPDIR REFDIR

KEEPDIR is the lane's --keep directory (run/<config>/<name>/obs), REFDIR bench/diff/reference (or
reference-debug): <config>/<name>.obs. An observation is one item per line, `class key value...`
(bench/diff/observe.py). Prints, per instance, the configurations that differ and the set of item keys that
differ, and a total by key. The lane itself names only the first differing item."""
import os, sys
from collections import Counter, defaultdict

keep, ref = sys.argv[1], sys.argv[2]


def items(path):
    d = {}
    n = 0
    for l in open(path, errors='replace'):
        l = l.rstrip('\n')
        t = l.split(' ', 2)
        if not t or not t[0]:
            continue
        if t[0] == 'out':
            n += 1
            d['stdout line %d' % n] = l
        elif t[0] in ('opb', 'pbp', 'rc'):
            d[t[0] + (' sha256' if t[0] != 'rc' else '')] = l
        elif len(t) >= 2:
            d[t[0] + ' ' + t[1]] = l
        else:
            d[t[0]] = l
    return d


per = defaultdict(lambda: defaultdict(list))
total = Counter()
runs = same = 0
for cfg in sorted(os.listdir(os.path.join(keep, 'run'))):
    for name in sorted(os.listdir(os.path.join(keep, 'run', cfg))):
        now = os.path.join(keep, 'run', cfg, name, 'obs')
        old = os.path.join(ref, cfg, name + '.obs')
        if not (os.path.exists(now) and os.path.exists(old)):
            continue
        runs += 1
        a, b = items(old), items(now)
        ks = sorted(k for k in set(a) & set(b) if a[k] != b[k])
        if not ks:
            same += 1
            continue
        key = []
        for k in ks:
            kk = 'stdout' if k.startswith('stdout line') else k
            if kk not in key:
                key.append(kk)
        for k in key:
            total[k] += 1
        per[name][tuple(key)].append(cfg)
print('%d runs compared, %d equal, %d differ' % (runs, same, runs - same))
print('items that differ, by number of runs: %s' % ', '.join('%s (%d)' % kv for kv in total.most_common()))
for name in sorted(per):
    for key, cfgs in sorted(per[name].items(), key=lambda x: -len(x[1])):
        print('%s: %d config(s) [%s]: %s' % (name, len(cfgs), ' '.join(cfgs), '; '.join(key)))
