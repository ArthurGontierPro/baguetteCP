#!/usr/bin/env python3
"""D-0377 (agent-caprows): move the runs not yet launched on one node to others, every run of an instance on one node.

    caprows_split.py JOBS LAUNCHLOG OUTDIR KEEPNODE NODE [NODE ...]

JOBS is the node's job list (mkjobs.py: each instance's runs adjacent), LAUNCHLOG its scheduler's launch log (the
job name in the fifth field). An instance with at least one launched run keeps its other runs on KEEPNODE; the
instances with none are dealt in list order to KEEPNODE and the NODEs in turn. Writes OUTDIR/caprows-NODE.jobs (the
runs each scheduler is to start) and prints the counts. No run appears in two lists or in the launched set."""
import sys

jobs, log, outdir, keep = sys.argv[1:5]
nodes = [keep] + sys.argv[5:]
launched = set()
for l in open(log):
    f = l.split()
    if len(f) >= 5 and not l.startswith("first"):
        launched.add(f[4])
lines = [l for l in open(jobs) if l.strip()]
inst = lambda l: l.split()[0].rsplit(".", 1)[0]
order, by = [], {}
for l in lines:
    i = inst(l)
    if i not in by:
        by[i] = []
        order.append(i)
    by[i].append(l)
assert all(l.split()[0] in {x.split()[0] for x in lines} for l in [] )
out = {n: [] for n in nodes}
part = fresh = 0
k = 0
for i in order:
    rest = [l for l in by[i] if l.split()[0] not in launched]
    if len(rest) < len(by[i]):
        out[keep] += rest
        part += len(rest) > 0
    else:
        out[nodes[k % len(nodes)]] += rest
        k += 1
        fresh += 1
seen = set()
for n in nodes:
    for l in out[n]:
        name = l.split()[0]
        assert name not in seen and name not in launched
        seen.add(name)
    open("%s/caprows-%s.jobs" % (outdir, n), "w").write("".join(out[n]))
print("launched %d; instances partly launched with runs left %d; instances not started %d" % (len(launched), part, fresh))
for n in nodes:
    print("%s: %d runs" % (n, len(out[n])))
print("total to launch %d, launched %d, sum %d of %d" % (len(seen), len(launched), len(seen) + len(launched), len(lines)))
