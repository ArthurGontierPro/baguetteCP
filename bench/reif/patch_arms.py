#!/usr/bin/env python3
"""D-0314 (agent-reif): the second version of the campaigns' arms, after the rung piece (commit 3f01ea63).
Held-out: off and offb (bigm), cl (clauses, Linear's reasons), clr (clauses, rung reasons). Run once."""
T = '/cluster/arthur/baguette-results/reif/tools/'


def patch(name, pairs):
    s = open(T + name).read()
    for a, b in pairs:
        assert s.count(a) >= 1, (name, a)
        s = s.replace(a, b)
    open(T + name, 'w').write(s)


patch('ho_mkjobs.py', [
    ('        ("cl", "BAGUETTE_REIF_ROWS=clauses")]',
     '        ("cl", "BAGUETTE_REIF_ROWS=clauses,BAGUETTE_REIF_REASON=bound"),\n'
     '        ("clr", "BAGUETTE_REIF_ROWS=clauses,BAGUETTE_REIF_REASON=rung")]'),
])
patch('ho_analyse.py', [
    ('ARMS = ["off", "offb", "cl"]', 'ARMS = ["off", "offb", "cl", "clr"]'),
    ('NAMES = {"off": "off", "offb": "off-b", "cl": "cl"}',
     'NAMES = {"off": "bigm", "offb": "bigm-b", "cl": "clauses", "clr": "clauses+rung"}'),
    ('        for a in ("cl",):', '        for a in ("cl", "clr"):'),
    ('    print("- clauses: %s" % ("CANDIDATE DEFAULT (both modes pass)" if len(cand["cl"]) == 2 and all(cand["cl"]) else "not a candidate"))',
     '    for a in ("cl", "clr"):\n'
     '        print("- %s: %s" % (NAMES[a], "CANDIDATE DEFAULT (both modes pass)" if len(cand[a]) == 2 and all(cand[a]) else "not a candidate"))'),
    ('print("runs done %d of %d; instances with the three arms: N %d, P %d" % (len(data), 6 * len(fam)',
     'print("runs done %d of %d; instances with the four arms: N %d, P %d" % (len(data), 8 * len(fam)'),
])
