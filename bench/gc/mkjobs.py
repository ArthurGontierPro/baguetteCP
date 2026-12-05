#!/usr/bin/env python3
"""M21-memory-T5 (D-0326): the job list of a campaign, after D-0315's mkjobs_verdict.py.

    mkjobs.py FZN_DIR NAME=ENV [NAME=ENV ...] < IDS > campaign.jobs

IDS on stdin, one id per line (the first field; `#` lines skipped). Every arm runs --no-proof (suffix N) and with
proof (suffix P) on every instance FZN_DIR/<id>.baguette.fzn. An arm is NAME=ENV, ENV comma-separated settings or
"-", an OCAMLRUNPARAM's own commas written as ':' (job.sh turns them back). Each instance's runs are adjacent, the
arm order is rotated by one per instance and the mode order alternates, the instances in md5 order of the id, so
that no arm sits in a better or worse part of the campaign than another."""
import hashlib, sys

d = sys.argv[1]
arms = [a.split("=", 1) for a in sys.argv[2:]]
ids = []
for l in sys.stdin:
    if l.strip() and not l.startswith("#"):
        i = l.split("\t")[0].strip()
        if i not in ids:
            ids.append(i)
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
for k, i in enumerate(ids):
    z = "%s/%s.baguette.fzn" % (d, i)
    modes = (("N", "--no-proof"), ("P", "--proof")) if k % 2 == 0 else (("P", "--proof"), ("N", "--no-proof"))
    for mode, flag in modes:
        r = k % len(arms)
        for a, env in arms[r:] + arms[:r]:
            print("%s.%s%s %s %s %s" % (i, a, mode, env, flag, z))
