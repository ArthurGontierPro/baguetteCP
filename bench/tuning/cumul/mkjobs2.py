#!/usr/bin/env python3
"""M25-gap-T3 (agent-cumul): the job list of a factor campaign, mkjobs.py with arms that carry their own flags
and their own modes.

    mkjobs2.py FZN_DIR IDS.lst ARM [ARM ...] > jobs

An ARM is NAME=ENV[@FLAGS][:MODES]: ENV comma-separated settings or "-", FLAGS extra command-line flags with ';'
for spaces (`--fixed-search`), MODES N (--no-proof), P (with proof) or NP, NP by default. Every arm runs on
FZN_DIR/<id>.baguette.fzn in each of its modes. The runs of one instance are adjacent, the arm order is rotated
by one per instance and the mode order alternates, the instances in md5 order of the id, so that no arm sits in
a better or worse part of the campaign than another. A run already done in the campaign directory is skipped
by job.sh, so a list can be extended and the pool started again on the same directory."""
import hashlib, sys
d, lst = sys.argv[1:3]
arms = []
for spec in sys.argv[3:]:
    name, rest = spec.split("=", 1)
    modes = "NP"
    if ":" in rest:
        rest, modes = rest.rsplit(":", 1)
    env, flags = (rest.split("@", 1) + [""])[:2] if "@" in rest else (rest, "")
    arms.append((name, env, flags, modes))
ids = [l.split("\t")[0].strip() for l in open(lst) if l.strip() and not l.startswith("#")]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
base = {"N": "--no-proof", "P": "--proof"}
for k, i in enumerate(ids):
    z = "%s/%s.baguette.fzn" % (d, i)
    ms = "NP" if k % 2 == 0 else "PN"
    for m in ms:
        r = k % len(arms)
        for name, env, flags, modes in arms[r:] + arms[:r]:
            if m not in modes:
                continue
            f = base[m] + (";" + flags if flags else "")
            print("%s.%s%s %s %s %s" % (i, name, m, env, f, z))
