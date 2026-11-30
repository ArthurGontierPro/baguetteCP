#!/usr/bin/env python3
"""D-0277: the interleaved campaign as a markdown table (proof main/new, no proof main/new).
usage: camp_table.py RUNS_DIR OLD NEW ID [ID ...]"""
import os
import re
import sys

R, OLD, NEW = sys.argv[1:4]


def cell(tag, arm, iid):
    b = os.path.join(R, tag, arm, iid)
    try:
        err = open(b + ".err", errors="replace").read()
    except OSError:
        return "missing"
    m = re.search(r"^limit: (.*)$", err, re.M)
    lim = m.group(1) if m else ""
    nodes = re.search(r"nodes=(\d+)", lim)
    nodes = nodes.group(1) if nodes else "?"
    out = open(b + ".out", errors="replace").read() if os.path.exists(b + ".out") else ""
    sols = out.count("----------")
    opt = "==========" in out
    unsat = "=====UNSATISFIABLE=====" in out
    rss = "?"
    if os.path.exists(b + ".time"):
        t = open(b + ".time").read()
        mm = re.search(r"Maximum resident set size \(kbytes\): (\d+)", t)
        if mm:
            rss = "%.1f GB" % (int(mm.group(1)) / 1024 / 1024)
    if "signal=heap-budget" in lim:
        end = "REFUSED at node %s" % nodes
    elif "signal=TERM" in lim:
        end = "TERM (time limit overrun) at node %s" % nodes
    elif "time-limit" in lim:
        end = "time limit, %s nodes" % nodes
    elif opt:
        end = "optimal"
    elif unsat:
        end = "UNSAT"
    else:
        end = lim[:40] or "?"
    s = end
    if sols:
        s += ", %d solution%s" % (sols, "s" if sols > 1 else "")
    return "%s (%s)" % (s, rss)


print("| instance | with proof, main | with proof, new | without proof, main | without proof, new |")
print("|---|---|---|---|---|")
for iid in sys.argv[4:]:
    print("| %s | %s | %s | %s | %s |" % (iid, cell(OLD, "B", iid), cell(NEW, "B", iid), cell(OLD, "D", iid), cell(NEW, "D", iid)))
