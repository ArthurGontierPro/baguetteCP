#!/usr/bin/env python3
"""D-0362 (agent-cumrow): the perturbation grid summed up, from cumrow_table.py's lines on stdin.
One line per instance, arm and variant: the answers over the restart units, the conflicts and wall times
unit by unit (U80 .. U130), and the means. A satisfaction model's answer is a solution; an optimisation's
the optimum proved, with the last objective in brackets."""
import re, sys, collections
g = collections.OrderedDict()
for line in sys.stdin:
    f = dict(kv.split("=", 1) for kv in line.split()[1:] if "=" in kv)
    name = line.split()[0]
    m = re.match(r"(.*)\.([CQ])(\w+?)L(\d+)([NP])$", name)
    if not m:
        continue
    inst, arm, var, u = m.group(1) + "." + m.group(5), m.group(2), m.group(3), int(m.group(4))
    g.setdefault((inst, arm, var), {})[u] = f
for (inst, arm, var), runs in g.items():
    us = sorted(runs)
    comp = sum(1 for u in us if runs[u]["complete"] == "1")
    confs = [int(runs[u]["conflicts"]) for u in us]
    walls = [float(runs[u]["wall"]) for u in us]
    objs = [runs[u]["obj"] for u in us]
    cells = " ".join(f"{c}/{w:.0f}s" + ("" if o == "-" else f"[{o}]") for c, w, o in zip(confs, walls, objs))
    print(f"{inst:28s} {arm}{var:9s} complete {comp}/{len(us)}  mean conflicts {sum(confs)/len(us):9.0f}"
          f"  mean wall {sum(walls)/len(us):6.1f}s  | {cells}")
