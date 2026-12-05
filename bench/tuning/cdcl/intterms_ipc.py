#!/usr/bin/env python3
"""D-0337 section 6 (agent-intterms): instructions per conflict of each arm against W, per mode, from job.sh's
.perf (perf stat instructions:u) and .counters (cdcl-stats conflicts), over the instances with 50 conflicts or more
in both arms: the geometric mean of the ratio, the count below 0.67 and above 1.5, the four lowest. A measure of the
work a conflict costs that the node's load does not move, beside analyse.py's wall-clock ratios.

    intterms_ipc.py OUT_DIR IDS"""
import os, re, sys, math, statistics
out = sys.argv[1]; ids = [l.strip() for l in open(sys.argv[2]) if l.strip()]
def rd(p):
    try: return open(p).read()
    except OSError: return ""
def ipc(i, a, m):
    n = os.path.join(out, "%s.%s%s" % (i, a, m))
    pm = re.search(r"^(\d+),,instructions", rd(n + ".perf"), re.M)
    cm = re.search(r"conflicts=(\d+)", rd(n + ".counters"))
    if not pm or not cm or int(cm.group(1)) < 50: return None
    return int(pm.group(1)) / int(cm.group(1)), int(cm.group(1))
for m in "NP":
    for a in ["Wb", "I", "L"]:
        rs = []; big = []
        for i in ids:
            x = ipc(i, a, m); y = ipc(i, "W", m)
            if x and y:
                r = x[0] / y[0]; rs.append(math.log(r))
                big.append((r, i))
        g = math.exp(sum(rs) / len(rs))
        big.sort()
        print("%s %s/W instructions per conflict: geomean %.3f n=%d, below 0.67: %d, above 1.5: %d; lowest %s" % (
            m, a, g, len(rs), sum(1 for r, _ in big if r < 0.67), sum(1 for r, _ in big if r > 1.5),
            ", ".join("%s %.2f" % (i, r) for r, i in big[:4])))
