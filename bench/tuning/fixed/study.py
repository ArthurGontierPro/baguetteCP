#!/usr/bin/env python3
"""M19-config-T14 (D-0309): read a study campaign. study.py OUTDIR LIST ARM [ARM ...] [--long] [--md]

One block per instance, one row per arm: complete or not, solve time, the final objective, the time
of the first solution, the number of improving solutions, the objective at 1, 10 and 60 s (from
NAME.sols), and the counters of --stats (nodes, conflicts, restarts, deepest stack, phase-used).
Then one table per family: for each arm, complete answers, the geometric mean of the time ratio
arm/fixed where both complete, and best-objective wins/losses/ties against `fixed` where neither
completes. Standard library only."""
import math, os, re, sys


def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""


def stat(err, key):
    m = re.search(r"^stats: %s\s+(\d+)" % re.escape(key), err, re.M)
    return int(m.group(1)) if m else None


def run(out, name):
    o = os.path.join(out, name)
    if not os.path.exists(o + ".done"):
        return None
    err, std = rd(o + ".stderr"), rd(o + ".stdout")
    sols = [l.split() for l in rd(o + ".sols").split("\n") if l.strip()]
    tm = re.search(r"TIME ([\d.]+) (\d+)", rd(o + ".time"))
    lim = re.search(r"^limit: .*", err, re.M)
    r = dict(complete="==========" in std or "=====UNSATISFIABLE=====" in std,
             time=float(tm.group(1)) if tm else None, rss=int(tm.group(2)) if tm else None,
             nsols=len(sols), first=float(sols[0][1]) if sols else None,
             obj=None, exit=rd(o + ".exit").strip(), stop=bool(lim) and "time-limit" not in lim.group(0))
    traj = []
    for s in sols:
        try:
            traj.append((float(s[1]), int(s[2])))
        except (ValueError, IndexError):
            pass
    r["traj"] = traj
    if traj:
        r["obj"] = traj[-1][1]
    for k in ("nodes", "decisions", "conflicts", "restarts", "maxdepth", "phase-used"):
        r[k] = stat(err, k)
    if lim:
        for k in ("nodes", "conflicts", "maxdepth"):
            m = re.search(r"\b%s=(\d+)" % k, lim.group(0))
            if m and r[k] is None:
                r[k] = int(m.group(1))
    m = re.search(r"^diag: lns .*", err, re.M)
    r["lns"] = m.group(0) if m else ""
    return r


def at(traj, t):
    v = None
    for ts, o in traj:
        if ts <= t:
            v = o
    return v


def fmt(x, f="%s"):
    return "-" if x is None else f % x


def main(argv):
    out, lst = argv[1], argv[2]
    arms = [a for a in argv[3:] if not a.startswith("--")]
    long = "--long" in argv
    ids = [l.strip() for l in open(lst) if l.strip() and not l.startswith("#")]
    sense = {}
    data = {}
    for i in ids:
        for a in arms:
            data[(i, a)] = run(out, "%s.%s" % (i, a))
    for i in ids:
        # the sense from the trajectory of any arm with two solutions
        s = None
        for a in arms:
            r = data[(i, a)]
            if r and len(r["traj"]) >= 2 and r["traj"][0][1] != r["traj"][-1][1]:
                s = "min" if r["traj"][-1][1] < r["traj"][0][1] else "max"
                break
        sense[i] = s or "min"
        if long:
            print("\n%s (%s)" % (i, sense[i]))
            print("arm\tdone\ttime\tobj\tfirst\tnsols\t@1s\t@10s\t@60s\tnodes\tconfl\trestarts\tdepth\tphase-used")
            for a in arms:
                r = data[(i, a)]
                if not r:
                    print("%s\tMISSING" % a)
                    continue
                print("\t".join([a, "OPT" if r["complete"] else ("STOP" if r["stop"] else "t/o"), fmt(r["time"], "%.1f"),
                                 fmt(r["obj"]), fmt(r["first"], "%.2f"), str(r["nsols"]),
                                 fmt(at(r["traj"], 1)), fmt(at(r["traj"], 10)), fmt(at(r["traj"], 60)),
                                 fmt(r["nodes"]), fmt(r["conflicts"]), fmt(r["restarts"]), fmt(r["maxdepth"]),
                                 fmt(r["phase-used"])]))
    fams = []
    for i in ids:
        f = i.split("_")[1]
        if f not in fams:
            fams.append(f)
    base = "fixed" if "fixed" in arms else arms[0]
    print("\nPer family against `%s`: complete / gm time ratio arm/%s where both complete (n) / objective W-L-T where neither completes" % (base, base))
    print("family\t" + "\t".join(arms))
    cells = {}
    for f in fams + ["ALL"]:
        row = [f]
        for a in arms:
            c = 0; rs = []; w = l = t = 0
            for i in ids:
                if f != "ALL" and i.split("_")[1] != f:
                    continue
                x, y = data[(i, base)], data[(i, a)]
                if not x or not y:
                    continue
                c += y["complete"]
                if x["complete"] and y["complete"]:
                    rs.append(max(y["time"], 0.01) / max(x["time"], 0.01))
                elif not x["complete"] and not y["complete"]:
                    ox, oy = x["obj"], y["obj"]
                    if ox is None and oy is None:
                        continue
                    if ox is None or oy is None:
                        w += ox is None; l += oy is None
                    elif ox == oy:
                        t += 1
                    else:
                        better = oy < ox if sense[i] == "min" else oy > ox
                        w += better; l += not better
            g = math.exp(sum(math.log(r) for r in rs) / len(rs)) if rs else None
            row.append("%d / %s (%d) / %d-%d-%d" % (c, fmt(g, "%.2f"), len(rs), w, l, t))
            cells[(f, a)] = ("%d, %s" % (c, fmt(g, "%.2f")) if rs else "%d" % c) + (" ; %d-%d-%d" % (w, l, t) if w + l + t else "")
        print("\t".join(row))
    if "--md" in argv:
        print("\ncell: complete answers, gm time ratio against %s where both complete ; objective W-L-T where neither completes\n" % base)
        print("| family | " + " | ".join(arms) + " |")
        print("|---|" + "---|" * len(arms))
        for f in fams + ["ALL"]:
            print("| %s | " % f + " | ".join(cells[(f, a)] for a in arms) + " |")


if __name__ == "__main__":
    main(sys.argv)
