#!/usr/bin/env python3
"""M11-complexity-T22 (D-0311). How far over the hour: one row per checked proof of a tag, from
chk.sh's files. A finished check gives its time; a check stopped at its limit gives the fraction of
the .pbp the checker had read (NAME.prog, the offset sampled every 20 s) and a linear projection.
The instrumented checker's last counters (D0311 line) give the share of the time spent in rup
propagation and in solution lines, and the unit propagations per rup.

    proj.py TAG > proj.tsv
"""
import os, re, sys

W = "/scratch/arthur/check"
SER = "/cluster/arthur/baguette-results/series5/tables/results_A.tsv"


def kv(path):
    d = {}
    try:
        for line in open(path, errors="replace"):
            if "=" in line and not line.startswith("D0311"):
                k, v = line.rstrip("\n").split("=", 1)
                d[k] = v
            elif line.startswith("D0311"):
                d["D0311"] = line.strip()
    except OSError:
        pass
    return d


def main():
    tag = sys.argv[1]
    D = os.path.join(W, "run", tag)
    ser = {}
    for line in open(SER, errors="replace"):
        c = line.rstrip("\n").split("\t")
        if len(c) > 10:
            ser[c[0]] = c
    print("\t".join(["name", "series", "series_check_s", "pbp_GB", "state", "check_s", "read_pct", "projected_s",
                     "over_hour_x", "rss_GB", "rup_n", "rup_share_pct", "sol_n", "sol_share_pct", "props_per_rup",
                     "us_per_rup", "root_trail"]))
    for f in sorted(os.listdir(D)):
        if not f.endswith(".prog"):
            continue
        n = f[:-5]
        g = kv(os.path.join(D, n + ".gen"))
        c = kv(os.path.join(D, n + ".chk"))
        size = int(g.get("pbp_bytes", 0))
        last = None
        for line in open(os.path.join(D, f)):
            p = line.split()
            if len(p) >= 3 and p[1].isdigit() and int(p[1]) > 0:
                last = (int(p[0]), int(p[1]), int(p[2]))
        if last is None or size == 0:
            continue
        t, pos, rss = last
        d = c.get("D0311")
        if d is None:
            try:
                for line in open(os.path.join(D, n + ".vout"), errors="replace"):
                    if line.startswith("D0311"):
                        d = line.strip()
            except OSError:
                pass
        m = dict(re.findall(r"(\w+) n=(\d+)", d or ""))
        s = dict(re.findall(r"(\w+) n=\d+ s=([\d.]+)", d or ""))
        tt = re.search(r"t=(\d+)", d or "")
        props = re.search(r"props=(\d+)", d or "")
        trail = re.search(r"trail=(\d+)", d or "")
        tsec = float(tt.group(1)) if tt else 0.0
        rc = c.get("rc")
        if rc == "0":
            state, secs, proj = "done", float(c["check_wall"]), float(c["check_wall"])
        elif rc is None:
            state, secs, proj = "running", float(t), t * size / pos
        else:
            state, secs, proj = "stopped rc=" + rc, float(c.get("check_wall", t)), t * size / pos
        rup_n = int(m.get("rup", 0))
        row = [n, (ser.get(n, ["-"] * 12)[2] + ":" + ser.get(n, ["-"] * 12)[9]), ser.get(n, ["-"] * 12)[10],
               "%.2f" % (size / 1e9), state, "%.0f" % secs, "%.1f" % (100.0 * pos / size), "%.0f" % proj,
               "%.2f" % (proj / 3600.0), "%.1f" % (rss / 1e6), str(rup_n),
               "%.0f" % (100 * float(s.get("rup", 0)) / tsec) if tsec else "-", m.get("sol", "-"),
               "%.0f" % (100 * float(s.get("sol", 0)) / tsec) if tsec else "-",
               "%.0f" % (int(props.group(1)) / rup_n) if props and rup_n else "-",
               "%.0f" % (1e6 * float(s.get("rup", 0)) / rup_n) if rup_n else "-", trail.group(1) if trail else "-"]
        print("\t".join(row))


main()
