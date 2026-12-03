#!/usr/bin/env python3
"""M11-complexity-T22 (D-0311). One row per regenerated proof of a tag: the series' row (solver
time, check verdict and time), this run's sizes, the lines per kind (kinds.awk) and, when chk.sh
ran, the check's verdict and time.

    table.py TAG [NAMES.lst ...] > table.tsv
"""
import os, sys

W = "/scratch/arthur/check"
SER = "/cluster/arthur/baguette-results/series5/tables/results_A.tsv"


def kv(path, sep="="):
    d = {}
    try:
        for line in open(path, errors="replace"):
            line = line.rstrip("\n")
            if sep in line:
                k, v = line.split(sep, 1)
                d[k] = v
    except OSError:
        pass
    return d


def main():
    tag = sys.argv[1]
    names = []
    for f in sys.argv[2:]:
        names += [x.strip() for x in open(f) if x.strip()]
    ser = {}
    for line in open(SER, errors="replace"):
        c = line.rstrip("\n").split("\t")
        if len(c) > 10:
            ser[c[0]] = c
    D = os.path.join(W, "run", tag)
    if not names:
        names = sorted(f[:-4] for f in os.listdir(D) if f.endswith(".gen"))
    cols = ["name", "family", "series", "series_solve_s", "series_check_s", "solve_s", "opb_GB", "pbp_GB",
            "rup_M", "pol_M", "ia_M", "red_M", "del_lines_M", "deleted_M", "level_M", "soli", "rup_terms_mean",
            "rup_bytes_pct", "pol_tokens_mean", "live_peak_M", "live_mean_at_rup_M", "live_end_M",
            "check_rc", "check_s", "check_rss_GB", "s_per_GB", "us_per_line", "verdict"]
    print("\t".join(cols))
    for n in names:
        g = kv(os.path.join(D, n + ".gen"))
        k = kv(os.path.join(D, n + ".kinds"), " ")
        c = kv(os.path.join(D, n + ".chk"))
        if not g:
            continue
        s = ser.get(n, ["-"] * 12)
        ki = lambda x: int(k.get(x, 0))
        M = lambda x: "%.3f" % (x / 1e6)
        pbp = int(g.get("pbp_bytes", 0))
        rup = ki("lines_rup")
        pol = ki("lines_pol")
        lines = ki("lines_total")
        cs = c.get("check_wall", "")
        row = [n, n.split("_")[1], s[2] + ":" + s[9], s[3], s[10], g.get("wall", ""),
               "%.2f" % (int(g.get("opb_bytes", 0)) / 1e9), "%.2f" % (pbp / 1e9),
               M(rup), M(pol), M(ki("lines_ia")), M(ki("lines_red")),
               M(ki("lines_del_id") + ki("lines_del_range")), M(ki("deleted")), M(ki("lines_level")),
               str(ki("lines_soli") + ki("lines_sol")),
               "%.1f" % (ki("rup_terms") / rup) if rup else "-",
               "%.0f" % (100.0 * ki("bytes_rup") / pbp) if pbp else "-",
               "%.1f" % (ki("pol_tokens") / pol) if pol else "-",
               M(ki("live_peak")), M(ki("live_mean_at_rup")), M(ki("live_end")),
               c.get("rc", ""), cs, "%.1f" % (int(c.get("veripb_rss_kb", 0)) / 1e6) if c else "",
               "%.0f" % (float(cs) / (pbp / 1e9)) if cs and pbp else "",
               "%.1f" % (float(cs) * 1e6 / lines) if cs and lines else "",
               c.get("verdict", "")]
        print("\t".join(row))


main()
