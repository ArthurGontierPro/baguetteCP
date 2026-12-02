#!/usr/bin/env python3
"""M11-complexity-T22 (D-0311). The held-out measurement of a switch: arms off, on, off2 (ho.sh).

    ho_table.py LIST [ARM ...] > ho.tsv     (default arms: off on off2; the summary goes to stderr)

Per instance and arm: the state (verified, check-timeout, rejected, not-complete, ...), the solver's
wall time, the proof's bytes, the checker's wall time. Summary: verified complete answers per arm,
and on the instances verified in EVERY arm (the same search in every arm) the summed checker time,
solver time and proof bytes, with each arm's ratio to `off`; `off2` against `off` is the noise floor.
"""
import os, sys

W = "/scratch/arthur/check"


def kv(path):
    d = {}
    try:
        for line in open(path, errors="replace"):
            if "=" in line:
                k, v = line.rstrip("\n").split("=", 1)
                d.setdefault(k, v)
    except OSError:
        pass
    return d


def one(name, arm):
    L = os.path.join(W, "run", "ho_" + arm, name)
    g, c = kv(L + ".gen"), kv(L + ".chk")
    if not g:
        return ("missing", 0.0, 0, 0.0)
    wall = float(g.get("wall", 0) or 0)
    pbp = int(g.get("pbp_bytes", 0) or 0)
    rc = c.get("rc")
    if rc is None:
        st = "running"
    elif rc == "not-complete":
        st = "not-complete"
    elif rc == "0" and "VERIFIED" in c.get("verdict", ""):
        st = "verified"
    elif rc == "124":
        st = "check-timeout"
    elif "rror" in c.get("verdict", ""):
        st = "REJECTED-or-error"
    else:
        st = "check-rc" + rc
    return (st, wall, pbp, float(c.get("check_wall", 0) or 0))


def main():
    names = [x.strip() for x in open(sys.argv[1]) if x.strip()]
    arms = sys.argv[2:] or ["off", "on", "off2"]
    print("\t".join(["name"] + ["%s_%s" % (a, f) for a in arms for f in ("state", "solve_s", "pbp_MB", "check_s")]))
    R = {}
    for n in names:
        R[n] = [one(n, a) for a in arms]
        print("\t".join([n] + ["%s\t%.1f\t%.1f\t%.1f" % (r[0], r[1], r[2] / 1e6, r[3]) for r in R[n]]))
    e = sys.stderr
    for i, a in enumerate(arms):
        cnt = {}
        for n in names:
            cnt[R[n][i][0]] = cnt.get(R[n][i][0], 0) + 1
        e.write("%-5s %s\n" % (a, "  ".join("%s %d" % kvp for kvp in sorted(cnt.items()))))
    both = [n for n in names if all(r[0] == "verified" for r in R[n])]
    e.write("verified in every arm: %d\n" % len(both))
    for i, a in enumerate(arms):
        s = sum(R[n][i][1] for n in both)
        p = sum(R[n][i][2] for n in both)
        c = sum(R[n][i][3] for n in both)
        s0 = sum(R[n][0][1] for n in both) or 1
        p0 = sum(R[n][0][2] for n in both) or 1
        c0 = sum(R[n][0][3] for n in both) or 1
        e.write("  %-5s check %8.0f s (%.3f)  solve %8.0f s (%.3f)  proof %8.1f GB (%.3f)\n" % (a, c, c / c0, s, s / s0, p / 1e9, p / p0))
    # per-instance checker ratio on the instances whose check is over 10 s in `off`
    if len(arms) >= 2:
        for i in range(1, len(arms)):
            rs = sorted(R[n][i][3] / R[n][0][3] for n in both if R[n][0][3] >= 10)
            if rs:
                e.write("  %s/off checker ratio, checks of 10 s or more (%d): median %.2f, quartiles %.2f %.2f, min %.2f, max %.2f\n" % (
                    arms[i], len(rs), rs[len(rs) // 2], rs[len(rs) // 4], rs[3 * len(rs) // 4], rs[0], rs[-1]))
    for n in names:
        sts = [r[0] for r in R[n]]
        if len(set(sts)) > 1 and "running" not in sts and "missing" not in sts:
            e.write("  status differs: %s %s\n" % (n, " ".join("%s=%s" % (a, s) for a, s in zip(arms, sts))))


main()
