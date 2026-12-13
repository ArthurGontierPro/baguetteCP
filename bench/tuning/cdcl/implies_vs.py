#!/usr/bin/env python3
"""D-0380 (agent-implies): D-0341's `pb-vs-clause:` counters and D-0380's `pb-vs-cause:` classes (BAGUETTE_PB_VS_CLAUSE=1)
summed over the diag runs of each arm and budget.

    implies_vs.py OUTDIR TAG... [--per-instance]

Shares of the `pb-vs-cause` classes are of the rows that do not imply the clause (`not_implying`).
"""
import glob, sys

args = [a for a in sys.argv[1:] if not a.startswith("--")]
per = "--per-instance" in sys.argv
out, tags = args[0], args[1:]


def read(p):
    tot = {}
    for line in open(p, errors="replace"):
        for head in ("pb-vs-clause: ", "pb-vs-cause: "):
            if line.startswith(head):
                for kv in line.split()[1:]:
                    k, v = kv.split("=")
                    tot[head[:-2] + ":" + k] = tot.get(head[:-2] + ":" + k, 0) + int(v)
    return tot


for mode in ("N", "P"):
    for tag in tags:
        tot, runs, rows = {}, 0, []
        for p in sorted(glob.glob(f"{out}/*.{tag}.{mode}.diag.err")):
            t = read(p)
            if not t:
                continue
            runs += 1
            rows.append((p.split("/")[-1].split(f".{tag}.")[0], t))
            for k, v in t.items():
                tot[k] = tot.get(k, 0) + v
        if not runs:
            continue
        c = lambda k: tot.get("pb-vs-clause:" + k, 0)
        v = lambda k: tot.get("pb-vs-cause:" + k, 0)
        n = max(c("n"), 1)
        ni = max(v("not_implying"), 1)
        print(f"{mode} {tag}: runs {runs}, PB rows {c('n')}: implies {(c('equal') + c('row_stronger')) / n:.3f}, "
              f"clause stronger {c('clause_stronger') / n:.3f}, incomparable {c('incomparable') / n:.3f}, "
              f"unread {c('unread') / n:.3f}")
        print(f"  not implying {v('not_implying')}: " + ", ".join(
            f"{k} {v(k) / ni:.3f}" for k in ("raw_implies", "b_implies", "holes_implies")))
        print("  jump: " + ", ".join(f"{k[5:]} {v(k) / ni:.3f}" for k in
                                     ("jump_lower", "jump_same_forces", "jump_same_not", "jump_higher", "jump_none")))
        print("  stop: " + ", ".join(f"{k[5:]} {v(k) / ni:.3f}" for k in
                                     ("stop_at", "stop_before", "stop_past", "stop_mixed", "stop_none", "stop_unknown")))
        print("  literals: " + ", ".join(f"{k} {v(k) / ni:.3f}" for k in
                                         ("missing", "missing_weakened", "weaker_threshold", "minimised_away", "extra",
                                          "nonfalsified")))
        print("  ONE cause: " + ", ".join(f"{k[6:]} {v(k) / ni:.3f}" for k in
                                          ("cause_min", "cause_holes", "cause_stop", "cause_missing",
                                           "cause_threshold", "cause_extra", "cause_other")))
        if per:
            for iid, t in rows:
                n_ = t.get("pb-vs-clause:n", 0)
                ni_ = t.get("pb-vs-cause:not_implying", 0)
                if n_ < 50:
                    continue
                g = lambda k: t.get("pb-vs-cause:" + k, 0) / max(ni_, 1)
                print(f"    {iid}: rows {n_}, not implying {ni_ / n_:.2f}; raw {g('raw_implies'):.2f} b "
                      f"{g('b_implies'):.2f} stop_at {g('stop_at'):.2f} missing {g('missing'):.2f} weaker "
                      f"{g('weaker_threshold'):.2f} min {g('cause_min'):.2f}")
