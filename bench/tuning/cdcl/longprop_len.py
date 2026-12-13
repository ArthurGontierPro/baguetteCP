#!/usr/bin/env python3
"""D-0382: the `diag: pb-len` lines of the diag runs, per instance and arm, a conflict: visits, asks by kind, runs."""
import os, re, sys
d, arms = sys.argv[1], sys.argv[2].split(",")
insts = sorted({re.sub(r"\.[^.]+\.N\.diag\.done$", "", f) for f in os.listdir(d) if f.endswith(".diag.done")})
for inst in insts:
    for a in arms:
        p = f"{d}/{inst}.{a}.N.diag.err"
        if not os.path.exists(p): continue
        s = open(p).read()
        c = int(re.search(r"^stats: conflicts\s+(\d+)", s, re.M).group(1))
        tot = {}
        rows = []
        for l in s.splitlines():
            if l.startswith("diag: pb-len"):
                f = l.split()
                b = f[2]; kv = dict(x.split("=") for x in f[3:])
                kv = {k: int(v) for k, v in kv.items()}
                if kv["rows"] == 0 and kv["visits"] == 0: continue
                rows.append((b, kv))
                for k, v in kv.items(): tot[k] = tot.get(k, 0) + v
        print(f"{inst[:40]} {a} conflicts {c}")
        for b, kv in rows + ([("all", tot)] if tot else []):
            r = max(1, kv["rows"])
            print(f"   {b:7s} rows {kv['rows']:6d} len {kv['terms']/r:5.1f} tight {kv['tight']/r/1000:4.2f} | a conflict: visits {kv['visits']/c:8.0f}"
                  f" unit {kv['unit_asks']/c:7.0f} count {kv['count_asks']/c:6.0f} watch {kv['watch_asks']/c:6.0f} (kept {kv['watch_kept']/max(1,kv['watch_asks']):.3f})"
                  f" to_watch {kv['to_watch']/c:5.2f} to_count {(kv['watch_to_count']+kv['to_watch_failed'])/c:5.2f}"
                  f" runs {kv['count_runs']/c:5.1f} eff {kv['count_runs_eff']/max(1,kv['count_runs']):.2f} openb {kv['open_bound']/c:5.0f} undo {(kv['undo_unit']+kv['undo_row'])/c:6.0f} round/choose {kv['round_groups']/max(1,kv['choose_a']):.1f}")
