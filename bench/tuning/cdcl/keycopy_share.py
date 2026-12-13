#!/usr/bin/env python3
"""D-0383: share of cycles (flat profile NAME.n) of the keyed walk's symbols, per run and averaged.  kc_share.py DIR"""
import os, re, sys
d = sys.argv[1]
S = {"kcollect": r"Engine\.kcollect", "seed_mark": r"Engine\.(mark_keyed|seed\w*)", "unit_decline": r"Pb\.unit_decline",
     "gl_undo": r"Pb\.gl_undo", "sync_keyed": r"Engine\.(sync_keyed|kd_push|kd_remove|sync_moved)",
     "count": r"Pb\.(count_\w+|cob_holds|log_count|gl_push\w*)"}
res = {}
for f in sorted(os.listdir(d)):
    if not f.endswith(".prof.n"): continue
    g = {k: 0 for k in S}; tot = 0
    for l in open(os.path.join(d, f)):
        m = re.match(r"\s*[\d.]+%\s+(\d+)\s+\[\.\]\s+(\S+)", l)
        if not m: continue
        n, s = int(m.group(1)), m.group(2); tot += n
        for k, r in S.items():
            if re.search(r, s): g[k] += n; break
    if tot: res[f[:-7]] = {k: 100.0 * v / tot for k, v in g.items()}
keys = list(S)
print("| run | " + " | ".join(keys) + " |")
for r, g in res.items():
    print("| %s | " % r[-60:] + " | ".join("%.2f" % g[k] for k in keys) + " |")
for sfx in (".K.N.prof", ".K.P.prof", ".T1.N.prof"):
    sel = [g for r, g in res.items() if r.endswith(sfx[:-5]) or (r + ".prof").endswith(sfx)]
    sel = [g for r, g in res.items() if (r + ".prof").endswith(sfx) and not r.startswith("H_qr72")]
    if sel:
        print("mean%s over %d (qr72 excluded): " % (sfx, len(sel)) + ", ".join("%s %.2f" % (k, sum(g[k] for g in sel) / len(sel)) for k in keys))
