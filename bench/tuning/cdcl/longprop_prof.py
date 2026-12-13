#!/usr/bin/env python3
"""D-0382: flat cycles:u profiles (NAME.n of lp_job.sh's prof runs) grouped, samples a conflict over BASE's total.
    lp_prof.py DIR BASE ARM [ARM...]"""
import os, re, sys
G = [
 ("visit", r"Engine\.(kcollect|keyed_\w+|count_declined|watchers_of_new_entries|key_moved)$"),
 ("count", r"Pb\.(count_\w+|gl_\w+|unit_decline|cob_holds|log_count|new_epoch|sync_elig|mark_stale|ucount|cfirst_above)$"),
 ("watch", r"(Pb\.(choose_\w+|first_above|touch\w*|take_touched|report_\w+|wv_\w+|set_slots|set_vars|pos_end|neg_start|hybrid_fail|to_watch|still_holds|rewatch)|Engine\.(sync_keyed|kd_push|kd_remove|mark_slot|unit_coef|sync_moved))$"),
 ("closure", r"(Pb\.fun|Engine\.fun|caml_apply\d+)$"),
 ("runs", r"Pb\.(next_free|quiet|snapshot|falsity\w*|propagate\w*|pass\w*|status\w*|effective|assign\w*|force\w*|reason\w*|grouped_quiet|layout\w*)$"),
 ("analysis", r"Baguette_core\.(Pb_analysis|Reduce|Ladder|Learned|Analysis|Learn|Retention|Minimise)\."),
 ("gc", r"^(caml_(darken|modify|shared_try_alloc|alloc\w*|major\w*|minor\w*|call_gc\w*|empty_minor_heap\w*|oldify\w*|sweep\w*|mark\w*|garbage\w*)|oldify_\w+|do_some_marking|mark_slice\w*|pool_sweep|sweep\w*|major_\w+|minor_\w+|caml_gc_dispatch|large_alloc|caml_initialize)"),
]
def load(p):
    g = {k: 0 for k, _ in G}; g["rest"] = 0; tot = 0
    for l in open(p):
        m = re.match(r"\s*[\d.]+%\s+(\d+)\s+\[\.\]\s+(\S+)", l)
        if not m: continue
        n, s = int(m.group(1)), re.sub(r"_\d+$", "", m.group(2))
        tot += n
        for k, r in G:
            if re.search(r, s):
                g[k] += n; break
        else:
            g["rest"] += n
    return g
def conf(p):
    return int(re.search(r"^stats: conflicts\s+(\d+)", open(p).read(), re.M).group(1))
d, base, arms = sys.argv[1], sys.argv[2], sys.argv[3:]
insts = sorted({re.sub(r"\.[^.]+\.N\.prof\.done$", "", f) for f in os.listdir(d) if f.endswith(".prof.done")})
keys = [k for k, _ in G] + ["rest"]
print("| instance | arm | total | " + " | ".join(keys) + " |")
for inst in insts:
    b = None
    for a in [base] + arms:
        p = f"{d}/{inst}.{a}.N.prof"
        if not os.path.exists(p + ".n"): continue
        g = load(p + ".n"); c = conf(p + ".err"); t = sum(g.values()) / c
        if b is None: b = t
        print(f"| {inst[:38]} | {a} | {t/b:.2f} | " + " | ".join(f"{g[k]/c/b:.2f}" for k in keys) + " |")
