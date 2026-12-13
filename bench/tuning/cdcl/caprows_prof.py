#!/usr/bin/env python3
"""D-0377 (agent-caprows): flat cycles:u profiles (perf report -n) grouped by where the cycles go, a conflict, against K.

    caprows_prof.py DIR INST [INST ...]     reads DIR/INST.ARM.n (perf report -n --sort symbol) and DIR/INST.ARM.err

Groups: the learned rows' counting (pb.ml's counting and the engine's keyed asks), the learned clauses' walk (Pb.next_free,
quiet, snapshot), the PB analysis (Pb_analysis, Reduce, Ladder, Learned), the OCaml runtime (GC, allocation, compare),
the rest. Each group's samples a conflict over K's total samples a conflict (perf samples at a fixed frequency)."""
import re
import sys

COUNT = re.compile(r"Baguette_core\.(Engine\.(kcollect|kd_push|kd_remove|sync_keyed|unit_coef|keyed_\w+|count_declined|key_moved)"
                   r"|Pb\.(count_\w+|choose_a\w*|gl_\w+|unit_decline|report_fail|touch|take_touched|grouped_quiet|first_above"
                   r"|wv_\w+|pos_end|neg_start|slot_\w+|set_slots|watch_ok|new_epoch|sync_elig|hup|hdown|fun))")
CLAUSE = re.compile(r"Baguette_core\.Pb\.(next_free|quiet|snapshot|falsity\w*|propagate\w*)")
ANALYSIS = re.compile(r"Baguette_core\.(Pb_analysis|Reduce|Ladder|Learned|Analysis|Learn)\.")
RUNTIME = re.compile(r"^(caml_|oldify|do_some_marking|pool_sweep|compare_val|mark_|sweep|major_|minor_|memmove|memcpy|__memmove|"
                     r"__memset|memset|malloc|free|_int_|large_alloc|caml)")


def load(path):
    g = dict(count=0, clause=0, analysis=0, runtime=0, rest=0)
    for l in open(path):
        m = re.match(r"\s*[\d.]+%\s+(\d+)\s+\[\.\]\s+(\S+)", l)
        if not m:
            continue
        n, s = int(m.group(1)), re.sub(r"_\d+$", "", m.group(2))
        k = ("count" if COUNT.match(s) else "clause" if CLAUSE.match(s) else "analysis" if ANALYSIS.match(s)
             else "runtime" if RUNTIME.match(s) else "rest")
        g[k] += n
    return g


def conflicts(path):
    m = re.search(r"^stats: conflicts\s+(\d+)", open(path).read(), re.M)
    return int(m.group(1))


d = sys.argv[1]
print("| instance | arm | conflicts | samples a conflict / K's | counting rows | clause walk | analysis | runtime | rest |")
print("|---|---|---|---|---|---|---|---|---|")
for inst in sys.argv[2:]:
    base = None
    for a in ("K", "T1R", "T2R"):
        g = load(f"{d}/{inst}.{a}.n")
        c = conflicts(f"{d}/{inst}.{a}.err")
        tot = sum(g.values()) / c
        if base is None:
            base = tot
        print(f"| {inst} | {a} | {c} | {tot / base:.2f} | " + " | ".join(f"{g[k] / c / base:.2f}" for k in
                                                                         ("count", "clause", "analysis", "runtime", "rest")) + " |")
