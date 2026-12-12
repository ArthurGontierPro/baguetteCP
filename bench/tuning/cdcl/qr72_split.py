#!/usr/bin/env python3
"""D-0363 (agent-qr72): splits a dwarf call-graph profile (`perf script -F period,ip,sym`) into PARTS, each sample
   given to the first part, in the order below, that has a frame in its stack:
     proof      the proof's writing: Baguette_proof (Writer, Text, Opb) and Baguette_core's Justify and Trace
     gc         the OCaml runtime's collection (caml_call_gc, the minor and major collectors)
     analysis   the conflict analysis: Learn, Pb_analysis, Analysis, Reduce, Ladder, Learned, and Search's entry points
     counting   the counting rows' asks and undo (Pb.count_*, gl_undo, the hybrid's, Engine.kcollect, the keyed slots)
     learned    the runs of learned instances, clauses and PB rows (Retention.run wraps each)
     propagate  the rest of Engine.propagate (the runs, the wake walk, the seed)
     other      the rest (parse, compile, the search's own loop)
   and, inside proof, each sample's OUTERMOST proof frame (who asked for the line). Shares of all samples, by period.
     perf script -i X.data -F period,ip,sym | qr72_split.py"""
import sys, re, collections
PARTS = [
    ("proof", re.compile(r"^Baguette_proof\.|^Baguette_core\.(Justify|Trace)\.")),
    ("gc", re.compile(r"caml_call_gc|caml_alloc_small_dispatch|caml_major_collection_slice|caml_empty_minor|"
                      r"caml_poll_gc|caml_alloc_shr|caml_do_pending_actions")),
    ("analysis", re.compile(r"^Baguette_core\.(Learn|Pb_analysis|Analysis|Reduce|Ladder|Learned)\.|"
                            r"^Baguette_core\.Search\.(learn_at_conflict|pb_analyse_and_record)")),
    ("counting", re.compile(r"^Baguette_core\.Pb\.(count_|hybrid_fail|to_watch|choose_a|first_above|row_undo|"
                            r"take_touched|mark_stale|log_count|ub_|gl_undo|gl_push|cfirst_above)|"
                            r"^Baguette_core\.Engine\.(kcollect|sync_keyed|kd_push|kd_remove|key_moved|sync_moved|"
                            r"count_declined)")),
    ("learned", re.compile(r"^Baguette_core\.Retention\.")),
    ("propagate", re.compile(r"^Baguette_core\.Engine\.")),
]
PROOF = PARTS[0][1]
def norm(s): return re.sub(r"_\d+$", "", s)
tot = 0; part = collections.Counter(); who = collections.Counter(); leaf = collections.Counter()
def flush(period, frames):
    global tot
    if period is None: return
    tot += period
    syms = [norm(f) for f in frames]  # leaf first
    name = "other"
    for n, rx in PARTS:
        if any(rx.search(s) for s in syms): name = n; break
    part[name] += period
    if name == "proof":
        outer = [s for s in syms if PROOF.search(s)][-1]
        k = next((syms.index(outer) + 1 + j for j, s in enumerate(syms[syms.index(outer) + 1:])
                  if s.startswith("Baguette")), None)
        who["%s <- %s" % (outer, syms[k] if k is not None else "?")] += period
    if syms: leaf[(name, syms[0])] += period
period = None; frames = []
for line in sys.stdin:
    if not line.strip():
        flush(period, frames); period = None; frames = []; continue
    if not line.startswith("\t"):
        m = re.match(r"\s*(\d+)\s*$", line)
        if m: flush(period, frames); period = int(m.group(1)); frames = []; continue
    parts = line.strip().split(None, 1)
    if len(parts) == 2: frames.append(parts[1].replace(" (inlined)", ""))
flush(period, frames)
print("total period %d" % tot)
for n in [p[0] for p in PARTS] + ["other"]: print("part %-10s %6.2f%%" % (n, 100 * part[n] / max(tot, 1)))
print("== proof, by outermost proof frame <- its caller")
for s, p in who.most_common(15): print("   %6.2f%%  %s" % (100 * p / tot, s))
print("== leaves (self), top 40")
for (n, s), p in leaf.most_common(40): print("   %6.2f%%  %-9s %s" % (100 * p / tot, n, s))
