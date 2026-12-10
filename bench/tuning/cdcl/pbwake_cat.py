#!/usr/bin/env python3
"""D-0342 (agent-pbwake2): a flat perf profile (perf report --no-children --sort symbol --stdio) cut into the
categories of the learned PB rows' wake, after D-0338's pbcost_cat.py.   pbwake_cat.py REPORT.txt ...

  quiet    the learned rows' quiet checks under the default wake (Pb.quiet, quick_quiet, grouped_quiet and its
           binary searches, next_free, falsified_at)
  pass     a learned row's pass (snapshot, effective, forcing, its reason)
  choice   BAGUETTE_PB_WAKE=watch's choice of requirements (choose_a, choose_b, set_slots, ...)
  asks     the engine's asks of watching instances and their advisors (Engine.collect, sort_desc_uniq, Pb.ask,
           Clause.ask, find_var) and the slot sets' upkeep (Engine.sync_watch_set, dyn_push, dyn_remove)
  walk     the rest of the wake walk (Engine.watchers_of_new_entries, wants, wake)
  engine   the rest of the engine (the loop, the seed, the queue, run_one)
  clause   the learned clauses (Clause.)
  analysis conflict analysis, learning, retention, proof-side objects
  model    the model's propagators
  store, gc, other."""
import re, sys
CATS = [
    ("quiet", r"Pb\.(quiet|quick_quiet|grouped_quiet|first_le_desc|first_gt_asc|next_free|free_off|falsified_at)_"),
    ("pass", r"Pb\.(snapshot|status_at|pass|propagate|effective|effective_all|mark_forceable|forced|assign|reason_clause|apply|conflict_of|holds_at|layout)_"),
    ("choice", r"Pb\.(choose_a|choose_b|choose|choose_whole|set_slots|sorted_vars|wbuf_add|first_above|pos_end|neg_start|rewatch|still_holds|hup|hdown|take|grow|push|watch_|windex|check_)"),
    ("asks", r"Pb\.(ask|find_var|go)_|Engine\.(collect|sift_min|sort_desc_uniq|sync_watch_set|dyn_remove|dyn_push|advises)_|Clause\.ask_|Thresh\."),
    ("walk", r"Engine\.(watchers_of_new_entries|wants|wake|record_unasked)_"),
    ("engine", r"Engine\."),
    ("clause", r"Clause\."),
    ("pb-other", r"Pb\."),
    ("analysis", r"Pb_analysis\.|Learned\.|Reduce\.|Ladder\.|Baguette_proof\.|Analysis\.|Learn\.|Justify\.|Explanation\.|Search\.pb_|Retention\.|Trace\.|caml_string_compare|caml_hash|Stdlib\.Hashtbl|__memcmp"),
    ("model", r"Linear\.|Lin_eq\.|Alldiff\.|Cumulative|Element\.|Ne\.|Reif|Int_|Bool2int|Maxmin|Gcc\.|Table\.|Regular\.|Circuit\.|Member\.|Inverse\.|Arith\."),
    ("store", r"Store\.|Domain\.|Trail"),
    ("gc", r"oldify|do_some_marking|caml_.*alloc|pool_sweep|mark|caml_major|caml_empty_minor|caml_modify|sweep|caml_darken|caml_call_gc"),
]
names = [c for c, _ in CATS] + ["other"]
print("%-28s %s" % ("profile", " ".join("%8s" % c for c in names)))
for f in sys.argv[1:]:
    tot = {}
    for line in open(f):
        m = re.match(r"\s*([\d.]+)%\s+\S+\s+(\S+)", line)
        if not m or line.startswith("#"):
            continue
        p, sym = float(m.group(1)), m.group(2)
        for c, rx in CATS:
            if re.search(rx, sym):
                tot[c] = tot.get(c, 0) + p
                break
        else:
            tot["other"] = tot.get("other", 0) + p
    print("%-28s %s" % (f.split("/")[-1][:28], " ".join("%8.1f" % tot.get(c, 0) for c in names)))
