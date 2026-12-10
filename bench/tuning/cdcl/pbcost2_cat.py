#!/usr/bin/env python3
"""D-0344 (agent-pbcost2): a flat perf profile SAMPLED ON INSTRUCTIONS (pbcost2_prof.sh) cut into categories, each
given as millions of instructions a conflict (share x the run's instructions / its conflicts), after D-0338's
pbcost_cat.py and D-0342's pbwake_cat.py.     pbcost2_cat.py RUN.rep:CONFLICTS ...

  choice   the group watch's choice of requirements (Pb.choose_a, choose_b, set_slots, first_above, hup, hdown, ...)
  pbquiet  pb.ml's quiet checks (the default wake's; zero under the watch)
  pbpass   a learned row's pass and the rest of pb.ml (snapshot, forcing, its reasons)
  asks     the engine's asks of watching instances and their advisors (Engine.collect, Pb.ask, Clause.ask, ...)
  walk     the engine's wake walk (watchers_of_new_entries, wants, wake)
  engine   the rest of the engine
  clause   clause.ml (the model's clauses and the learned clauses)
  ana      the PB analysis proper (Pb_analysis.: the scan, the step, the reduction over segments, the stop)
  learned  Learned. (the row, its integer terms, their moves and combinations)
  reduce   Reduce. and Ladder. (the list rule's reduction, the ladder lift and instantiation)
  reasons  the reasons entering the analysis: Search.pb_ (the entry clause, the conflict clause), Trace., Justify.,
           Explanation., Propagator rows (pb_row), Learn./Analysis. (the clause walk)
  proof    the proof side: Writer., Text., Opb., Encoding., Lit. names, Name_tbl
  retain   Retention., Activity., Phase., Restart.
  model    the model's propagators
  store    Store., Domain.
  gc       the OCaml runtime's allocation and collection
  hash     caml_hash, caml_string_compare, memcmp, Hashtbl (string keys: names of literals)
  other"""
import re, sys
CATS = [
    ("choice", r"Pb\.(choose_a|choose_b|choose|choose_whole|set_slots|sorted_vars|wbuf_add|first_above|pos_end|neg_start|rewatch|still_holds|hup|hdown|take|grow|push|watch_|windex|check_|key|keys_|entry_bound|hkey|hgrp|last_req|wslot|wvar|wcum)_"),
    ("pbquiet", r"Pb\.(quiet|quick_quiet|grouped_quiet|first_le_desc|first_gt_asc|next_free|free_off|falsified_at)_"),
    ("asks", r"Pb\.(ask|find_var|go)_|Engine\.(collect|sift_min|sort_desc_uniq|sync_watch_set|dyn_remove|dyn_push|advises|kd_)|Clause\.ask_|Thresh\."),
    ("pbpass", r"Pb\."),
    ("walk", r"Engine\.(watchers_of_new_entries|wants|wake|record_unasked)_"),
    ("engine", r"Engine\."),
    ("clause", r"Clause\."),
    ("ana", r"Pb_analysis\."),
    ("learned", r"Learned\."),
    ("reduce", r"Reduce\.|Ladder\."),
    ("reasons", r"Search\.pb_|Trace\.|Justify\.|Explanation\.|Propagator\.|Learn\.|Analysis\.|Order_reason\.|Reason\."),
    ("proof", r"Baguette_proof\.|Writer\.|Text\.|Opb\.|Encoding\.|Name_tbl"),
    ("retain", r"Retention\.|Activity\.|Phase\.|Restart\.|Guide\."),
    ("model", r"Linear\.|Lin_eq\.|Alldiff\.|Cumulative|Element\.|Ne\.|Reif|Int_|Bool2int|Maxmin|Gcc\.|Table\.|Regular\.|Circuit\.|Member\.|Inverse\.|Arith\."),
    ("store", r"Store\.|Domain\.|Trail"),
    ("gc", r"oldify|do_some_marking|caml_.*alloc|pool_sweep|mark|caml_major|caml_empty_minor|caml_modify|sweep|caml_darken|caml_call_gc|caml_initialize|caml_make_vect|caml_fl_|caml_free|caml_memprof|caml_garbage"),
    ("hash", r"caml_hash|caml_string_compare|__memcmp|Stdlib\.Hashtbl|caml_compare|caml_equal|compare_val"),
]
names = [c for c, _ in CATS] + ["other"]
print("%-34s %6s %7s %s" % ("profile", "M/cf", "conf", " ".join("%7s" % c for c in names)))
for arg in sys.argv[1:]:
    f, cf = arg.rsplit(":", 1); cf = int(cf)
    tot = {}; ev = None
    for line in open(f):
        if line.startswith("# Event count"):
            ev = int(line.split(":")[1].strip())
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
    per = ev / max(cf, 1) / 1e6
    print("%-34s %6.1f %7d %s" % (f.split("/")[-1][:34], per, cf, " ".join("%7.1f" % (tot.get(c, 0) * per / 100) for c in names)))
