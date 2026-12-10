#!/usr/bin/env python3
"""D-0338 (agent-pbcost): a flat perf profile (perf report --no-children --sort symbol --stdio) cut into the
categories the per-conflict cost is argued in: the learned rows' watch, their pass, the PB analysis, the engine, the
model's propagators, the store, the GC and the rest.   pbcost_cat.py REPORT.txt ..."""
import re, sys
CATS = [
    ("watch", r"Pb\.(choose_a|choose_b|choose|ask|set_slots|sorted_vars|wbuf_add|first_above|pos_end|neg_start|rewatch|still_holds|hup|hdown|go_20|find_var|take|grow|push|watch_|windex)|Engine\.(sync_watch_set|dyn_remove|dyn_push)"),
    ("pb-pass", r"Pb\.|Clause\."),
    ("analysis", r"Pb_analysis\.|Learned\.|Reduce\.|Ladder\.|Baguette_proof\.Lit\.|Analysis\.|Learn\.|Justify\.|Explanation\.|Search\.pb_|Retention\.|caml_string_compare|caml_hash|Stdlib\.List\.|Stdlib\.Hashtbl|__memcmp"),
    ("engine", r"Engine\."),
    ("model-props", r"Linear\.|Lin_eq\.|Alldiff\.|Cumulative|Element\.|Ne\.|Reif|Int_|Bool2int|Maxmin|Gcc\.|Table\.|Regular\.|Circuit\.|Member\.|Inverse\.|Arith\."),
    ("store", r"Store\.|Domain\.|Trail"),
    ("gc", r"oldify|do_some_marking|caml_.*alloc|pool_sweep|mark|caml_major|caml_empty_minor|caml_modify|sweep|caml_darken|caml_call_gc"),
]
for f in sys.argv[1:]:
    tot = {}
    for line in open(f):
        m = re.match(r"\s*([\d.]+)%\s+\S+\s+(\S+)", line)
        if not m or line.startswith("#"): continue
        p, sym = float(m.group(1)), m.group(2)
        for c, rx in CATS:
            if re.search(rx, sym): tot[c] = tot.get(c, 0) + p; break
        else: tot["other"] = tot.get("other", 0) + p
    print("%-55s %s" % (f.split("/")[-1][:55], " ".join("%s=%.0f" % (c, tot.get(c, 0)) for c in [c for c, _ in CATS] + ["other"])))
