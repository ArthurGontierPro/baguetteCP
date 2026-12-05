#!/usr/bin/env python3
"""M21-memory-T6 (D-0334): the census of the heap at the budget's stop, one table.

    census.py OUTDIR [--kinds]

Reads OUTDIR/*.mp (lib/proof/memprobe.ml of bench/heap2/memprobe.patch, written at the heap budget's stop) and
OUTDIR/*.stderr. Per run: the phase the stop came in (bin/main.ml's Timing.current), the node count, the live heap
after a full major cycle (GB), the heap the budget read, and the kinds' shares of the live heap in the two walk
orders: `model` (D-0218's order: the model's structures first) and `search` (the search's state first). A share is
that kind's exclusive words over the live words; `unattributed` is what no root reaches (the stack: the compile's
pending instances before the engine exists, the conflict being analysed). GROUPS folds the kinds into the groups
of the record. --kinds prints every kind of every run.
"""
import glob
import os
import re
import sys

GROUPS = [
    ("learned", lambda k: k in ("search.retention", "learned.engine")),
    ("props", lambda k: k.startswith("prop.") or k.startswith("compile.built.")
     or k.startswith("compile.pending.") or k in ("engine.watch", "engine.rest")),
    ("front", lambda k: k in ("frontend.model", "compile.ctx", "compile.rest")),
    ("encoding", lambda k: k.startswith("encoding.") or k == "compile.encoding"),
    ("store", lambda k: k in ("store.domains", "store.names", "store.bound_hist", "store.rest", "compile.store")),
    ("trail", lambda k: k in ("store.trail", "store.reasons")),
    ("proof", lambda k: k.startswith("expl.") or k.startswith("writer.") or k in ("justify.ctx", "search.trace")),
    ("stack", lambda k: k == "unattributed"),
    ("other", lambda k: True),
]


def group(k):
    for g, f in GROUPS:
        if f(k):
            return g
    return "other"


def read(path):
    try:
        with open(path, errors="replace") as f:
            return f.read()
    except OSError:
        return ""


def parse(mp):
    r = {"kinds": {"model": {}, "search": {}}, "gc": {}, "count": {}, "phase": "?", "lfam": {}}
    for line in read(mp).splitlines():
        p = line.split("\t")
        if p[0] == "phase":
            r["phase"] = p[3]
        elif p[0] == "gc":
            if p[3].startswith("Vm"):
                k, v = p[3].split(":")
                r["gc"][k] = int(v.split()[0]) * 1024 // 8
            else:
                r["gc"][p[3]] = int(p[4])
        elif p[0] == "count":
            r["count"][p[3]] = int(p[4])
        elif p[0] == "kind":
            r["kinds"][p[3]][p[4]] = int(p[5])
        elif p[0] == "lfam":
            r["lfam"][p[1]] = int(p[2])
        elif p[0] == "probe_seconds":
            r["probe_s"] = float(p[3])
    return r


def gb(words):
    return words * 8 / 1e9


def main():
    d = sys.argv[1]
    kinds = "--kinds" in sys.argv
    rows = []
    for mp in sorted(glob.glob(os.path.join(d, "*.mp"))):
        name = os.path.basename(mp)[:-3]
        r = parse(mp)
        err = read(os.path.join(d, name + ".stderr"))
        m = re.search(r"^limit: .*?\bnodes=(\d+)", err, re.M) or re.search(r"^stats: nodes\s+(\d+)", err, re.M)
        r["nodes"] = int(m.group(1)) if m else None
        r["stop"] = "heap budget is exhausted" in err
        rows.append((name, r))
    gnames = [g for g, _ in GROUPS]
    print("| run | phase | nodes | live GB | heap GB | order | " + " | ".join(gnames) + " |")
    print("|---|---|---|---|---|---|" + "---|" * len(gnames))
    means = []
    for name, r in rows:
        live = r["gc"].get("live_words", 0)
        if not live:
            print(f"| {name} | {r['phase']} | {r['nodes']} | probe incomplete | | | ")
            continue
        for order in ("model", "search"):
            ks = r["kinds"][order]
            if not ks:
                continue
            gs = {g: 0 for g in gnames}
            for k, w in ks.items():
                gs[group(k)] += w
            cells = " | ".join(f"{100 * gs[g] / live:.0f}" for g in gnames)
            print(f"| {name} | {r['phase']} | {r['nodes']} | {gb(live):.2f} | "
                  f"{gb(r['gc'].get('heap_words_quick', 0)):.2f} | {order} | {cells} |")
        if not kinds:
            gs = {g: 0 for g in gnames}
            for k, w in r["kinds"]["model"].items():
                gs[group(k)] += w
            means.append({g: gs[g] / live for g in gnames})
        if kinds:
            for order in ("model", "search"):
                ks = sorted(r["kinds"][order].items(), key=lambda x: -x[1])
                print("   ", order, ", ".join(f"{k} {gb(w):.2f}" for k, w in ks[:10] if w > live // 100))
            c = r["count"]
            keys = ["search.nodes", "search.conflicts", "ret.size", "ret.sum_size", "ret.n_added", "ret.n_evicted",
                    "learned.n_engine", "learned.scope_vars", "store.trail_len", "store.arena_len",
                    "expl.hc_size", "writer.live", "trace.n_done", "trace.ids_rev", "engine.count"]
            print("    counts:", ", ".join(f"{k}={c[k]}" for k in keys if k in c), r["lfam"])
    if means:
        print(f"| mean of {len(means)} runs, `model` order | | | | | | "
              + " | ".join(f"{100 * sum(m[g] for m in means) / len(means):.0f}" for g in gnames) + " |")


if __name__ == "__main__":
    main()
