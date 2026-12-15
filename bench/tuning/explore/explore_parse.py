#!/usr/bin/env python3
"""D-0398 (agent-explore): read explore_job.sh's outputs into one TSV line a run.

    explore_parse.py RUNDIR [RUNDIR ...] > runs.tsv

A run is NAME = <id>.<arm>; the columns are the counters the record's tables use. `complete` is 1 when stdout
carries the search's end (========== or =====UNSATISFIABLE=====)."""
import os
import re
import sys

KV = re.compile(r"(\w+)=([-\w.:,]+)")
COLS = ["id", "arm", "complete", "wall", "rss_kb", "nodes", "conflicts", "learned", "pb_sole", "richer",
        "rows_learned", "clause_instances", "clauses_pruning", "pb_instances", "pb_pruning", "cls_prune",
        "pb_prune", "pb_confl", "cls_confl", "calls", "too_long", "fb_other", "gu0", "gu1", "pb_clause_reasons",
        "int_reasons", "int_terms", "alldiff_pushes", "cum_handed", "elem_handed", "gcc_pushes", "objective",
        "use_cls_reason", "use_pb_reason", "use_walk_entries", "walked", "rich_walks", "as_clause", "uip_taken", "instr", "mg_rows", "mg_prunes", "mg_same", "mg_weaker", "mg_silent", "mg_unread", "mg_jlower", "mg_jsame", "mg_jhigher"]


def parse(d, name):
    base = os.path.join(d, name)
    iid, arm = name.rsplit(".", 1)
    r = {c: "" for c in COLS}
    r["id"], r["arm"] = iid, arm
    try:
        out = open(base + ".out", errors="replace").read()
    except OSError:
        out = ""
    r["complete"] = int("==========" in out or "=====UNSATISFIABLE=====" in out)
    objs = re.findall(r"^_objective = (-?\d+);", out, re.M)
    r["objective"] = objs[-1] if objs else ""
    try:
        t = open(base + ".time").read().split()
        r["wall"], r["rss_kb"] = t[1], t[2]
    except (OSError, IndexError):
        pass
    try:
        for ln in open(base + ".perf"):
            if "instructions" in ln:
                r["instr"] = ln.split(",")[0]
    except OSError:
        pass
    try:
        err = open(base + ".err", errors="replace").read().splitlines()
    except OSError:
        err = []
    for ln in err:
        if ln.startswith("cdcl-stats:"):
            kv = dict(KV.findall(ln))
            for k in ["nodes", "conflicts", "learned", "pb_sole", "clause_instances", "clauses_pruning",
                      "pb_instances", "pb_pruning", "pb_clause_reasons"]:
                r[k] = kv.get(k, "")
        elif ln.startswith("pb-rows:"):
            kv = dict(KV.findall(ln))
            r["rows_learned"], r["richer"] = kv.get("learned", ""), kv.get("richer", "")
            r["as_clause"], r["uip_taken"] = kv.get("as_clause", ""), kv.get("uip_taken", "")
        elif ln.startswith("row-margin:"):
            kv = dict(KV.findall(ln))
            for k, c in [("rows", "mg_rows"), ("prunes", "mg_prunes"), ("same", "mg_same"),
                         ("weaker", "mg_weaker"), ("silent", "mg_silent"), ("unread", "mg_unread"),
                         ("jump_lower", "mg_jlower"), ("jump_same", "mg_jsame"), ("jump_higher", "mg_jhigher")]:
                r[c] = kv.get(k, "")
        elif ln.startswith("pb-walk:"):
            kv = dict(KV.findall(ln))
            r["walked"], r["rich_walks"] = kv.get("walked", ""), kv.get("rich", "")
        elif ln.startswith("diag: pb calls="):
            kv = dict(KV.findall(ln))
            r["calls"] = kv.get("calls", "")
            fb = dict(x.split(":") for x in kv.get("fallbacks", "").split(",") if ":" in x)
            r["too_long"] = fb.get("too_long", "0")
            r["fb_other"] = sum(int(v) for k, v in fb.items() if k != "too_long")
        elif ln.startswith("diag: pb-giveup step0"):
            r["gu0"] = dict(KV.findall(ln)).get("n", "")
        elif ln.startswith("diag: pb-giveup later"):
            r["gu1"] = dict(KV.findall(ln)).get("n", "")
        elif ln.startswith("diag: pb-reasons"):
            kv = dict(KV.findall(ln))
            r["int_reasons"], r["int_terms"] = kv.get("int", ""), kv.get("int_terms", "")
        elif ln.startswith("diag: alldiff-rows"):
            r["alldiff_pushes"] = dict(KV.findall(ln)).get("pushes", "")
        elif ln.startswith("diag: cumulative-rows"):
            r["cum_handed"] = dict(KV.findall(ln)).get("handed", "")
        elif ln.startswith("diag: element-rows"):
            r["elem_handed"] = dict(KV.findall(ln)).get("handed", "")
        elif ln.startswith("diag: gcc-rows"):
            r["gcc_pushes"] = dict(KV.findall(ln)).get("pushes", "")
        elif ln.startswith("learned-use:"):
            kv = dict(KV.findall(ln))
            r["cls_confl"] = kv.get("cls_confl", r["cls_confl"])
            r["use_cls_reason"] = kv.get("cls_reason", "")
            r["use_pb_reason"] = kv.get("pb_reason", "")
            r["use_walk_entries"] = kv.get("walk_entries", "")
        elif ln.startswith("stats: cls-prune"):
            r["cls_prune"] = ln.split()[2]
        elif ln.startswith("stats: pb-prune"):
            r["pb_prune"] = ln.split()[2]
        elif ln.startswith("stats: pb-confl"):
            r["pb_confl"] = ln.split()[2]
    return r


def main():
    print("\t".join(COLS))
    for d in sys.argv[1:]:
        for f in sorted(os.listdir(d)):
            if f.endswith(".done"):
                r = parse(d, f[:-5])
                print("\t".join(str(r[c]) for c in COLS))


main()
