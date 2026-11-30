"""D-0283 (M19-config-T12): read one run of a held-out campaign (D-0252, D-0267) or of the diag
campaign into a flat dict. Stdlib only; run the callers with `python3 -I`.

A run is the prefix <dir>/<id>.<arm><mode> and its files: .exit, .stdout, .stderr (--stats),
.time ("TIME wall maxrss"), .perf (perf stat -x, instructions:u), .veripb (when checked).
Status as compare/tools/analyse.py (D-0252): OPT, UNSAT, SAT, UNKNOWN, TIMEOUT, REFUSED, ERROR.
"""
import os, re

STAT = re.compile(r"^stats: (\S+)\s+(-?\d+)\s")
FAM = re.compile(r"^stats: (\S+)\s+(\d+) inst\s+([\d.]+) runs/node\s+([\d.]+) eff/node")
HIST = re.compile(r"^stats: (lbd|width)\s+(\S+)")
RET = re.compile(r"(\d+) added, (\d+) evicted, (\d+) swept")
PROBE = re.compile(r"^probe: candidates=(\d+) probed=(\d+) failed=(\d+) passes=(\d+) runs=(\d+) "
                   r"cpu=([\d.]+) budget_hit=(\w+) refuted=(\w+) stopped=(\w+)")
MIN = re.compile(r"^minimise: setting=(\S+) clauses=(\d+) lits=(\d+) root=(\d+) rec=(\d+) "
                 r"rec_nofilter=(\d+) local=(\d+) dominated=(\d+) learned=(\d+)")
DIAG = re.compile(r"^diag: (\S+) (.*)$")


def sense_of(fzn):
    """('min'|'max'|'-', objective name) from the solve item at the end of a .fzn."""
    with open(fzn, "rb") as fh:
        fh.seek(0, 2); n = fh.tell(); w = 65536
        while True:
            fh.seek(max(0, n - w)); s = fh.read().decode(errors="replace")
            k = s.rfind("\nsolve")
            if k >= 0 or w >= n: break
            w *= 4
        if k >= 0: s = s[k + 1:]
    m = re.search(r"^solve\b.*?\b(minimize|maximize)\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", s, re.M | re.S)
    if not m: return "-", "-"
    return ("min" if m.group(1) == "minimize" else "max"), m.group(2)


def hist(s):
    h = {}
    for kv in s.split(","):
        if ":" in kv:
            k, v = kv.split(":", 1)
            if k.isdigit() and v.isdigit(): h[int(k)] = int(v)
    return h


def load(n, sense, objname):
    rd = lambda ext: open(n + ext, errors="replace").read() if os.path.exists(n + ext) else ""
    rc = int(rd(".exit").strip() or 1)
    lines = [l.strip() for l in rd(".stdout").splitlines()]
    nsols = sum(1 for l in lines if l == "----------")
    unsat = "=====UNSATISFIABLE=====" in lines; done = "==========" in lines
    obj = None
    if objname != "-":
        pat = re.compile(r"^" + re.escape(objname) + r"\s*=\s*(-?\d+)\s*;")
        for l in lines:
            m = pat.match(l)
            if m: obj = int(m.group(1))
    if rc in (124, 137): st = "TIMEOUT"
    elif rc == 0:
        if unsat and nsols: st = "ERROR"
        elif unsat: st = "UNSAT"
        elif sense in ("min", "max"): st = "OPT" if (done and nsols) else ("SAT" if nsols else "UNKNOWN")
        else: st = "SAT" if nsols else "UNKNOWN"
    elif rc in (2, 3, 5): st = "REFUSED"
    else: st = "ERROR"
    complete = st in ("OPT", "UNSAT") or (st == "SAT" and sense == "-")
    t = re.search(r"TIME (\S+) (\S+)", rd(".time"))
    perf = rd(".perf")
    ins = None
    for l in perf.splitlines():
        f = l.split(",")
        if len(f) > 2 and f[2].startswith("instructions") and f[0].isdigit(): ins = int(f[0])
    v = rd(".veripb")
    ver = "-" if not v else ("VERIFIED" if "s VERIFIED" in v else
                             "REJECTED" if ("Checking error" in v or "Verification error" in v) else "UNCHECKED")
    r = dict(status=st, complete=complete, obj=obj, sense=sense, rc=rc,
             t=float(t.group(1)) if t else None, rss=int(t.group(2)) if t else None, ins=ins, ver=ver,
             fam={}, stats={}, lbd={}, width={}, probe=None, minim=None, diag={})
    for l in rd(".stderr").splitlines():
        m = FAM.match(l)
        if m:
            r["fam"][m.group(1)] = (int(m.group(2)), float(m.group(3)), float(m.group(4)))
            continue
        m = HIST.match(l)
        if m:
            r[m.group(1)] = hist(m.group(2)); continue
        if l.startswith("stats: retention"):
            m = RET.search(l)
            if m: r["stats"]["ret_added"], r["stats"]["ret_evicted"], r["stats"]["ret_swept"] = map(int, m.groups())
            continue
        m = STAT.match(l)
        if m and m.group(1) not in r["stats"]:
            r["stats"][m.group(1)] = int(m.group(2)); continue
        m = PROBE.match(l)
        if m:
            g = m.groups()
            r["probe"] = dict(candidates=int(g[0]), probed=int(g[1]), failed=int(g[2]), passes=int(g[3]),
                              runs=int(g[4]), cpu=float(g[5]), budget_hit=g[6] == "true",
                              refuted=g[7] == "true", stopped=g[8] == "true")
            # D-0286's fields, when the binary prints them: abandoned=N[@where] cap=S order=O
            for kv in l.split()[1:]:
                k, _, v = kv.partition("=")
                if k == "abandoned":
                    n, _, at = v.partition("@")
                    r["probe"]["abandoned"] = int(n); r["probe"]["abandoned_in"] = at
                elif k == "cap": r["probe"]["cap"] = float(v)
                elif k == "order": r["probe"]["order"] = v
            continue
        m = MIN.match(l)
        if m:
            g = m.groups()
            r["minim"] = dict(zip(("clauses", "lits", "root", "rec", "rec_nofilter", "local", "dominated", "learned"),
                                  map(int, g[1:])))
            continue
        m = DIAG.match(l)
        if m:
            d = {}
            for kv in m.group(2).split():
                if "=" in kv:
                    k, v = kv.split("=", 1)
                    try: d[k] = float(v)
                    except ValueError: d[k] = v
            r["diag"][m.group(1)] = d
    return r


def better(x, y):
    """+1 if run y is better than run x in the Challenge's order (complete, then time, then objective)."""
    if x["complete"] != y["complete"]: return 1 if y["complete"] else -1
    if x["complete"]:
        if x["t"] is None or y["t"] is None: return 0
        if abs(x["t"] - y["t"]) <= max(1.0, 0.05 * min(x["t"], y["t"])): return 0
        return 1 if y["t"] < x["t"] else -1
    if (x["obj"] is None) != (y["obj"] is None): return 1 if y["obj"] is not None else -1
    if x["obj"] is None or x["obj"] == y["obj"]: return 0
    return 1 if (y["obj"] < x["obj"]) == (x["sense"] == "min") else -1


CLASS = {}
for f in ("clause learned_clause bool_clause array_bool_or array_bool_and bool_eq bool_not bool2int int_le "
          "int_lt int_ne int_le_reif int_eq_reif int_ne_reif").split(): CLASS[f] = "Cheap"
for f in ("int_lin_le int_lin_ne int_lin_le_reif int_times int_div int_abs pb array_int_maximum "
          "array_int_minimum array_int_element member").split(): CLASS[f] = "Row"
CLASS["learned_pb"] = "Learned_row"
for f in "all_different_int global_cardinality cumulative regular circuit table inverse".split(): CLASS[f] = "Global"
