#!/usr/bin/env python3
"""The README's "Performance on the MiniZinc Challenge" section, written from a series directory
instead of copied by hand. Part of the series driver of M17-bench-series-T1 (bench/series/,
one script that runs a commit's arms over the sixteen editions; D-0203 records it and its first
series).

    readme_table.py SERIES_DIR [--record D-0203] [--previous TEXT] [--notes FILE] [--readme README.md]
                    [--free-competitors DIR] [--fixed-competitors DIR] [--globals FILE]
                    [--fixed-series DIR --fixed-record D-0266]

--record names the decision record the section cites for the series (default `D-????`).

SERIES_DIR is what bench/series/read_series.sh wrote (SERIES_DIR/tables, or the published copy
in /cluster/arthur/baguette-results/series-<name>): series.conf (the arms, commit, binary hash,
dates), results_<L>.tsv per arm, rank_<L>_<YEAR>.txt (rank_<L>fd_ for a `-f` arm, which is
scored in the fixed-search category so the rows compare), arms.txt (arms_compare.py).

It prints the section on stdout: the settings sentence, the OUTCOME table (one column per arm,
rows that add up to the number of flattened instances, checked), the cost of proof logging (median
ratios of the first `noproof` arm to the first arm, read from arms.txt, and the size of the
verified proofs, whose files the series deletes), and the rank per edition with the summed scores.
--notes FILE is appended as it stands (the caveat paragraphs are prose, written by hand), and
--previous is a one-line pointer to the series before this one. With --readme the section replaces
the one in that file, up to the next `## ` heading, and nothing is printed.

THE COMPARISON TABLES (M17-bench-series-T7, D-0281; the user, 2026-11-30: one table per search, never
across, the free search first). With --free-competitors DIR and/or --fixed-competitors DIR the section
opens with one table per search, columns baguette with proof, GCS with proof, baguette `--no-proof`,
Chuffed, each column naming its record, binary and date, and its rank per edition IN THAT SEARCH'S
CATEGORY of the Challenge (the free table in the free category, the fixed table in the fixed one). The
series' own rank-per-arm table is then left out, since every arm's rank is in the table of its search.
baguette's two columns are the series' arms of that search: an arm runs the fixed search when its
flags say `--fixed-search`, the free search when they say `-f`, and otherwise the default, which is
the free search when another arm says `--fixed-search` (D-0261 onwards) and the fixed one before.
An arm of SERIES_DIR taken from ANOTHER series (D-0310: the proof arm was run again alone, the `--no-proof`
column stayed D-0306's) says so in series.conf with `record_<L>=`, `binary_md5_<L>=` and `date_<L>=`, which
its column header then shows instead of the series' own record, binary and dates.
A competitor DIR holds series.conf (`record=`, `date=` or `date_<L>=` per arm, `gcs_md5=`, `chuffed_md5=`, and
`arm=<L>:<solver>:<proof|noproof>:<flags>` for one gcs and one chuffed arm), results_<L>.tsv
(compare_run.sh rows; an instance with no row of that solver counts as not flattened, as
challenge_rank.py counts it UNK), rank_<L>_<YEAR>.txt (challenge_rank.py --solver=<solver>, the
category named inside the file), and globals_<solver>.txt. A baguette arm's rank file is the one
among rank_<L>free_, rank_<L>_ and rank_<L>fd_<YEAR>.txt whose text names the category.
A SERIES WITHOUT A FIXED ARM (D-0306, arms A and C only). Its series.conf says `default_search=free`,
since no `--fixed-search` arm is there to say it. --fixed-series DIR is then the older series whose
`--fixed-search` arms fill baguette's columns of the fixed table, each column named with that series'
binary and dates and with --fixed-record; --globals is read for both. Without --fixed-series a
--fixed-competitors table needs a fixed arm in SERIES_DIR, as before. A `build=` line of series.conf
that names flambda makes the opening sentence say "flambda binary" where it says "release binary".
The row "decomposed" is the `# decomposed:` line of challenge_globals.py run with --mznlib set to
that solver's library (globals_<solver>.txt; baguette's from --globals, default
SERIES_DIR/globals_baguette.txt).

Exit 0; 2 with this text on stdout when SERIES_DIR is missing (or the first argument is an
option); an option without its value, or a README with no such section, stops on a Python
exception (status 1).
Standard library only; read-only over SERIES_DIR.
"""
import os, re, statistics, sys

YEARS = list(range(2026, 2010, -1))
INPUT = ("FLATTEN-FAIL", "NO-DATA", "INPUT-INVALID")
COMPLETE = ("OPT", "UNSAT", "SAT")
MEMORY_MARK = "SERIES-CHECKER-MEMORY"


def series_date(c, missing):
    """The series' dates from series.conf: `2026-12-01/02` when it ended on another day than it started,
    `2026-12-05` when it started and ended on the same day (D-0331), `missing` without `started=`."""
    if not c.get("started"):
        return missing
    d = c["started"][:10]
    e = c.get("ended", "")
    return d + ("/" + e[8:10] if e and e[:10] != d else "")


def fmt(n):
    return "{:,}".format(n).replace(",", " ")


def conf(tdir):
    c = {"arms": []}
    for line in open(os.path.join(tdir, "series.conf")):
        line = line.rstrip("\n")
        if "=" not in line:
            continue
        k, v = line.split("=", 1)
        if k == "arm":
            label, proof, flags = (v.split(":", 2) + ["", ""])[:3]
            c["arms"].append(dict(label=label, proof=proof == "proof", flags=flags.strip()))
        else:
            c[k] = v
    for a in c["arms"]:
        a["default_search"] = c.get("default_search")
    return c


def rows_of(tdir, label):
    rows = []
    for line in open(os.path.join(tdir, "results_%s.tsv" % label), errors="replace"):
        f = line.rstrip("\n").split("\t")
        if len(f) < 12 or f[0].startswith("DONE-"):
            continue
        rows.append(dict(id=f[0], solver=f[1], status=f[2], wall=f[3], obj=f[4], nsols=f[5], opb=f[7],
                         pbp=f[8], verdict=f[9], detail=f[11]))
    return rows


def has_value(r):
    o = r["obj"]
    return ":" in o and o.split(":", 1)[1] not in ("-", "")


def classify(r, proof):
    s, v = r["status"], r["verdict"]
    if s in INPUT:
        return None
    # M6-T24 (D-0225): a run stopped with a solution. TIMEOUT, or SAT on an OPTIMISATION model
    # (a heap-budget stop with an incumbent exits 0): never an answer, whatever its proof says.
    # A SAT row of an optimisation model is one even when no value could be read ("min:-").
    if (s == "TIMEOUT" and has_value(r)) or (s == "SAT" and ":" in r["obj"]):
        if v == "REJECTED":
            return "rejected"
        if v == "VERIFIED-WEAK":
            return "incumbent_weak"
        return "incumbent_verified" if v == "VERIFIED-INCUMBENT" else "incumbent_unverified"
    if s in COMPLETE:
        if not proof:
            return "complete_unverified_" + ("sat" if s == "SAT" else "opt")
        if v == "VERIFIED":
            return "verified_" + ("sat" if s == "SAT" else "opt")
        if v == "REJECTED":
            return "rejected"
        if v == "TIMEOUT-CHECK":
            return "check_time"
        if v == "CHECK-ERROR" and MEMORY_MARK in r["detail"]:
            return "check_memory"
        return "check_other"  # CHECK-ERROR, VERIFIED-WEAK, NO-PROOF
    return {"TIMEOUT": "timeout", "CAPPED": "capped", "REFUSED": "refused", "ERROR": "crash"}.get(s, "unknown")


def arm_title(a):
    flags = a["flags"]
    search = "Default search" if not flags else ("Free search `-f`" if flags == "-f" else "`%s`" % flags)
    return "%s, %s" % (search, "with proof" if a["proof"] else "`--no-proof`")


def score_label(a):
    # The flags name the arm in both modes: two --no-proof arms (default and --fixed-search, D-0266)
    # would otherwise both read "without proof".
    under = " under `%s`" % a["flags"] if a["flags"] else ""
    return ("with proof" if a["proof"] else "without proof") + under


def size(b):
    return "%.0f MB" % (b / 1e6) if b < 1e9 else "%.1f GB" % (b / 1e9)


def outcome_table(c, data):
    arms = c["arms"]
    cols = []
    for a in arms:
        k = {}
        n = 0
        for r in data[a["label"]]:
            t = classify(r, a["proof"])
            if t is None:
                continue
            k[t] = k.get(t, 0) + 1
            n += 1
        k["_n"] = n
        k["_inc"] = sum(1 for r in data[a["label"]] if r["status"] not in INPUT and has_value(r))
        cols.append(k)
    ns = {k["_n"] for k in cols}
    assert len(ns) == 1, "arms disagree on the instance count: %s" % ns
    n = ns.pop()
    rows = [
        ("Optimal or UNSAT, proof verified", "verified_opt", "complete_unverified_opt"),
        ("Satisfiable, proof verified", "verified_sat", "complete_unverified_sat"),
        ("Complete answer, VeriPB hit its time limit (3 600 s)", "check_time", None),
        ("Complete answer, VeriPB ran out of memory (64 GB)", "check_memory", None),
        ("Complete answer, proof check failed for another reason", "check_other", None),
        ("Solution found, not proved optimal, proof verified", "incumbent_verified", None),
        ("Solution found, not proved optimal, proof not verified", "incumbent_unverified", "incumbent_unverified"),
        ("Solution found, the proof records another value", "incumbent_weak", None),
        ("Timeout at 1 200 s, no solution", "timeout", "timeout"),
        ("Proof larger than the harness's cap (none since D-0203)", "capped", None),
        ("Refused by the solver (its memory budget, or a model it does not take)", "refused", "refused"),
        ("Crash", "crash", "crash"),
        ("No cause recorded", "unknown", "unknown"),
    ]
    out = ["| Outcome per instance | " + " | ".join(arm_title(a) for a in arms) + " |",
           "|---|" + "---|" * len(arms)]
    top = {}
    for i, a in enumerate(arms):
        for key in ("verified_opt", "verified_sat"):
            top.setdefault(key, []).append(cols[i].get(key, 0))
    shown_rows = 0
    for label, key, nokey in rows:
        vals = []
        for i, a in enumerate(arms):
            if a["proof"]:
                v = cols[i].get(key, 0)
                s = fmt(v)
            elif nokey is None:
                s = "not applicable"
                v = 0
            else:
                v = cols[i].get(nokey, 0)
                s = fmt(v) + (" (unverified)" if nokey.startswith("complete") else "")
            vals.append((v, s))
        if key in ("check_time", "check_memory", "check_other", "unknown", "incumbent_weak") and not any(v for v, _ in vals):
            continue
        if key == "capped" and not any(v for v, _ in vals):
            continue
        shown_rows += 1
        # Bold the best VERIFIED count; an unverified column is not a competitor.
        ver = [v for (v, _), a in zip(vals, arms) if a["proof"]]
        best = max(ver) if key in ("verified_opt", "verified_sat") and len(ver) > 1 else None
        cells = []
        for (v, s), a in zip(vals, arms):
            cells.append("**%s**" % s if best is not None and a["proof"] and v == best and ver.count(best) == 1 else s)
        out.append("| %s | %s |" % (label, " | ".join(cells)))
    rej = [("**%s**" % fmt(cols[i].get("rejected", 0))) if a["proof"] else "not applicable"
           for i, a in enumerate(arms)]
    out.append("| **Proofs rejected by VeriPB** | " + " | ".join(rej) + " |")
    out.append("| Optimisation runs that printed an objective value (optimal ones included) | "
               + " | ".join(fmt(k["_inc"]) for k in cols) + " |")
    # The rows above the rejected one add up to n, rejected included.
    for i, a in enumerate(arms):
        tot = sum(v for kk, v in cols[i].items() if not kk.startswith("_"))
        assert tot == cols[i]["_n"], (a["label"], tot, cols[i]["_n"])
    return out, n, cols


def parse_pair(tdir, first, other):
    """From arms.txt: the median ratios and the attempts gained of `other` over `first`."""
    p = os.path.join(tdir, "arms.txt")
    if not os.path.exists(p):
        return None
    txt = open(p, errors="replace").read()
    m = re.search(r"^== %s against %s .*?(?=^== |\Z)" % (re.escape(other), re.escape(first)), txt, re.S | re.M)
    if not m:
        return None
    sec = m.group(0)
    res = {}
    for key, rx in (("wall", r"^wall ratio on the (\d+) complete in both: ([\d.]+)"),
                    ("rss", r"^peak RSS ratio \(both >= 64 MB\): ([\d.]+)"),
                    ("nps", r"^nodes/s ratio: ([\d.]+)")):
        mm = re.search(rx, sec, re.M)
        if mm:
            res[key] = mm.group(mm.lastindex)
    mm = re.search(r"^attempts gained by %s .*?: (\d+)" % re.escape(other), txt, re.M)
    if mm:
        res["gained"] = int(mm.group(1))
    comp = 0
    for t in re.finditer(r"^\s+(REFUSED|CAPPED|ERROR)\s+->\s+(OPT|UNSAT|SAT)\s+(\d+)", sec, re.M):
        comp += int(t.group(3))
    res["gained_complete"] = comp
    return res


def rank_cells(tdir, a):
    # The fixed-category file, whichever name it has (read_series.sh writes a free arm's as rank_<L>fd_).
    cells, total = [], 0.0
    for y in YEARS:
        t = rank_file_text([tdir], ["rank_%sfd_%d.txt" % (a["label"], y), "rank_%s_%d.txt" % (a["label"], y)], "fd")
        rank = ent = None
        score = 0.0
        if t is not None:
            m = re.search(r"category, (\d+) entrants", t)
            ent = int(m.group(1)) if m else None
            m = re.search(r"^\s*(\d+)\s+baguette\S*\s+([\d.]+)", t, re.M)
            if m:
                rank, score = int(m.group(1)), float(m.group(2))
        cells.append((rank, ent))
        total += score
    return cells, total


# ------------------------------------------------------------ the comparison tables (D-0281)

MEMORY_CRASH = re.compile(r"bad_alloc|out of memory|Out_of_memory|Cannot allocate memory", re.I)
SOLVER_NAME = {"baguette": "baguette", "gcs": "GCS", "chuffed": "Chuffed"}


def arm_search(a, arms):
    f = " %s " % a["flags"]
    if " --fixed-search " in f:
        return "fixed"
    if " -f " in f:
        return "free"
    if a.get("default_search") in ("free", "fixed"):
        return a["default_search"]
    return "free" if any("--fixed-search" in b["flags"] for b in arms) else "fixed"


def classify_cmp(r, proof):
    """One instance of one column, as the comparison tables count it (a partition)."""
    if r is None or r["status"] in INPUT:
        return "flatten"
    s, v = r["status"], r["verdict"]
    if (s == "SAT" and ":" in r["obj"]) or (s == "TIMEOUT" and (has_value(r) or r["nsols"] not in ("", "-", "0"))):
        return "t_sol"
    if s in COMPLETE:
        if not proof:
            return "c_unverified"
        return {"VERIFIED": "c_verified", "REJECTED": "c_rejected", "TIMEOUT-CHECK": "c_checktime"}.get(v, "c_checkerr")
    if s == "TIMEOUT":
        return "t_nosol"
    if s == "REFUSED":
        # baguette exits 5 on a resource budget (D-0248): its memory budget, a clean refusal; 2 and 3
        # are a model it does not take. A competitor's REFUSED is its own "unsupported" message.
        return "mem_refusal" if r["solver"] == "baguette" and r["detail"].startswith("rc=5") else "refused"
    if s == "ERROR":
        return "mem_crash" if MEMORY_CRASH.search(r["detail"]) else "crash"
    return "unknown"


def comp_conf(d):
    c = {"arms": []}
    for line in open(os.path.join(d, "series.conf")):
        line = line.rstrip("\n")
        if "=" not in line:
            continue
        k, v = line.split("=", 1)
        if k == "arm":
            label, solver, proof, flags = (v.split(":", 3) + ["", "", ""])[:4]
            c["arms"].append(dict(label=label, solver=solver, proof=proof == "proof", flags=flags.strip()))
        else:
            c[k] = v
    return c


def rank_file_text(dirs, names, category):
    for d in dirs:
        for n in names:
            p = os.path.join(d, n)
            if os.path.exists(p):
                t = open(p, errors="replace").read()
                if "== %s category" % category in t:
                    return t
    return None


def rank_of(text):
    """(rank, official entrants, score) of the INSERTED entrant of one challenge_rank.py output."""
    if text is None:
        return None, None, 0.0
    m = re.search(r"category, \d+ entrants \((\d+) official", text)
    off = int(m.group(1)) if m else None
    m = re.search(r"^\s*(\d+)\s+\S+\s+([\d.]+)\s+.*INSERTED\s*$", text, re.M)
    return (int(m.group(1)), off, float(m.group(2))) if m else (None, off, 0.0)


def decomposed(path):
    if not path or not os.path.exists(path):
        return None
    m = re.search(r"^# decomposed: (\d+) of (\d+)", open(path).read(), re.M)
    return int(m.group(1)) if m else None


def comparison_columns(tdir, c, search, comp_dir, globals_path):
    """The four columns of one search: baguette with proof, GCS, baguette --no-proof, Chuffed."""
    cc = comp_conf(comp_dir)
    arms = c["arms"]
    date = series_date(c, "?")
    cols = []
    for proof, comp in ((True, "gcs"), (False, "chuffed")):
        a = next((x for x in arms if x["proof"] == proof and arm_search(x, arms) == search), None)
        if a is None:
            raise SystemExit("readme_table: the series has no %s arm %s proof" % (search, "with" if proof else "without"))
        cols.append(dict(solver="baguette", proof=proof, rows=[r for r in rows_of(tdir, a["label"]) if r["solver"] == "baguette"],
                         binary=c.get("binary_md5_%s" % a["label"], c.get("binary_md5", "?"))[:8],
                         date=c.get("date_%s" % a["label"], date), record=c.get("record_%s" % a["label"]), flags=a["flags"],
                         rankdirs=[tdir], ranknames=lambda y, L=a["label"]: ["rank_%sfree_%d.txt" % (L, y), "rank_%s_%d.txt" % (L, y),
                                                                             "rank_%sfd_%d.txt" % (L, y)],
                         decomposed=decomposed(globals_path)))
        b = next((x for x in cc["arms"] if x["solver"] == comp), None)
        if b is None:
            raise SystemExit("readme_table: %s has no %s arm" % (comp_dir, comp))
        cols.append(dict(solver=comp, proof=b["proof"], rows=[r for r in rows_of(comp_dir, b["label"]) if r["solver"] == comp],
                         binary=cc.get("%s_md5" % comp, "?")[:8], date=cc.get("date_%s" % b["label"], cc.get("date", "?")), record=cc.get("record", "D-????"),
                         flags=b["flags"], rankdirs=[comp_dir, os.path.join(comp_dir, "rank")],
                         ranknames=lambda y, L=b["label"]: ["rank_%s_%d.txt" % (L, y)],
                         decomposed=decomposed(os.path.join(comp_dir, "globals_%s.txt" % comp))))
    return [cols[0], cols[1], cols[2], cols[3]]


def col_title(k, record):
    proof = "with proof" if k["proof"] else ("`--no-proof`" if k["solver"] == "baguette" else "no proof")
    flags = " `%s`" % k["flags"] if k["flags"] and k["solver"] != "baguette" else ""
    return "%s%s, %s (`%s`, %s, %s)" % (SOLVER_NAME[k["solver"]], flags, proof, k["binary"], k["date"], k["record"] or record)


def comparison(tdir, c, search, comp_dir, globals_path, record):
    cols = comparison_columns(tdir, c, search, comp_dir, globals_path)
    universe = sorted({r["id"] for a in c["arms"] for r in rows_of(tdir, a["label"])})
    counts = []
    for k in cols:
        by = {r["id"]: r for r in k["rows"]}
        extra = set(by) - set(universe)
        assert not extra, "%s rows outside the series' instances: %s" % (k["solver"], sorted(extra)[:3])
        n = {}
        for i in universe:
            t = classify_cmp(by.get(i), k["proof"])
            n[t] = n.get(t, 0) + 1
        n["_rejected"] = sum(1 for r in k["rows"] if r["verdict"] == "REJECTED")
        n["_complete"] = sum(v for t, v in n.items() if t.startswith("c_"))
        tot = sum(v for t, v in n.items() if not t.startswith("_"))
        assert tot == len(universe), (k["solver"], tot, len(universe))
        counts.append(n)
    rows = [
        ("Complete answers (optimal, UNSAT, or a solution of a satisfaction model)", "_complete", "_complete"),
        ("of which the proof is verified", "c_verified", None),
        ("of which VeriPB hit its time limit (3 600 s)", "c_checktime", None),
        ("of which VeriPB failed (its memory, or another error)", "c_checkerr", None),
        ("of which the proof is rejected", "c_rejected", None),
        ("Solver timeout at 1 200 s with a solution, not complete", "t_sol", "t_sol"),
        ("Solver timeout, no solution", "t_nosol", "t_nosol"),
        ("Incompatible: not flattened by the solver's own library", "flatten", "flatten"),
        ("Incompatible: refused by the solver", "refused", "refused"),
        ("Memory: a clean refusal", "mem_refusal", "mem_refusal"),
        ("Memory: a crash", "mem_crash", "mem_crash"),
        ("Crash", "crash", "crash"),
        ("No cause recorded", "unknown", "unknown"),
    ]
    out = ["| Instances | " + " | ".join(col_title(k, record) for k in cols) + " |", "|---|" + "---|" * len(cols)]
    for label, key, nokey in rows:
        vals = [n.get(key if k["proof"] else (nokey or ""), 0) for k, n in zip(cols, counts)]
        if key in ("c_rejected", "c_checkerr", "unknown") and not any(vals):
            continue
        cells = []
        for k, n, v in zip(cols, counts, vals):
            if not k["proof"] and nokey is None:
                cells.append("not applicable")
            elif not k["proof"] and key == "_complete":
                cells.append("%s (unverified)" % fmt(v))
            else:
                cells.append(fmt(v))
        out.append("| %s | %s |" % (label, " | ".join(cells)))
    out.append("| **Proofs rejected by VeriPB** | " + " | ".join(
        ("**%s**" % fmt(n["_rejected"])) if k["proof"] else "not applicable" for k, n in zip(cols, counts)) + " |")
    out.append("| Instances that call a global the solver's library does not redefine, so MiniZinc decomposes it | "
               + " | ".join(fmt(k["decomposed"]) if k["decomposed"] is not None else "-" for k in cols) + " |")
    # Ranks, in this search's category.
    category = "free" if search == "free" else "fd"
    ranks = []
    for k in cols:
        cells, total = [], 0.0
        for y in YEARS:
            dirs = k["rankdirs"]
            rk, off, sc = rank_of(rank_file_text(dirs, k["ranknames"](y), category))
            cells.append((rk, off))
            total += sc
        ranks.append((k, cells, total))
    rk = ["| Edition | " + " | ".join(str(y) for y in YEARS) + " |", "|---|" + "---|" * len(YEARS)]
    offs = [max((cells[i][1] or 0) for _, cells, _ in ranks) for i in range(len(YEARS))]
    rk.append("| official entrants | " + " | ".join(str(o) if o else "-" for o in offs) + " |")
    for k, cells, _ in ranks:
        name = "%s, %s" % (SOLVER_NAME[k["solver"]], "with proof" if k["proof"] else "without proof")
        rk.append("| %s | %s |" % (name, " | ".join(str(r) if r else "-" for r, _ in cells)))
    scores = ", ".join("%s %s" % (fmt(round(t)), "%s %s" % (SOLVER_NAME[k["solver"]], "with proof" if k["proof"] else "without proof"))
                       for k, _, t in ranks)
    return out, rk, scores, len(universe), counts, cols


def comparison_section(tdir, c, search, comp_dir, globals_path, record):
    tab, rk, scores, n, counts, cols = comparison(tdir, c, search, comp_dir, globals_path, record)
    L = []
    if search == "free":
        L.append("### Free search: baguette, GCS and Chuffed")
        L.append("")
        L.append("baguette's default search (the free search since D-0261) against GCS `-f` and Chuffed `-f`, "
                 "on the same %s instances. A complete answer with a proof counts only when VeriPB verifies the proof. "
                 "GCS does not learn in these runs (its `--restarts`, which keeps nogoods across restarts, is off by "
                 "default and was not set), while Chuffed and baguette learn from conflicts. Chuffed logs no proof." % fmt(n))
    else:
        L.append("### Fixed search: baguette, GCS and Chuffed")
        L.append("")
        L.append("All four follow the model's search annotation (baguette `--fixed-search`, GCS and Chuffed without `-f`), "
                 "on the same %s instances. The same tree for all three is the controlled measure of propagation and "
                 "proof logging. Chuffed logs no proof." % fmt(n))
    L.append("")
    L += tab
    L.append("")
    L.append("The rows from the complete answers to the crashes add up to the %s instances (checked when this table "
             "was written); the \"of which\" rows split the complete answers. The last row is not an outcome. It counts "
             "the instances whose model calls at least one global constraint (`tools/compare/challenge_globals.py`, "
             "with that solver's library) for which the library has no `fzn_` redefinition, so that MiniZinc's standard "
             "library decomposes it. A redefinition can itself be a decomposition (baguette's `bin_packing`, `diffn`, "
             "`nvalue` and `lex` are), so the row is a lower bound." % fmt(n))
    L.append("")
    L.append("Rank in the %s category of each edition, each solver inserted alone among that year's official "
             "entrants by `tools/compare/challenge_rank.py` (a complete answer whose proof is not verified is "
             "demoted, for GCS as for baguette):" % ("free-search" if search == "free" else "fixed-search"))
    L.append("")
    L += rk
    L.append("")
    L.append("Score summed over the sixteen editions: %s." % scores)
    L.append("")
    return L


def section(tdir, record, previous, notes, free_dir=None, fixed_dir=None, globals_path=None,
            fixed_series=None, fixed_record=None):
    c = conf(tdir)
    arms = c["arms"]
    data = {a["label"]: rows_of(tdir, a["label"]) for a in arms}
    tab, n, cols = outcome_table(c, data)
    L = ["## Performance on the MiniZinc Challenge", ""]
    date = series_date(c, "")
    L.append("All sixteen editions of the MiniZinc Challenge (2011 to 2026, 1 600 instances, %s flattened), "
             "run with the Challenge's own settings: 1 200 s per instance, 16 GiB of memory, one thread, on an "
             "AMD EPYC 7643. An answer with a proof counts only when VeriPB verifies the proof. Measured on %s "
             "(`docs/DECISIONS.md` %s, %s binary `%s`, commit `%s`)." % (
                 fmt(n), date.replace("-", "-", 1), record, "flambda" if "flambda" in c.get("build", "") else "release",
                 c.get("binary_md5", "?")[:8], c.get("commit", "?")[:7]))
    L.append("")
    if globals_path is None and os.path.exists(os.path.join(tdir, "globals_baguette.txt")):
        globals_path = os.path.join(tdir, "globals_baguette.txt")
    for search, d in (("free", free_dir), ("fixed", fixed_dir)):
        if d and search == "fixed" and fixed_series:
            ft = os.path.join(fixed_series, "tables") if os.path.exists(os.path.join(fixed_series, "tables", "series.conf")) else fixed_series
            L += comparison_section(ft, conf(ft), search, d, globals_path, fixed_record or "D-????")
        elif d:
            L += comparison_section(tdir, c, search, d, globals_path, record)
    if free_dir or fixed_dir:
        L.append("### The series: baguette's %s arms" % {2: "two", 3: "three", 4: "four"}.get(len(arms), str(len(arms))))
        L.append("")
    L += tab
    L.append("")
    L.append("The first rows down to the rejected proofs add up to the %s instances, checked when this table was written. "
             "A check that ran out of time or memory is the checker's limit, not a rejected proof, so it is counted apart." % fmt(n))
    L.append("")
    # Cost of proof.
    first = arms[0]
    nop = next((a for a in arms[1:] if not a["proof"]), None)
    pair = parse_pair(tdir, first["label"], nop["label"]) if nop and first["proof"] else None
    if pair and "wall" in pair:
        L.append("What proof logging costs, over the instances both runs complete, comparing the run without "
                 "proof to the run with proof:")
        L.append("")
        L += ["| | median ratio (no proof / proof) |", "|---|---|",
              "| wall time | %s |" % pair["wall"], "| peak memory | %s |" % pair.get("rss", "-"),
              "| nodes per second | %s |" % pair.get("nps", "-"), ""]
        L.append("Without proof, %s instances that hit the memory budget or a crash "
                 "with proof become ordinary attempts, and %s of them end with a complete answer." % (
                     fmt(pair.get("gained", 0)), fmt(pair["gained_complete"])))
        L.append("")
    sizes = sorted(int(r["pbp"]) for a in arms if a["proof"] for r in data[a["label"]]
                   if r["verdict"] == "VERIFIED" and r["pbp"].isdigit())
    if sizes:
        L.append("The %s verified proofs (all proof arms) have a median size of %s, the largest is %s and "
                 "together they were %s. They are deleted once checked, their sizes stay in the tables." % (
                     fmt(len(sizes)), size(statistics.median(sizes)), size(sizes[-1]), size(sum(sizes))))
        L.append("")
    if free_dir or fixed_dir:
        # Every arm's rank is in the comparison table of its search, in that search's category.
        L.append("baguette's score summed over the sixteen editions, each arm in the category of its search: "
                 + ", ".join("%s %s" % (fmt(round(sum(rank_of(rank_file_text(
                     [tdir], ["rank_%sfree_%d.txt" % (a["label"], y), "rank_%s_%d.txt" % (a["label"], y),
                              "rank_%sfd_%d.txt" % (a["label"], y)], "free" if arm_search(a, arms) == "free" else "fd"))[2]
                     for y in YEARS))), score_label(a) + " (%s category)" % arm_search(a, arms)) for a in arms) + ".")
        L.append("")
        return tail(L, previous, notes)
    # Ranks.
    ranks = [(a, rank_cells(tdir, a)) for a in arms]
    ent = None
    for a, (cells, tot) in ranks:
        for r, e in cells:
            pass
    ent_cells = ranks[0][1][0]
    L.append("Rank in the fixed-search category of each edition, scored against that year's official entrants "
             "by `tools/compare/challenge_rank.py` (the free-search arm is scored in this category too, so the rows compare):")
    L.append("")
    L.append("| Edition | " + " | ".join(str(y) for y in YEARS) + " |")
    L.append("|---|" + "---|" * len(YEARS))
    L.append("| entrants | " + " | ".join(str(e) if e else "-" for r, e in ent_cells) + " |")
    for a, (cells, tot) in ranks:
        L.append("| %s | %s |" % (arm_title(a).replace("Default search, ", "").replace("Free search `-f`, ", "`-f`, ")
                                  .replace("`--no-proof`", "without proof"),
                                  " | ".join(str(r) if r else "-" for r, e in cells)))
    L.append("")
    L.append("The other entrants do not log proofs. baguette's score summed over the sixteen editions is "
             + ", ".join("%s %s" % (fmt(round(t)), score_label(a)) for a, (cells, t) in ranks)
             + ".")
    L.append("")
    return tail(L, previous, notes)


def tail(L, previous, notes):
    if previous:
        L.append(previous)
        L.append("")
    if notes:
        L.append(open(notes).read().rstrip("\n"))
        L.append("")
    return "\n".join(L)


def main(argv):
    if not argv or argv[0].startswith("-"):
        print(__doc__)
        return 2
    d = argv[0]
    tdir = os.path.join(d, "tables") if os.path.exists(os.path.join(d, "tables", "series.conf")) else d
    opt = {"--record": "D-????", "--previous": None, "--notes": None, "--readme": None,
           "--free-competitors": None, "--fixed-competitors": None, "--globals": None,
           "--fixed-series": None, "--fixed-record": None}
    i = 1
    while i < len(argv):
        opt[argv[i]] = argv[i + 1]
        i += 2
    for k in opt:
        if k not in ("--record", "--previous", "--notes", "--readme", "--free-competitors", "--fixed-competitors", "--globals",
                     "--fixed-series", "--fixed-record"):
            raise SystemExit("readme_table: unknown option %s" % k)
    s = section(tdir, opt["--record"], opt["--previous"], opt["--notes"], opt["--free-competitors"],
                opt["--fixed-competitors"], opt["--globals"], opt["--fixed-series"], opt["--fixed-record"])
    if opt["--readme"]:
        t = open(opt["--readme"]).read()
        m = re.search(r"^## Performance on the MiniZinc Challenge\n.*?(?=^## )", t, re.S | re.M)
        assert m, "no performance section in %s" % opt["--readme"]
        open(opt["--readme"], "w").write(t[:m.start()] + s + "\n" + t[m.end():])
    else:
        print(s)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
