#!/usr/bin/env python3
"""Calibration of baguette's Challenge ranks: how fast our node is next to each edition's
machines, measured with Chuffed, and baguette's free-category ranks with that measure applied
(M17-bench-series, 2026-12-04; the note is in bench/series/HISTORY.md).

    calibrate_ranks.py [--archive=DIR] [--lists=DIR] [--cal-free=DIR] [--cal-fixed=DIR]
                       [--free-logs=WATCH,DRIVER] [--fixed-logs=WATCH,DRIVER]
                       [--arm=LABEL=DIR] [--arm-trusted=LABEL=DIR] ...

--archive is the official results (results/<YEAR>.json), --lists bench/challenge (<YEAR>.lst).
--cal-free and --cal-fixed hold one compare_run.sh directory per edition (<DIR>/<YEAR>/results.tsv
and flatten.tsv) of a Chuffed run on our node, `-f` for the free one. --free-logs and --fixed-logs are
that run's watch.log (a `load=` sample every 5 minutes) and driver.log (`=== <time> arm H <YEAR>
start|end`), for the mean load while each edition ran. Each --arm is a baguette run directory with
one sub-directory per edition, scored as challenge_rank.py scores it (an OPT or UNSAT whose proof is
not VERIFIED is demoted); --arm-trusted takes the rows as printed (a --no-proof arm). The defaults
are the runs of D-0281 (free), D-0211 (fixed), D-0310 arm A, D-0306 arms A and C; the two Chuffed
directories are copies (results.tsv and flatten.tsv only) of /scratch/arthur/readme-free/H and
/scratch/arthur/node07-gcs/H on fataepyc-07, whose /scratch can be wiped.

Every score is challenge_rank.py's own (its pair_score, quality, our_answer are imported, and the
time rule per edition is its rule_for), so the raw ranks printed here are the published ones
(checked on 2026-12-04 against the rank_*free_<YEAR>.txt of the three arms).

Part 1, per edition and category: our Chuffed in the place of the official Chuffed entry (the
official one removed, ours inserted, the other entrants unchanged) and the official entry's rank;
the time ratio ours / official on the instances both completed (geometric mean, a 95 % interval on
the mean of the logs, the count); the complete answers only ours has and only the official has; how
many of ours completed after the edition's own limit (900 s in 2011 to 2014, where our runs had
1 200 s); the mean load of our node while the edition ran.

Part 2, per baguette arm and edition, the free-category rank four ways:
  raw      challenge_rank.py's procedure, 1 200 s (the published rank)
  limit    the edition's own limit (900 s in 2011 to 2014): a complete answer after it is not one
  ed       each complete answer's time (wall + flatten) divided by the edition's free ratio r, so
           that it reads in that edition's machine time, and the edition's limit; a time that then
           passes the limit is no longer complete: an OPT becomes an incumbent with its final
           objective (optimistic, the objective at the earlier cut is not recorded), an UNSAT or a
           SAT answer becomes UNK
  era      the same with the free ratio pooled over 2011-2020 or over 2021-2026 instead of the
           edition's own (the step between the two is the one finding both Chuffed runs repeat)
With r > 1 (our node slower) the scaling shortens times and cannot turn a timeout into an answer,
so the scaled rank is then a lower bound; with r < 1 it is the demotions that move the rank.
Part 2 also prints our Chuffed through the `ed` and `era` corrections: the check that they bring
it back near the official entry (circular for `ed` on the instances both completed, not on the
answers the limit takes away).

Python 3.8+, standard library; imports tools/compare/challenge_rank.py and compare.py.
"""
import math
import os
import re
import sys
from datetime import datetime

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(REPO, "tools", "compare"))
import challenge_rank as CR  # noqa: E402
import compare  # noqa: E402

RES = "/cluster/arthur/baguette-results"
DEFAULTS = {
    "archive": "/scratch/arthur/mznc-archive/results",
    "lists": os.path.join(REPO, "bench", "challenge"),
    "cal-free": RES + "/calib-20261204/chuffed-free-d0281",
    "cal-fixed": RES + "/calib-20261204/chuffed-fixed-d0211",
    "free-logs": RES + "/readme/free-d0281/watch.log," + RES + "/readme/free-d0281/driver.log",
    "fixed-logs": RES + "/node07-gcs/watch.log," + RES + "/node07-gcs/driver.log",
}
DEFAULT_ARMS = [("D-0310 A", RES + "/series5/run/A", False),
                ("D-0306 A", RES + "/series4/run/A", False),
                ("D-0306 C", RES + "/series4/run/C", True)]
YEARS = range(2011, 2027)
RUN_LIMIT = 1200


# ------------------------------------------------------------------ loads

def ts(s):
    return datetime.fromisoformat(s.strip())


def load_windows(logs):
    """{year: mean load} over the samples of watch.log inside the edition's arm H window."""
    if not logs:
        return {}
    watch, driver = logs.split(",")
    samples = []
    for l in open(watch):
        m = re.search(r"load=([0-9.]+)", l)
        if m:
            samples.append((ts(l.split()[0]), float(m.group(1))))
    win = {}
    for l in open(driver):
        m = re.match(r"=== (\S+) arm H (\d{4}) (start|end)", l)
        if m:
            win.setdefault(int(m.group(2)), {})[m.group(3)] = ts(m.group(1))
    out = {}
    for y, w in win.items():
        xs = [v for t, v in samples if "start" in w and "end" in w and w["start"] <= t <= w["end"]]
        if xs:
            out[y] = sum(xs) / len(xs)
    return out


# ------------------------------------------------------------------ answers

def limit_of(R, rule):
    """The edition's own limit in seconds, read from its data: 900 when no stored time passes
    900 s (2011 to 2014), else 1 200 (a few stored times of 2019 and 2020 pass it by seconds)."""
    mx = 0.0
    for s in range(len(R["solvers"])):
        for t in R["times"][s]:
            v = CR.to_ms(t, rule)
            if v is not None:
                mx = max(mx, v)
    return 900 if mx <= 900000 else RUN_LIMIT


def ms_of(secs, rule):
    if rule["time"] == "sec-allornothing":
        return CR.to_ms(int(round(secs)), rule)
    return int(round(secs * 1000))


def answers_of(R, rule, lst, runs, solver, demote, factor=1.0, limit_s=RUN_LIMIT):
    """{idx: (status, ms, obj)}; factor 1 and limit 1200 is challenge_rank.py's our_answer."""
    kinds = CR.kind_of(R)
    out, late = {}, 0
    for i in range(len(R["benchmarks"])):
        kind = kinds[i][0]
        li = lst.get(i)
        r = runs.get((li["id"], solver)) if li else None
        a = CR.our_answer(r, kind, RUN_LIMIT, rule, demote)[:3]
        if factor != 1.0 or limit_s != RUN_LIMIT:
            if CR.quality(a[0], kind, a[2])[0] == 2 and r is not None and r["status"] != "TIMEOUT":
                secs = (float(r["wall_s"] or 0) + float(r.get("flatten_s") or 0)) / factor
                if secs > limit_s:
                    late += 1
                    if a[0] == "SC" and kind != "SAT":
                        val = compare.objval(r)[1]
                        a = ("S", ms_of(limit_s, rule), str(val) if val is not None else " ")
                    else:
                        a = ("UNK", ms_of(limit_s, rule), " ")
                else:
                    a = (a[0], ms_of(min(secs, limit_s), rule), a[2])
            elif a[0] != "UNK":
                a = (a[0], ms_of(limit_s, rule), a[2])
        out[i] = a
    return out, late


# ------------------------------------------------------------------ ranking

class Edition:
    def __init__(self, year, opts):
        self.year = year
        self.R = CR.load_results(os.path.join(opts["archive"], "%d.json" % year))
        self.rule = CR.rule_for(year, self.R)
        self.lst = CR.load_list(os.path.join(opts["lists"], "%d.lst" % year))
        self.kinds = CR.kind_of(self.R)
        self.nb = len(self.R["benchmarks"])
        self.limit = limit_of(self.R, self.rule)
        self.official = {}
        for s, name in enumerate(self.R["solvers"]):
            self.official[name] = {i: CR.official_answer(self.R, s, i, self.rule) for i in range(self.nb)}
        self._pair = {}

    def names(self, category):
        mask = {"fd": "fd_solvers", "free": "free_solvers"}[category]
        return [n for s, n in enumerate(self.R["solvers"]) if self.R[mask][s]]

    def chuffed(self, category):
        for n in self.names(category):
            if n.lower() == "chuffed-%s" % category:
                return n
        return None

    def pair(self, a, b):
        """Summed score of official a against official b, cached."""
        k = (a, b)
        if k not in self._pair:
            A, B = self.official[a], self.official[b]
            self._pair[k] = sum(CR.pair_score(A[i], B[i], self.kinds[i][0], self.rule)
                                for i in range(self.nb))
        return self._pair[k]

    def ranks(self, category, extra, drop=()):
        """{name: rank} over the category's official entrants minus `drop`, plus `extra`, sorted
        as challenge_rank.rank_category sorts (officials first in the data's order, then extras)."""
        names = [n for n in self.names(category) if n not in drop]
        allnames = names + list(extra)
        ans = dict((n, self.official[n]) for n in names)
        ans.update(extra)
        score = dict((n, 0.0) for n in allnames)
        for a in names:
            score[a] = sum(self.pair(a, b) for b in names if b != a)
        for e in extra:
            for i in range(self.nb):
                kind = self.kinds[i][0]
                for b in allnames:
                    if b == e:
                        continue
                    score[e] += CR.pair_score(ans[e][i], ans[b][i], kind, self.rule)
                    if b not in extra:
                        score[b] += CR.pair_score(ans[b][i], ans[e][i], kind, self.rule)
        order = sorted(allnames, key=lambda n: -score[n])
        return dict((n, k + 1) for k, n in enumerate(order)), len(allnames)


# ------------------------------------------------------------------ part 1

def calibrate(ed, category, caldir):
    """Chuffed on our node against the official chuffed-<category> entry of the edition."""
    off = ed.chuffed(category)
    d = os.path.join(caldir, str(ed.year))
    if off is None or not os.path.isfile(os.path.join(d, "results.tsv")):
        return None
    runs = load_runs_quiet(d)
    ours, _ = answers_of(ed.R, ed.rule, ed.lst, runs, "chuffed", False)
    ratios, only_ours, only_off, past = [], 0, 0, 0
    for i in range(ed.nb):
        kind = ed.kinds[i][0]
        o, a = ed.official[off][i], ours[i]
        qo, qa = CR.quality(o[0], kind, o[2])[0] == 2, CR.quality(a[0], kind, a[2])[0] == 2
        if qo and qa and o[1] and a[1] and o[1] > 0 and a[1] > 0:
            ratios.append(a[1] / o[1])
        only_ours += qa and not qo
        only_off += qo and not qa
        past += qa and a[1] is not None and a[1] > ed.limit * 1000
    logs = [math.log(x) for x in ratios]
    n = len(logs)
    m = sum(logs) / n if n else 0.0
    sd = math.sqrt(sum((x - m) ** 2 for x in logs) / (n - 1)) if n > 1 else 0.0
    half = 1.96 * sd / math.sqrt(n) if n else 0.0
    off_rank, n_off = ed.ranks(category, {})
    rk, n_rep = ed.ranks(category, {"ours": ours}, drop=(off,))
    return {"official": off, "off_rank": off_rank[off], "n": n_off, "ours_rank": rk["ours"],
            "ratio": math.exp(m), "lo": math.exp(m - half), "hi": math.exp(m + half), "count": n,
            "only_ours": only_ours, "only_off": only_off, "past_limit": past, "runs": runs}


def load_runs_quiet(d):
    """challenge_rank.load_runs without its partial-run warning (a missing DONE marker is
    reported here by the row count instead)."""
    rows, _done = compare.load(d)
    flat = {}
    for l in compare.read(os.path.join(d, "flatten.tsv")).splitlines():
        f = l.split("\t")
        if len(f) >= 8 and f[2] == "OK":
            try:
                flat[(f[0], f[1])] = float(f[7])
            except ValueError:
                pass
    out = {}
    for r in rows:
        r["flatten_s"] = flat.get((r["id"], r["solver"]), 0.0)
        out[(r["id"], r["solver"])] = r
    return out


# ------------------------------------------------------------------ main

def main(argv):
    opts = dict(DEFAULTS)
    arms = []
    for a in argv[1:]:
        if not a.startswith("--") or "=" not in a:
            sys.stderr.write(__doc__)
            return 2
        k, v = a[2:].split("=", 1)
        if k in ("arm", "arm-trusted"):
            label, d = v.split("=", 1)
            arms.append((label, d, k == "arm-trusted"))
        elif k in opts:
            opts[k] = v
        else:
            sys.stderr.write("unknown option --%s\n" % k)
            return 2
    arms = arms or DEFAULT_ARMS
    loads = {"free": load_windows(opts["free-logs"]), "fd": load_windows(opts["fixed-logs"])}
    eds = dict((y, Edition(y, opts)) for y in YEARS)

    print("== Part 1: Chuffed on our node in the place of the official Chuffed entry")
    print("ratio = ours / official time on the instances both completed, geometric mean [95 %% interval] (n);")
    print("only = complete answers only ours / only the official has; >lim = ours complete after the")
    print("edition's own limit; load = mean load of our node while the edition ran.")
    cal = {}
    pooled = {}
    for category, caldir in (("free", opts["cal-free"]), ("fd", opts["cal-fixed"])):
        print("\n-- %s category (%s)" % (category, caldir))
        print("%4s %5s %8s %8s  %-22s %9s %5s %7s" % ("year", "limit", "official", "ours", "ratio [95 %] (n)",
                                                       "only o/O", ">lim", "load"))
        for y in YEARS:
            c = calibrate(eds[y], category, caldir)
            cal[(category, y)] = c
            if c is None:
                print("%4d  no official chuffed-%s entry or no run" % (y, category))
                continue
            era = "2011-2020" if y <= 2020 else "2021-2026"
            pooled.setdefault((category, era), []).append((c["ratio"], c["count"]))
            ld = loads[category].get(y)
            print("%4d %5d %4d / %2d %4d / %2d  %4.2f [%4.2f, %4.2f] (%2d) %4d / %-3d %4d %7s"
                  % (y, eds[y].limit, c["off_rank"], c["n"], c["ours_rank"], c["n"], c["ratio"], c["lo"],
                     c["hi"], c["count"], c["only_ours"], c["only_off"], c["past_limit"],
                     "%.0f" % ld if ld is not None else "-"))
    print("\npooled (geometric mean of the per-instance ratios, weighted by count):")
    era_r = {}
    for (category, era), xs in sorted(pooled.items()):
        n = sum(k for _, k in xs)
        g = math.exp(sum(k * math.log(r) for r, k in xs) / n)
        print("   %-4s %s: %.2f over %d instances" % (category, era, g, n))
        if category == "free":
            era_r[era] = g

    print("\n== Part 2: free-category rank, raw (published) / limit / ed / era, the corrections of the")
    print("docstring; r = the edition's free ratio, R = the era's; (lost) = complete answers the")
    print("limit / ed / era corrections take away; n = entrants with the inserted one")
    blocks = [(label, d, trusted, "baguette") for label, d, trusted in arms]
    blocks.append(("Chuffed ours, in the official's place", opts["cal-free"], True, "chuffed"))
    for label, d, trusted, solver in blocks:
        print("\n-- %s (%s)" % (label, d))
        print("%4s %5s %5s %5s %3s  %-19s %-12s" % ("year", "r", "R", "limit", "n", "raw/limit/ed/era",
                                                     "lost"))
        for y in YEARS:
            ed = eds[y]
            c = cal[("free", y)]
            r = c["ratio"] if c else 1.0
            R = era_r["2011-2020" if y <= 2020 else "2021-2026"]
            runs = c["runs"] if solver == "chuffed" else load_runs_quiet(os.path.join(d, str(y)))
            drop = (c["official"],) if solver == "chuffed" else ()
            demote = solver == "baguette" and not trusted
            ks, lost = [], []
            for factor, limit_s in ((1.0, RUN_LIMIT), (1.0, ed.limit), (r, ed.limit), (R, ed.limit)):
                a, late = answers_of(ed.R, ed.rule, ed.lst, runs, solver, demote, factor, limit_s)
                k, n = ed.ranks("free", {"x": a}, drop=drop)
                ks.append(k["x"])
                lost.append(late)
            print("%4d %5.2f %5.2f %5d %3d  %2d / %2d / %2d / %2d    %d / %d / %d"
                  % (y, r, R, ed.limit, n, ks[0], ks[1], ks[2], ks[3], lost[1], lost[2], lost[3]))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
