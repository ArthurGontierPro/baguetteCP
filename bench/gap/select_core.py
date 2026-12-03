#!/usr/bin/env python3
"""bench/gap/select_core.py -- draw core.lst and guard.lst from gap.tsv (M25-gap-T1, D-0316).

    python3 -I bench/gap/select_core.py [--dir bench/gap]

Deterministic: the same gap.tsv gives the same lists. Both lists are disjoint from
bench/tuning/heldout.lst because gap.tsv is, and the script checks it again.

CORE, at most 3 instances per family over all classes, by quota per primary class
(E 12, A 30, B 24, C 12, D 10, F 24, the unused part of a quota is not given to another class):
  - candidates of a class are its primary rows that have a Chuffed row (E excepted). For B only
    rows where baguette took 10 s or more, so that the ratio is not a ratio of start-up times.
    For F only rows where baguette holds no solution or is 1 % or more away
  - round r gives every family its r-th candidate (largest `gap` first, then md5 of the id).
    Inside a round the families with NO held-out instance come first, then the largest gap
GUARD, 40 instances, baguette complete without proof in 1 to 200 s (so a regression shows inside
a 300 s pass) and verified with proof: primary class G first (the rows where Chuffed is not
complete, then by time ratio), then class s with a ratio of at most 3 ("equal"). One per family,
then a second one per family if 40 is not reached.

Line format of both lists: id, family, kind, class, flags, model, data (tab separated).
"""
import collections
import glob
import hashlib
import os
import sys

QUOTA = [("E", 12), ("A", 30), ("B", 24), ("C", 12), ("D", 10), ("F", 24)]
PER_FAMILY = 3
GUARDS = 40


def md5(s):
    return hashlib.md5(s.encode()).hexdigest()


def fl(x):
    try:
        return float(x)
    except ValueError:
        return None


def main(argv):
    d = argv[argv.index("--dir") + 1] if "--dir" in argv else os.path.dirname(os.path.abspath(__file__))
    root = os.path.dirname(os.path.dirname(os.path.abspath(d)))
    cols, rows = None, []
    for l in open(os.path.join(d, "gap.tsv")):
        if l.startswith("# id\t"):
            cols = l[2:].rstrip("\n").split("\t")
        elif not l.startswith("#"):
            rows.append(dict(zip(cols, l.rstrip("\n").split("\t"))))
    files = {}
    for f in glob.glob(os.path.join(root, "bench/challenge/20*.lst")):
        for l in open(f):
            if not l.startswith("#") and l.strip():
                p = l.rstrip("\n").split("\t")
                files[p[0]] = (p[1], p[2])
    held = {l.split("\t")[0] for l in open(os.path.join(root, "bench/tuning/heldout.lst")) if not l.startswith("#")}

    def ok(r, c):
        if r["class"] != c:
            return False
        if c == "E":
            return True
        if r["ch_status"] in ("-", "FLATTEN-FAIL", "ERROR"):
            return False
        if c == "B":
            return (fl(r["bn_time"]) or 0) >= 10
        if c == "F":
            return float(r["gap"]) >= 0.01
        return True

    used = collections.Counter()
    core = []
    for c, quota in QUOTA:
        byfam = collections.defaultdict(list)
        for r in rows:
            if ok(r, c):
                byfam[r["family"]].append(r)
        for f in byfam:
            byfam[f].sort(key=lambda r: (-float(r["gap"]), md5(r["id"])))
        got, rnd = 0, 0
        while got < quota and any(len(v) > rnd for v in byfam.values()):
            fams = [f for f in byfam if len(byfam[f]) > rnd]
            fams.sort(key=lambda f: (int(byfam[f][rnd]["family_in_heldout"]), -float(byfam[f][rnd]["gap"]), f))
            for f in fams:
                if got >= quota:
                    break
                if used[f] >= PER_FAMILY:
                    continue
                core.append(byfam[f][rnd])
                used[f] += 1
                got += 1
            rnd += 1
    chosen = {r["id"] for r in core}
    cand = [r for r in rows if r["id"] not in chosen
            and (r["class"] == "G" or (r["class"] == "s" and float(r["ratio_bn_ch"]) <= 3))
            and r["bn_status"] in ("OPT", "UNSAT", "SAT") and 1 <= (fl(r["bn_time"]) or 0) <= 200
            and r["bp_verdict"].startswith("VERIFIED") and (r["kind"] == "SAT" or r["bn_status"] != "SAT")]
    cand.sort(key=lambda r: (r["class"] != "G", r["ratio_bn_ch"] != "-", fl(r["ratio_bn_ch"]) or 0, md5(r["id"])))
    guard, seen = [], collections.Counter()
    for cap in (1, 2):
        for r in cand:
            if seen[r["family"]] < cap and len(guard) < GUARDS and r not in guard:
                guard.append(r)
                seen[r["family"]] += 1
    for name, lst, what in (("core.lst", core, "the CORE workload"), ("guard.lst", guard, "the GUARD list")):
        assert not held & {r["id"] for r in lst}
        with open(os.path.join(d, name), "w") as f:
            f.write("# bench/gap/%s: %s (select_core.py, D-0316). Not a verdict set, see README.md\n" % (name, what))
            f.write("# id\tfamily\tkind\tclass\tflags\tmodel\tdata\n")
            for r in sorted(lst, key=lambda r: r["id"]):
                f.write("\t".join([r["id"], r["family"], r["kind"], r["class"], r["flags"], *files[r["id"]]]) + "\n")
    print("core %d" % len(core), dict(collections.Counter(r["class"] for r in core)),
          "families %d" % len({r["family"] for r in core}),
          "no-heldout-family %d" % sum(1 for r in core if r["family_in_heldout"] == "0"))
    print("guard %d" % len(guard), "chuffed-not-complete %d" % sum(1 for r in guard if r["ratio_bn_ch"] == "-"))


if __name__ == "__main__":
    main(sys.argv[1:])
