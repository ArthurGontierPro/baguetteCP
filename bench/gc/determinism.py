#!/usr/bin/env python3
"""M21-memory-T5 (D-0326): the collector's parameters must not change the search. Same binary, same instance, a
node limit (BAGUETTE_NODE_LIMIT), BAGUETTE_DIAG=1, with and without proof, under several OCAMLRUNPARAM values: the
stdout, the search's counters (every `stats:`, `diag:` and `limit:` line of stderr, with every cpu* and wall reading
and the `diag: pb-cpu` line taken out) and, with proof, the md5 of the .pbp and .opb must be equal across them.

    determinism.py jobs FZN_DIR > det.jobs        (the instances and node limits below, the arms ARMS)
    determinism.py compare OUT_DIR                 (one line per instance and mode, EQUAL or the fields that differ)"""
import hashlib, os, re, sys
from collections import defaultdict

CASES = [  # id, node limit (well before the heap budget and the time limit)
    ("2013_league_model40-5-11", 20000),
    ("2016_mrcpsp_j30_53_3", 20000),
    ("2018_on-call-rostering_20s-100d-B", 5000),
    ("2022_accap_accap_a18_f140_t85", 5000),
    ("2017_groupsplitter_u12g1pref1", 150),
    ("2014_smelt_smelt_11", 600),
    ("2022_wordpress_Wordpress12_Offers500", 150),
    ("2026_warehouse_olil4", 5000),
]
ARMS = [
    ("def", "v=0x400"),
    ("o40", "v=0x400:o=40"),
    ("o200", "v=0x400:o=200"),
    ("s1M", "v=0x400:s=1M"),
    ("s4M", "v=0x400:s=4M"),
]


def jobs(fzn):
    for i, n in CASES:
        for mode, flag in (("N", "--no-proof"), ("P", "--proof")):
            for a, rp in ARMS:
                env = "BAGUETTE_NODE_LIMIT=%d,BAGUETTE_DIAG=1,OCAMLRUNPARAM=%s" % (n, rp)
                print("%s.%s%s %s %s %s/%s.baguette.fzn" % (i, a, mode, env, flag, fzn, i))


TIMING = re.compile(r"\b(cpu\w*|wall)=[0-9.]+s?")


def digest(out, name):
    rd = lambda ext: open(os.path.join(out, name + ext), errors="replace").read() if os.path.exists(
        os.path.join(out, name + ext)) else ""
    err = [TIMING.sub("", l) for l in rd(".stderr").splitlines()
           if l.startswith(("stats:", "diag:", "limit:")) and not l.startswith("diag: pb-cpu")]
    h = lambda s: hashlib.md5(s.encode()).hexdigest()[:10]
    nodes = re.search(r"^stats: nodes\s+(\d+)", rd(".stderr"), re.M)
    return dict(stdout=h(rd(".stdout")), counters=h("\n".join(err)), proof=rd(".pbpmd5").strip() or "-",
                nodes=nodes.group(1) if nodes else "-", exit=rd(".exit").strip(),
                rss=(rd(".time").split() + ["-"] * 5)[4])


def compare(out):
    bad = 0
    for i, _ in CASES:
        for mode in "NP":
            d = {a: digest(out, "%s.%s%s" % (i, a, mode)) for a, _ in ARMS}
            diff = [k for k in ("stdout", "counters", "proof", "nodes", "exit") if len({v[k] for v in d.values()}) > 1]
            bad += bool(diff)
            print("%-45s %s nodes=%s %s  peak RSS KB %s" % (
                i, mode, d["def"]["nodes"], "EQUAL" if not diff else "DIFFER in " + ",".join(diff),
                " ".join("%s=%s" % (a, d[a]["rss"]) for a, _ in ARMS)))
    print("instances x modes that differ: %d" % bad)


if __name__ == "__main__":
    jobs(sys.argv[2]) if sys.argv[1] == "jobs" else compare(sys.argv[2])
