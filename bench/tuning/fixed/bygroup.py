#!/usr/bin/env python3
"""M19-config-T14 (D-0309): the held-out comparison read by the side a family is on in a series.

    ARMS="both nopb vars" bygroup.py IDS.lst HELDOUT.lst OUT_DIR FREE=results.tsv FIXED=results.tsv [MODE]

Each family is `fixed` (the fixed search better on more of its instances in the series than the free one, by
families.py's count), `free` or `level`. For each arm of ARMS and each group: the wins, losses and ties against
`off` in the Challenge's order (arms_compare.verdict: complete, then objective, then time), on the instances
whose runs exist in MODE (N, the default, or P). Standard library only."""
import os, sys, collections
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
sys.path.insert(0, os.path.join(here, "../../../tools/compare"))
import arms_compare as ac
import families


def main(argv):
    ids = [l.strip() for l in open(argv[1]) if l.strip() and not l.startswith("#")]
    fam = {}
    for l in open(argv[2]):
        if l.strip() and not l.startswith("#"):
            f = l.rstrip("\n").split("\t")
            fam[f[0]] = f[1]
    out = argv[3]
    kv = dict(a.split("=", 1) for a in argv[4:] if "=" in a)
    mode = [a for a in argv[4:] if a in ("N", "P")]
    mode = mode[0] if mode else "N"
    free, fixed = families.load(kv["FREE"], True), families.load(kv["FIXED"], True)
    side = collections.Counter()
    for i in set(free) & set(fixed):
        if "FLATTEN-FAIL" in (free[i]["status"], fixed[i]["status"]):
            continue
        who, _ = families.kind(free[i], fixed[i], True)
        side[(families.family(i), who)] += 1
    def group(f):
        a, b = side[(f, "fixed")], side[(f, "free")]
        return "fixed" if a > b else ("free" if b > a else "level")
    os.environ.setdefault("ARMS", "off")
    sys.argv = [sys.argv[0], argv[1], argv[2], out]
    import analyse
    arms = os.environ.get("ARMS", "both").split()
    data = {}
    for i in ids:
        sense, objname = analyse.sense_of(os.path.join(analyse.FZN, i + ".baguette.fzn"))
        for a in ["off"] + arms:
            n = os.path.join(out, "%s.%s%s" % (i, a, mode))
            if os.path.exists(n + ".done"):
                data[(i, a)] = analyse.load_run(n, sense, objname, mode == "N")
    print("mode %s; group of a family from %s against %s" % (mode, os.path.basename(kv["FIXED"]), os.path.basename(kv["FREE"])))
    print("| arm | " + " | ".join("%s families: W / L / T (instances)" % g for g in ("fixed", "free", "level")) + " |")
    print("|---|---|---|---|")
    for a in arms:
        c = collections.Counter()
        for i in ids:
            if (i, a) not in data or (i, "off") not in data:
                continue
            g = group(fam[i].replace("_", "-")) if side[(fam[i], "fixed")] + side[(fam[i], "free")] + side[(fam[i], "tie")] == 0 else group(fam[i])
            v = ac.verdict(data[(i, "off")], data[(i, a)])
            c[(g, "W" if v > 0 else ("L" if v < 0 else "T"))] += 1
        print("| %s | " % a + " | ".join("%d / %d / %d (%d)" % (c[(g, "W")], c[(g, "L")], c[(g, "T")], c[(g, "W")] + c[(g, "L")] + c[(g, "T")]) for g in ("fixed", "free", "level")) + " |")


if __name__ == "__main__":
    main(sys.argv)
