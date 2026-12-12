#!/usr/bin/env python3
"""D-0368 (agent-rows2): the table of rows2_inventory.sh's runs, the cap's interaction with each family's row.

    rows2_cap_table.py IDS_DIR INV_DIR > cap.txt

Per family, over the instances that hold it and have both runs, the side with the row R and the side without it N
(alldiff R = A, N = C; cumulative R = C, N = K; element R = E, N = C; C is `C'` here): the analyses (`diag: pb
calls=`), those given up by BAGUETTE_PB_MAX_TERMS (`fallbacks=...too_long:N`), their rate, the family's rows handed
(alldiff pushes + conflicts, cumulative and element `handed=`), the derived rows offered and used (`diag: pb-derived`,
the three families' rows all count there), and the instances whose give-up rate rises by
more than 0.05 with the row. The difference of the give-up rates is between two trajectories, not an attribution."""
import os, re, sys

SIDES = {"alldiff": ("A", "C"), "cumulative": ("C", "K"), "element": ("E", "C")}


def read(p):
    if not os.path.exists(p):
        return None
    d = {"calls": 0, "too_long": 0, "handed": 0, "offered": 0, "used": 0, "conflicts": 0}
    for l in open(p):
        m = re.match(r"diag: pb calls=(\d+) .*fallbacks=(\S*)", l)
        if m:
            d["calls"] = int(m.group(1))
            t = re.search(r"too_long:(\d+)", m.group(2))
            d["too_long"] = int(t.group(1)) if t else 0
        m = re.match(r"diag: alldiff-rows asked=\d+ pushes=(\d+) conflicts=(\d+)", l)
        if m: d["handed_alldiff"] = int(m.group(1)) + int(m.group(2))
        m = re.match(r"diag: (cumulative|element)-rows asked=\d+ handed=(\d+)", l)
        if m: d["handed_" + m.group(1)] = int(m.group(2))
        m = re.match(r"diag: pb-derived offered=(\d+) used=(\d+)", l)
        if m: d["offered"], d["used"] = int(m.group(1)), int(m.group(2))
        m = re.match(r"stats: conflicts\D*(\d+)", l)
        if m: d["conflicts"] = int(m.group(1))
    return d


def main(argv):
    idsdir, inv = argv[1:3]
    print("family      side  inst  analyses     too_long   rate    rows handed   derived offered/used")
    for fam, (r, n) in SIDES.items():
        ids = [l.strip() for l in open(os.path.join(idsdir, fam + ".ids")) if l.strip() and not l.startswith("#")]
        runs = {(i, a): read(os.path.join(inv, "%s.%s.diag" % (a, i))) for i in ids for a in (r, n)}
        I = [i for i in ids if runs[(i, r)] is not None and runs[(i, n)] is not None]
        for lab, a in (("R", r), ("N", n)):
            c = sum(runs[(i, a)]["calls"] for i in I); t = sum(runs[(i, a)]["too_long"] for i in I)
            h = sum(runs[(i, a)].get("handed_" + fam, 0) for i in I)
            o = sum(runs[(i, a)]["offered"] for i in I); u = sum(runs[(i, a)]["used"] for i in I)
            print("%-11s %s=%s  %4d  %10d  %10d  %.4f  %12d   %d / %d" % (fam, lab, a, len(I), c, t, t / c if c else 0, h, o, u))
        up = []
        for i in I:
            a, b = runs[(i, r)], runs[(i, n)]
            ra = a["too_long"] / a["calls"] if a["calls"] else 0; rb = b["too_long"] / b["calls"] if b["calls"] else 0
            if ra - rb > 0.05: up.append((ra - rb, i, ra, rb, a.get("handed_" + fam, 0)))
        print("  instances whose give-up rate rises by more than 0.05 with the row: %d" % len(up))
        for d, i, ra, rb, h in sorted(up, reverse=True)[:15]:
            print("    %+.3f %s (R %.3f, N %.3f, rows handed %d)" % (d, i, ra, rb, h))
    print("\nper run: side.instance analyses too_long handed offered used conflicts")
    for f in sorted(os.listdir(inv)):
        if f.endswith(".diag"):
            d = read(os.path.join(inv, f))
            h = max([v for k, v in d.items() if k.startswith("handed_")] or [0])
            print("%s %d %d %d %d %d %d" % (f[:-5], d["calls"], d["too_long"], h, d["offered"], d["used"], d["conflicts"]))


if __name__ == "__main__":
    main(sys.argv)
