#!/usr/bin/env python3
"""M11-complexity-T22 (D-0311). A solution line with only the BOUNDARY rungs of each order variable.

baguette writes `soli` (and `sol`) with every literal of every variable: for an order variable of
width w that is w rungs, of which the checker needs two (the highest true rung and the lowest false
one, the ladder rows of the .opb propagate the others). This script rewrites the solution lines of
a proof that way, to measure what the checker gains: on 2015_is_jZ9pQqRxJ2 a solution line is
48 MB and takes veripb 84 s.

    soli_trim.py P.pbp OUT.pbp [N [keep]]   (N: stop after the N-th solution line and close the
                                             proof there; keep: cut only, the lines as written)
"""
import re, sys

GE = re.compile(r"^(~?)(.*)_ge_(-?\d+)$")


def trim(line):
    toks = line.split()
    k = 2 if toks[0].startswith("@") else 1  # `@cN soli ...` carries its label
    head, lits = " ".join(toks[:k]), toks[k:]
    tail = []
    while lits and (lits[-1] == ";" or lits[-1].startswith(":")):
        tail.insert(0, lits.pop())
    keep = []
    hi_true = {}  # base -> (value, token)
    lo_false = {}
    order = []
    for t in lits:
        m = GE.match(t)
        if not m:
            keep.append(t)
            continue
        neg, base, v = m.group(1), m.group(2), int(m.group(3))
        if base not in hi_true and base not in lo_false:
            order.append(base)
        if neg:
            if base not in lo_false or v < lo_false[base][0]:
                lo_false[base] = (v, t)
        else:
            if base not in hi_true or v > hi_true[base][0]:
                hi_true[base] = (v, t)
    for b in order:
        if b in hi_true:
            keep.append(hi_true[b][1])
        if b in lo_false:
            keep.append(lo_false[b][1])
    return head + " " + " ".join(keep + tail) + "\n", len(lits), len(keep)


def main():
    src, out = sys.argv[1], sys.argv[2]
    stop = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    keep = len(sys.argv) > 4 and sys.argv[4] == "keep"  # cut the proof, leave the lines whole
    n = before = after = 0
    with open(out, "w") as fo:
        for line in open(src, errors="replace"):
            t2 = line[:40].split(None, 2)
            if t2 and (t2[0] in ("soli", "sol") or (len(t2) > 1 and t2[0][0] == "@" and t2[1] == "soli")):
                l, a, b = trim(line)
                if keep:
                    l, b = line, a
                n += 1
                before += a
                after += b
                fo.write(l)
                if stop and n >= stop:
                    fo.write("output NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n")
                    break
            else:
                fo.write(line)
    print("solution lines %d, literals %d -> %d" % (n, before, after))


main()
