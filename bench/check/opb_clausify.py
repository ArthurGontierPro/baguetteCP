#!/usr/bin/env python3
"""M11-complexity-T22 (D-0311). What the checker would cost if a reification against a constant were
written over the rungs it concerns: the SAME proof checked against a model whose big-M rows over a
whole ladder are replaced, row for row and id for id, by the clause they are equivalent to.

    opb_clausify.py F.opb P.pbp OUT.opb

A row is rewritten when it is, in >= form, `sum over ALL listed rungs of one order variable, each
with coefficient 1 and the same sign` + at most three other literals whose coefficient is at least
the degree d (the big-M guards: the reifier, a `_ne` selector). Under the ladder rows of the .opb,
d false rungs means the d highest are false and d true rungs means the d lowest are true, so the row
is equivalent to the clause `guards \\/ ~x_ge_(the d-th highest rung)` (negated rungs) or
`guards \\/ x_ge_(the d-th lowest rung)` (plain rungs). Example, int_eq_reif(x, 3, b), x in 1..10:

    +1 ~x_ge_2 ... +1 ~x_ge_10 +7 ~b >= 7      becomes      +1 ~b +1 ~x_ge_4 >= 1

The row count and every id are unchanged, so the proof is checked as it is. A row some `pol` line of
the proof cites by its label is left as it was (the arithmetic of that line is about the row as
written). This measures an encoding; it is not a proof transformation anyone should ship.
"""
import re, sys

GE = re.compile(r"^(~?)(.*)_ge_(-?\d+)$")


def main():
    opb, pbp, out = sys.argv[1], sys.argv[2], sys.argv[3]
    cited = set()
    nmodel = None
    for line in open(pbp, errors="replace"):
        if nmodel is None and line.startswith("f "):
            nmodel = int(line.split()[1])
            continue
        if line.startswith("@c"):
            t = line.split(None, 2)
            if len(t) > 2 and t[1] == "pol":
                for x in t[2].split():
                    if x.startswith("@c"):
                        i = int(x[2:])
                        if nmodel is None or i <= nmodel:
                            cited.add(i)
    n = rew = kept_cited = 0
    tb = ta = 0
    with open(out, "w") as fo:
        for line in open(opb, errors="replace"):
            if line.startswith("*") or not line.startswith("@c"):
                fo.write(line)
                continue
            toks = line.split()
            cid = int(toks[0][2:])
            body = toks[1:]
            n += 1
            nt = (len(body) - 3) // 2
            tb += nt
            new = None
            if nt > 3 and body[-3] == ">=":
                new = rewrite(body)
            if new is not None and cid in cited:
                kept_cited += 1
                new = None
            if new is None:
                fo.write(line)
                ta += nt
            else:
                rew += 1
                ta += len(new)
                fo.write(toks[0] + " " + " ".join("+1 " + l for l in new) + " >= 1 ;\n")
    print("rows %d, rewritten %d, left because a pol cites them %d, terms %d -> %d" % (n, rew, kept_cited, tb, ta))


def rewrite(body):
    d = int(body[-2])
    if d <= 0:
        return None
    base = None
    sign = None
    rungs = []
    guards = []
    for i in range(0, len(body) - 3, 2):
        c = int(body[i])
        l = body[i + 1]
        if c < 0:
            return None
        m = GE.match(l)
        if c == 1 and m and (base is None or (m.group(2) == base and m.group(1) == sign)):
            base, sign = m.group(2), m.group(1)
            rungs.append(int(m.group(3)))
        elif c >= d:
            guards.append(l)
        else:
            return None
    if len(rungs) < 4 or len(guards) > 3:
        return None
    rungs.sort()
    if d > len(rungs):
        return guards if guards else None
    if sign == "~":
        return guards + ["~%s_ge_%d" % (base, rungs[len(rungs) - d])]
    return guards + ["%s_ge_%d" % (base, rungs[d - 1])]


main()
