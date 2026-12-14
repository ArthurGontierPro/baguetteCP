#!/usr/bin/env python3
"""agent-isfam (D-0390): a MEASUREMENT of what one proof shape would save the checker, by rewriting an
existing .pbp, never a proof of record. The trace's line for a pruning whose claim SETTLED past holes
follows the bits arm's `ia` (lib/core/trace.ml: "else the ordinary `rup` follows it"): the `ia` states
D = (l_D or R), the trace line T = (l_T or R) with l_T the settled bound of the same variable. T is the
resolvent of D with the clause G = (l_T or ~l_D), the gap line of the holes the settle walked over (D-0268),
already on the page. An unhinted `rup` of T propagates the whole database, the objective rows of the `is`
family included (D-0386: the checker's linear search); with the hint `~ G D` the checker propagates those
two constraints only. This script rewrites every such `rup` whose G is one live line into
`rup T : ~ @G @D ;` and leaves every other line as it is.
    hint_settled.py IN.pbp OUT.pbp   (prints counts to stderr)"""
import sys

def lits_of(body):
    # body: "+1 a +1 ~b >= 1" -> frozenset of literals, or None if not a clause
    t = body.split()
    if len(t) < 3 or t[-2] != ">=" or t[-1] != "1":
        return None
    xs = t[:-2]
    if len(xs) % 2:
        return None
    out = []
    for i in range(0, len(xs), 2):
        if xs[i] != "+1":
            return None
        out.append(xs[i + 1])
    return frozenset(out)

def neg(l):
    return l[1:] if l.startswith("~") else "~" + l

def var_of(l):
    l = l.lstrip("~")
    i = l.rfind("_ge_")
    return l[:i] if i >= 0 else None

def main():
    fin, fout = sys.argv[1], sys.argv[2]
    two = {}          # frozenset({a, b}) -> id, live 2-literal clauses
    live_two = {}     # id -> key
    last_ia = None    # (id, clause) of the last ia line
    n_cand = n_hint = n_nogap = 0
    with open(fin, "r", buffering=1 << 24) as f, open(fout, "w", buffering=1 << 24) as g:
        for line in f:
            if line.startswith("@"):
                sp = line.find(" ")
                cid = line[:sp]
                rest = line[sp + 1:]
                if rest.startswith("rup ") and len(line) < 100000:
                    body = rest[4:].rstrip().rstrip(";").strip()
                    if ":" not in body:
                        c = lits_of(body)
                        if c is not None:
                            if len(c) == 2:
                                two[c] = cid
                                live_two[cid] = c
                            if last_ia is not None and len(c) == len(last_ia[1]):
                                dt = c - last_ia[1]
                                dd = last_ia[1] - c
                                if len(dt) == 1 and len(dd) == 1:
                                    (lt,), (ld,) = tuple(dt), tuple(dd)
                                    if var_of(lt) is not None and var_of(lt) == var_of(ld):
                                        n_cand += 1
                                        gk = frozenset((lt, neg(ld)))
                                        gid = two.get(gk)
                                        if gid is not None:
                                            n_hint += 1
                                            g.write("%s rup %s : ~ %s %s ;\n" % (cid, body, gid, last_ia[0]))
                                            last_ia = None
                                            continue
                                        n_nogap += 1
                    last_ia = None
                elif rest.startswith("ia ") and len(line) < 100000:
                    body = rest[3:]
                    k = body.rfind(":")
                    c = lits_of(body[:k].strip()) if k >= 0 else None
                    last_ia = (cid, c) if c is not None else None
                else:
                    last_ia = None if not rest.startswith("ia ") else last_ia
            elif line.startswith("del id "):
                for x in line[7:].replace(";", " ").split():
                    k = live_two.pop(x, None)
                    if k is not None and two.get(k) == x:
                        del two[k]
            g.write(line)
    print("settled follow-ups %d, hinted %d, no single gap line %d" % (n_cand, n_hint, n_nogap), file=sys.stderr)

main()
