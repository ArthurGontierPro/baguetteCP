#!/usr/bin/env python3
"""agent-isfam (D-0390): a MEASUREMENT of what one proof shape would save the checker, by rewriting an
existing .pbp, never a proof of record. The trace's line for a pruning whose claim SETTLED past holes
follows the bits arm's `ia` (lib/core/trace.ml: "else the ordinary `rup` follows it"): the `ia` states
D = (l_D or R), the trace line T = (l_T or R) with l_T the settled bound of the same variable. T follows
from D and the hole lines the settle walked over (D-0268 gap lines `~x_ge_a + x_ge_b >= 1`, a < b, or one
line per hole), all on the page: upward from l_T's rung to l_D's for an upper bound, downward for a lower
one. An unhinted `rup` of T propagates the whole database, the `is` family's objective rows included
(D-0386: the checker's linear search); hinted `~ G1 .. Gk D`, the checker propagates those lines only.
This script rewrites every such `rup` whose chain of live hole lines exists into the hinted form and
leaves every other line as it is.
    hint_settled.py IN.pbp OUT.pbp   (prints counts to stderr)"""
import sys

def lits_of(body):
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

def rung(l):
    """'~x_ge_5' -> (False, 'x', 5); None if not an order literal."""
    pos = not l.startswith("~")
    b = l if pos else l[1:]
    i = b.rfind("_ge_")
    if i < 0:
        return None
    try:
        return (pos, b[:i], int(b[i + 4:]))
    except ValueError:
        return None

def main():
    fin, fout = sys.argv[1], sys.argv[2]
    edges = {}        # var -> {a: {b: id}} for live lines ~x_ge_a + x_ge_b >= 1, a < b
    by_id = {}        # id -> (var, a, b)
    last_ia = None
    n_cand = n_hint = n_nochain = 0
    chain_len = 0

    def chain(var, a, b):
        ev = edges.get(var)
        if ev is None:
            return None
        path, cur = [], a
        while cur != b:
            nxt = ev.get(cur)
            if not nxt:
                return None
            best = max((q for q in nxt if q <= b), default=None)
            if best is None:
                return None
            path.append(nxt[best])
            cur = best
            if len(path) > 100000:
                return None
        return path

    with open(fin, "r", buffering=1 << 24) as f, open(fout, "w", buffering=1 << 24) as g:
        for line in f:
            if line.startswith("@"):
                sp = line.find(" ")
                cid = line[:sp]
                rest = line[sp + 1:]
                if rest.startswith("rup ") and len(line) < 100000:
                    body = rest[4:].rstrip().rstrip(";").strip()
                    c = lits_of(body) if ":" not in body else None
                    if c is not None:
                        if len(c) == 2:
                            r = [rung(l) for l in c]
                            if r[0] and r[1] and r[0][1] == r[1][1] and r[0][0] != r[1][0]:
                                neg_, pos_ = (r[0], r[1]) if not r[0][0] else (r[1], r[0])
                                a, b = neg_[2], pos_[2]
                                if a < b:
                                    edges.setdefault(neg_[1], {}).setdefault(a, {})[b] = cid
                                    by_id[cid] = (neg_[1], a, b)
                        if last_ia is not None and len(c) == len(last_ia[1]):
                            dt, dd = c - last_ia[1], last_ia[1] - c
                            if len(dt) == 1 and len(dd) == 1:
                                (lt,), (ld,) = tuple(dt), tuple(dd)
                                rt, rd = rung(lt), rung(ld)
                                if rt and rd and rt[1] == rd[1] and rt[0] == rd[0]:
                                    n_cand += 1
                                    if not rt[0]:   # upper bound: ~x_ge_(s+1) settled from ~x_ge_(u+1)
                                        a, b, up = rt[2], rd[2], True
                                    else:           # lower bound: x_ge_w settled from x_ge_v
                                        a, b, up = rd[2], rt[2], False
                                    p = chain(rt[1], a, b) if a < b else None
                                    if p:
                                        n_hint += 1
                                        chain_len += len(p)
                                        hs = p if up else list(reversed(p))
                                        g.write("%s rup %s : ~ %s %s ;\n" % (cid, body, " ".join(hs), last_ia[0]))
                                        last_ia = None
                                        continue
                                    n_nochain += 1
                    last_ia = None
                elif rest.startswith("ia ") and len(line) < 100000:
                    body = rest[3:]
                    k = body.rfind(":")
                    c = lits_of(body[:k].strip()) if k >= 0 else None
                    last_ia = (cid, c) if c is not None else None
                else:
                    last_ia = None
            elif line.startswith("del id "):
                for x in line[7:].replace(";", " ").split():
                    e = by_id.pop(x, None)
                    if e is not None:
                        var, a, b = e
                        d = edges[var][a]
                        if d.get(b) == x:
                            del d[b]
            g.write(line)
    print("settled follow-ups %d, hinted %d (hole lines cited %d), no chain of live hole lines %d"
          % (n_cand, n_hint, chain_len, n_nochain), file=sys.stderr)

main()
