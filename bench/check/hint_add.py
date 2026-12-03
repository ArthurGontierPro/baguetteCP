#!/usr/bin/env python3
"""M11-complexity-T22 (D-0311). HINTS a solver could write without asking its propagators, measured
on a proof that exists: every `rup` line of P.pbp gets the ids of the constraints its unit
propagation needs when a GENERIC rule finds them, and stays as it is otherwise.

    hint_add.py F.opb P.pbp OUT.pbp [--cap N]

veripb 3.0.2 checks `rup C : ~ @a @b ... ;` by propagating ONLY the named constraints (and `~`, the
negation of C) on an empty assignment, looping over the list until nothing changes; without a hint
list it propagates the whole database from its root trail. A hinted line that does not close is an
error, so a line gets hints here only when this script's own replay of that loop reaches the
conflict (same rule: a constraint with negative slack is the conflict, a literal whose coefficient
exceeds the slack is set). The hints written are the constraints that fired in the replay, in the
order they first fired.

The generic rule for the candidates of a line with clause C:
  1. the model rows (and the `red` definitions) that contain a Boolean variable of C, for each such variable that occurs in at
     most CAP rows (default 64): a selector's or a flag's own rows, not the rows of a popular rung;
  2. the ladder rows of every order variable of C (the binary rows between two rungs of one name);
  3. the live derived clauses (earlier rup and ia lines of at most 8 literals) whose FIRST literal is
     on a variable of the rows of 1 (the trace writes the claim first), at most 256 of them.
Nothing here reads the solver: it is what an index from a Boolean variable to its rows would give
the proof writer. OUT.stats says how many lines got hints and how long the lists are.
"""
import re, sys

CAP = 64
if "--cap" in sys.argv:
    CAP = int(sys.argv[sys.argv.index("--cap") + 1])

var_id = {}
var_base = []  # for x_ge_N style names: (base, N) or None


def vid(name):
    i = var_id.get(name)
    if i is None:
        i = len(var_id)
        var_id[name] = i
        m = GE.match(name)
        var_base.append((m.group(1), int(m.group(2))) if m else None)
    return i


GE = re.compile(r"^(.*)_ge_(-?\d+)$")


def parse_terms(toks):
    """tokens `c lit c lit ... >= d` -> (lits, coefs, degree), normalised to positive coefficients.
    A literal is 2*var + (1 if negated)."""
    lits, coefs = [], []
    i = 0
    n = len(toks)
    deg = None
    while i < n:
        t = toks[i]
        if t == ">=":
            deg = int(toks[i + 1])
            break
        if t in ("=", "<="):
            return None
        c = int(t)
        l = toks[i + 1]
        if l[0] == "~":
            x = 2 * vid(l[1:]) + 1
        else:
            x = 2 * vid(l)
        if c < 0:
            c = -c
            x ^= 1
            # -c l = -c + c ~l : the degree is fixed below
            lits.append(x)
            coefs.append(c)
            coefs_neg.append(c)
        else:
            lits.append(x)
            coefs.append(c)
        i += 2
    if deg is None:
        return None
    return lits, coefs, deg


coefs_neg = []


def parse_constraint(toks):
    del coefs_neg[:]
    r = parse_terms(toks)
    if r is None:
        return None
    lits, coefs, deg = r
    deg += sum(coefs_neg)
    return (lits, coefs, deg)


def main():
    opb, pbp, out = sys.argv[1], sys.argv[2], sys.argv[3]
    rows = {}  # id -> (lits, coefs, deg)
    by_var = {}  # var -> [row ids]  (model rows)
    ladder = {}  # base name -> [row ids]
    n = 0
    for line in open(opb, errors="replace"):
        if line.startswith("*") or not line.strip():
            continue
        toks = line.split()
        if toks[0].startswith("@c"):
            cid = int(toks[0][2:])
            toks = toks[1:]
        else:
            n += 1
            cid = n
        if toks[0] in ("min:", "max:"):
            continue
        n = cid
        c = parse_constraint(toks)
        if c is None:
            continue
        rows[cid] = c
        ls = c[0]
        if len(ls) == 2:
            b0, b1 = var_base[ls[0] >> 1], var_base[ls[1] >> 1]
            if b0 and b1 and b0[0] == b1[0]:
                ladder.setdefault(b0[0], []).append(cid)
                continue
        for x in ls:
            by_var.setdefault(x >> 1, []).append(cid)
    n_model = n
    derived = {}  # id -> constraint, small clauses only
    by_claim = {}  # var of the first literal -> [ids]
    fo = open(out, "w")
    st = {"rup": 0, "hinted": 0, "hints": 0, "cands": 0, "passes": 0}
    for line in open(pbp, errors="replace"):
        if not line.startswith("@c"):
            if line.startswith("del "):
                t = line.split()
                if t[1] == "id":
                    for x in t[2:]:
                        if x.startswith("@c"):
                            i = int(x[2:])
                            derived.pop(i, None)
                            if i > n_model:
                                rows.pop(i, None)
                elif t[1] == "range":
                    a, b = int(t[2][2:]), int(t[3][2:])
                    if b - a < 4 * len(derived) + 16:
                        for i in range(a, b):
                            derived.pop(i, None)
                    else:
                        for i in [k for k in derived if a <= k < b]:
                            del derived[i]
            fo.write(line)
            continue
        toks = line.split()
        cid = int(toks[0][2:])
        kind = toks[1]
        if kind == "red":
            # a definition (an order atom over bits, a direct-encoding value): a row of its
            # variables from here on, like a model row
            body = toks[2:]
            r = parse_constraint(body[: body.index(":")] if ":" in body else body)
            if r is not None:
                rows[cid] = r
                for x in r[0]:
                    by_var.setdefault(x >> 1, []).append(cid)
            fo.write(line)
            continue
        if kind == "rup" or kind == "ia":
            body = toks[2:]
            if kind == "ia":
                body = body[: body.index(":")] if ":" in body else body
            c = parse_constraint(body)
        else:
            c = None
        if kind != "rup" or c is None or ":" in toks:
            fo.write(line)
        else:
            st["rup"] += 1
            hints = replay(c, rows, by_var, ladder, derived, by_claim, st)
            if hints is None:
                fo.write(line)
            else:
                st["hinted"] += 1
                st["hints"] += len(hints)
                fo.write(line.rstrip().rstrip(";").rstrip() + " : ~ " + " ".join("@c%d" % h for h in hints) + " ;\n")
        if c is not None and len(c[0]) <= 8 and len(c[0]) >= 1:
            derived[cid] = c
            by_claim.setdefault(c[0][0] >> 1, []).append(cid)
    fo.close()
    with open(out + ".stats", "w") as s:
        s.write("model_rows %d\nrup %d\nhinted %d\nhinted_pct %.1f\nhints_per_hinted %.1f\ncandidates_per_rup %.1f\n" % (
            n_model, st["rup"], st["hinted"], 100.0 * st["hinted"] / max(1, st["rup"]),
            st["hints"] / max(1, st["hinted"]), st["cands"] / max(1, st["rup"])))
    print(open(out + ".stats").read(), end="")


def replay(c, rows, by_var, ladder, derived, by_claim, st):
    lits, coefs, deg = c
    cand = []
    seen = set()
    ring1_vars = set()
    for x in lits:
        v = x >> 1
        rs = by_var.get(v)
        if rs is not None and len(rs) <= CAP:
            for r in rs:
                if r not in seen and r in rows:
                    seen.add(r)
                    cand.append(r)
                    for y in rows[r][0]:
                        ring1_vars.add(y >> 1)
    for x in lits:
        b = var_base[x >> 1]
        if b is not None:
            for r in ladder.get(b[0], ()):
                if r not in seen:
                    seen.add(r)
                    cand.append(r)
    nd = 0
    for v in ring1_vars:
        ids = by_claim.get(v)
        if ids:
            live = [i for i in ids if i in derived]
            if len(live) != len(ids):
                by_claim[v] = live
            for i in live[-16:]:
                if i not in seen and nd < 256:
                    seen.add(i)
                    cand.append(i)
                    nd += 1
    st["cands"] += len(cand)
    # the negation of C: sum a_i ~l_i >= sum a_i - deg + 1
    asg = {}
    neg = ([x ^ 1 for x in lits], coefs, sum(coefs) - deg + 1)
    r = prop(neg, asg)
    if r == 2:
        return []
    used = []
    usedset = set()
    while True:
        changed = False
        for i in cand:
            k = rows.get(i) or derived.get(i)
            if k is None:
                continue
            r = prop(k, asg)
            if r:
                if i not in usedset:
                    usedset.add(i)
                    used.append(i)
                if r == 2:
                    return used
                changed = True
        st["passes"] += 1
        if not changed:
            return None


def prop(k, asg):
    """0 nothing, 1 propagated, 2 conflict. veripb's rule on one constraint."""
    lits, coefs, deg = k
    slack = -deg
    free = []
    for j in range(len(lits)):
        x = lits[j]
        a = asg.get(x >> 1)
        if a is None:
            slack += coefs[j]
            free.append(j)
        elif a == (x & 1 == 0):
            slack += coefs[j]
    if slack < 0:
        return 2
    r = 0
    for j in free:
        if coefs[j] > slack:
            x = lits[j]
            asg[x >> 1] = x & 1 == 0
            r = 1
    return r


main()
