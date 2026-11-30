#!/usr/bin/env python3
"""D-0282: interval literals measured on the checker alone, against the order encoding.

Hand-written `.opb` + `.pbp` pairs for a toy family, in two arms:

  order     baguette's eager order encoding (PROOF-FORMAT section 3): x_ge_v for every
            v in (lo, hi] and the ladder in the `.opb`; element as clause rows.
  interval  the bits encoding of PROOF-FORMAT section 3 (x_bit_i, two bound rows, no
            ladder) with an INTERVAL LITERAL LAYER on top, all of it in the `.pbp`:
            order atoms x_ge_v minted by baguette's red pair (x_ge_v IS the interval
            [v, hi]), interval literals x_in_a_b and equality atoms x_eq_v (= [v, v])
            minted by a red pair over their two order cuts, and the clauses that keep
            them consistent (chain links between neighbouring atoms, split coverings,
            containment edges), each a `rup`.

The model, for a width w (a power of two), lo = 0, hi = w - 1:

  x, y in [0, w-1], ix, iy Booleans; zz, uu, vv, ss in [0, w-1], free but for the rows below
  element  x = [a-1, b+1][ix]     so x in {a-1, b+1}: the gap [a, b] is a wide hole
  element  y = [a2-1, b2+1][iy]   so y in {a2-1, b2+1}: the gap [a2, b2]
  sat      x + y <= c, zz + uu <= w-1 (aligned), vv + ss <= cz (unaligned)
  unsat    x + y >= K1, x + y <= K2  (no pair of values sums into [K1, K2])

  a = w/4 + 1, b = 3w/4, a2 = w/8 + 1, b2 = 5w/8, c = b + a2 + w/16 + 5 (1 at w < 64),
  cz = int(0.618 w) | 1, kz = int(0.271 w) | 1 (the unaligned row vv + ss <= cz),
  K1 = 3w/8 + 1, K2 = 7w/8.

Each scenario writes one proof per variant: `ok` (must verify), and mutations that
must be REJECTED (a flipped literal, an off-by-one past the hole, a missing link).
The sat model is satisfiable and zz is free, so every `red` and `rup` is judged
(CLAUDE.md, D-0053, D-0066). Usage: gen.py OUTDIR W [W ...]; writes OUTDIR/manifest.tsv.
"""

import os
import sys

# ---------------------------------------------------------------- PB helpers


def neg(lit):
    return lit[1:] if lit.startswith("~") else "~" + lit


def norm(terms, rhs):
    """Positive-coefficient form of sum(c * l) >= rhs."""
    out = []
    for c, l in terms:
        if c == 0:
            continue
        if c < 0:
            c, l = -c, neg(l)
            rhs += c
        out.append((c, l))
    return out, rhs


def fmt(terms, rhs):
    t, r = norm(terms, rhs)
    return " ".join(f"+{c} {l}" for c, l in t) + f" >= {r} ;"


def geq(expr, k):
    return list(expr), k


def leq(expr, k):
    return [(-c, l) for c, l in expr], -k


def implies(lit, row):
    """lit -> row, as one PB constraint (big-M = the row's normalised degree)."""
    t, r = norm(*row)
    if r <= 0:
        return None
    return t + [(r, neg(lit))], r


def clause(*lits):
    return [(1, l) for l in lits], 1


# ---------------------------------------------------------------- the variables


class IntVar:
    def __init__(self, name, w, arm):
        self.name, self.w, self.arm = name, w, arm
        self.lo, self.hi = 0, w - 1
        self.n = (w - 1).bit_length()

    def ge(self, v):
        """The literal [x >= v]; True / False at the declared bounds."""
        if v <= self.lo:
            return True
        if v > self.hi:
            return False
        return f"{self.name}_ge_{v}"

    def expr(self):
        if self.arm == "order":
            return [(1, f"{self.name}_ge_{v}") for v in range(self.lo + 1, self.hi + 1)]
        return [(1 << i, f"{self.name}_bit_{i}") for i in range(self.n)]

    def opb_vars(self):
        return len(self.expr())

    def opb_rows(self):
        if self.arm == "order":
            return [clause(neg(self.ge(v + 1)), self.ge(v)) for v in range(self.lo + 1, self.hi)]
        e = self.expr()
        return [geq(e, 0), leq(e, self.hi - self.lo)]

    def fix_rows(self, guard, val):
        """guard -> x = val, in the arm's natural form (clauses on the ladder)."""
        if self.arm == "order":
            rows = []
            if self.ge(val) is not True:
                rows.append(clause(neg(guard), self.ge(val)))
            if self.ge(val + 1) is not False:
                rows.append(clause(neg(guard), neg(self.ge(val + 1))))
            return rows
        e = self.expr()
        return [r for r in (implies(guard, geq(e, val)), implies(guard, leq(e, val))) if r]


class Model:
    def __init__(self, w, arm, kind):
        self.w, self.arm, self.kind = w, arm, kind
        self.x, self.y, self.zz = IntVar("x", w, arm), IntVar("y", w, arm), IntVar("zz", w, arm)
        self.uu = IntVar("uu", w, arm)
        self.vv, self.ss = IntVar("vv", w, arm), IntVar("ss", w, arm)
        # unaligned constants (GCS's coincidence trap): no power of two, no all-ones sum
        self.cz = int(w * 0.618) | 1
        self.kz = int(w * 0.271) | 1
        self.a, self.b = w // 4 + 1, 3 * w // 4
        self.a2, self.b2 = w // 8 + 1, 5 * w // 8
        self.c = self.b + self.a2 + (w // 16 + 5 if w >= 64 else 1)
        self.K1, self.K2 = 3 * w // 8 + 1, 7 * w // 8
        self.rows, self.ids = [], {}
        for v in (self.x, self.y, self.zz, self.uu, self.vv, self.ss):
            for r in v.opb_rows():
                self.add(None, r)
        for label, r in enumerate(self.x.fix_rows("ix", self.a - 1)):
            self.add(f"ex1_{label}", r)
        for label, r in enumerate(self.x.fix_rows("~ix", self.b + 1)):
            self.add(f"ex0_{label}", r)
        for label, r in enumerate(self.y.fix_rows("iy", self.a2 - 1)):
            self.add(f"ey1_{label}", r)
        for label, r in enumerate(self.y.fix_rows("~iy", self.b2 + 1)):
            self.add(f"ey0_{label}", r)
        s = self.x.expr() + self.y.expr()
        if kind == "sat":
            self.add("L", leq(s, self.c))
            self.add("ZU", leq(self.zz.expr() + self.uu.expr(), w - 1))
            self.add("VS", leq(self.vv.expr() + self.ss.expr(), self.cz))
        else:
            self.add("K1", geq(s, self.K1))
            self.add("K2", leq(s, self.K2))

    def add(self, label, row):
        self.rows.append(row)
        if label:
            self.ids[label] = len(self.rows)

    def text(self):
        nv = sum(v.opb_vars() for v in (self.x, self.y, self.zz, self.uu, self.vv, self.ss)) + 2
        out = [f"* #variable= {nv} #constraint= {len(self.rows)}"]
        out += [fmt(*r) for r in self.rows]
        return "\n".join(out) + "\n"


# ---------------------------------------------------------------- the proof side


class PText(str):
    cats = {}


class Proof:
    """A proof under construction, with the interval layer's minting for bits vars.

    links: 'rup' (a chain link to each neighbouring atom, as GCS writes it),
           'pol' (the same clause by baguette's pol pair, PROOF-FORMAT section 3),
           'none' (no chain link: unit propagation over the bits rows alone).
    """

    def __init__(self, model, links="rup"):
        self.m, self.links = model, links
        self.lines = ["pseudo-Boolean proof version 3.0", f"f {len(model.rows)} ;"]
        self.atoms = {}  # (var, v) -> (B1 label, B2 label)
        self.lits = set()
        self.counter = 0
        self.cats = {}

    def emit(self, line, cat="prop"):
        self.lines.append(line)
        self.cats[cat] = self.cats.get(cat, 0) + 1

    def label(self, stem):
        self.counter += 1
        return f"@{stem}{self.counter}"

    def atom(self, var, v):
        lit = var.ge(v)
        if lit in (True, False) or (var.name, v) in self.atoms:
            return lit
        k = v - var.lo
        n = var.n
        K = (1 << n) - k
        bits = " ".join(f"+{1 << i} {var.name}_bit_{i}" for i in range(n))
        nbits = " ".join(f"+{1 << i} ~{var.name}_bit_{i}" for i in range(n))
        b1, b2 = f"@B1_{var.name}_{v}", f"@B2_{var.name}_{v}"
        self.emit(f"{b1} red {bits} +{k} ~{lit} >= {k} : {lit} -> 0 ;", "mint")
        self.emit(f"{b2} red {nbits} +{K} {lit} >= {K} : {lit} -> 1 ;", "mint")
        self.atoms[(var.name, v)] = (b1, b2)
        if self.links != "none":
            have = sorted(u for (nm, u) in self.atoms if nm == var.name and u != v)
            lower = [u for u in have if u < v]
            higher = [u for u in have if u > v]
            if lower:
                self.link(var, lower[-1], v)
            if higher:
                self.link(var, v, higher[0])
        return lit

    def link(self, var, u, t):
        """The chain clause [x >= t] -> [x >= u], u < t."""
        c = f"+1 ~{var.ge(t)} +1 {var.ge(u)} >= 1 ;"
        if self.links == "rup":
            self.emit(f"rup {c}", "link")
        else:
            b1t = self.atoms[(var.name, t)][0]
            b2u = self.atoms[(var.name, u)][1]
            lab = self.label("lk")
            self.emit(f"{lab} pol {b1t} {b2u} + s {t - u + 1} d ;", "link")
            self.emit(f"ia {c[:-2]}: {lab} ;", "link")
            self.emit(f"del id {lab} ;", "link")

    def interval(self, var, a, b):
        """Mint [var in a..b] over its two order cuts; [v, v] is the eq atom."""
        name = f"{var.name}_eq_{a}" if a == b else f"{var.name}_in_{a}_{b}"
        if name in self.lits:
            return name
        cuts = []
        lo_cut, hi_cut = self.atom(var, a), self.atom(var, b + 1)
        if lo_cut is not True:
            cuts.append(lo_cut)
        if hi_cut is not False:
            cuts.append(neg(hi_cut))
        k = len(cuts)
        fwd = " ".join(f"+1 {l}" for l in cuts)
        bwd = " ".join(f"+1 {neg(l)}" for l in cuts)
        self.emit(f"red +{k} ~{name} {fwd} >= {k} : {name} -> 0 ;", "mint")
        self.emit(f"red +1 {name} {bwd} >= 1 : {name} -> 1 ;", "mint")
        self.lits.add(name)
        return name

    def finish(self, unsat_label=None):
        self.emit("output NONE ;", "end")
        self.emit(f"conclusion UNSAT : {unsat_label} ;" if unsat_label else "conclusion NONE ;", "end")
        self.emit("end pseudo-Boolean proof ;", "end")
        t = PText("\n".join(self.lines) + "\n")
        t.cats = dict(self.cats)
        return t


def rup(*lits):
    return "rup " + " ".join(f"+1 {l}" for l in lits) + " >= 1 ;"


# ---------------------------------------------------------------- the scenarios
#
# Each returns {variant: proof text}. The KEY line is the propagation measured; the
# scenario's README row says what each mutation claims and why it is false.


def sc_hole(m, links):
    """The wide hole x not in [a, b], from the element (value rows over bits)."""
    x, a, b = m.x, m.a, m.b
    out = {}
    if m.arm == "order":
        for var, (lo_, hi_, flip) in {
            "ok": (a, b, False),
            "obo": (a, b + 1, False),  # b+1 is a value of x
            "flip": (a, b, True),
        }.items():
            p = Proof(m)
            first = x.ge(lo_) if flip else neg(x.ge(lo_))
            p.emit(rup(first, x.ge(hi_ + 1)))
            out[var] = p.finish()
        return out
    for var, (lo_, hi_, flip, split) in {
        "ok": (a, b, False, True),
        "direct": (a, b, False, False),  # one rup, no case split on the selector
        "obo": (a, b + 1, False, True),
        "flip": (a, b, True, True),
    }.items():
        p = Proof(m, links)
        r = p.interval(x, lo_, hi_)
        if split:
            refute_by_split(p, "ix", r if flip else neg(r))
        else:
            p.emit(rup(neg(r)))
        out[var] = p.finish()
    return out


def refute_by_split(p, sel, goal):
    """goal as three rup lines: one per value of the element's selector, then goal.
    Over bits, a hole between two values a selector row allows is not reached by unit
    propagation while the selector is open; each branch is (contradictory bounds)."""
    p.emit(rup(neg(sel), goal))
    p.emit(rup(sel, goal))
    p.emit(rup(goal))


def sc_eq(m, links):
    """x != v for v inside the hole, as the equality atom's negation."""
    x = m.x
    v = (m.a + m.b) // 2 + 1
    out = {}
    for var, val in {"ok": v, "val": m.b + 1}.items():  # b+1 is a value of x
        p = Proof(m, links)
        if m.arm == "order":
            p.emit(rup(neg(x.ge(val)), x.ge(val + 1)))
        else:
            e = p.interval(x, val, val)
            p.emit(rup(neg(e)))
        out[var] = p.finish()
    return out


def sc_lin(m, links, style, aligned):
    """A row over two FREE variables, under its second operand >= k: the clause
    ~[uu >= k] or ~[zz >= C-k+1]. aligned: zz + uu <= w-1 (w a power of two, the sum all
    ones, k = w/4+3); unaligned: vv + ss <= cz with cz, k odd fractions of w. The first
    version used x + y <= c, whose pruning x's element already implied."""
    w = m.w
    if aligned:
        zz, uu, C, k, row = m.zz, m.uu, w - 1, w // 4 + 3, "ZU"
    else:
        zz, uu, C, k, row = m.vv, m.ss, m.cz, m.kz, "VS"
    t = C - k + 1
    out = {}
    for var, tt in {"ok": t, "val": t - 1}.items():  # uu = k, zz = C-k is a solution
        p = Proof(m, links)
        if m.arm == "order":
            p.emit(rup(neg(uu.ge(k)), neg(zz.ge(tt))))
            out[var] = p.finish()
            continue
        ul = p.atom(uu, k)
        zl = p.atom(zz, tt)
        if style == "rup":
            p.emit(rup(neg(ul), neg(zl)))
        else:
            # the row + B1(uu, k) + B1(zz, tt), saturated: ~uu_ge + ~zz_ge >= 1
            p.emit(f"@g pol {m.ids[row]} {p.atoms[(uu.name, k)][0]} + {p.atoms[(zz.name, tt)][0]} + s ;")
            p.emit(f"ia +1 {neg(ul)} +1 {neg(zl)} >= 1 : @g ;")
        out[var] = p.finish()
    return out


def sc_jump(m, links):
    """Under x >= a: the hole lifts x to b+1, the row then caps y: ~[x>=a] or ~[y>=c-b]."""
    x, y = m.x, m.y
    t = m.c - m.b  # y <= c - (b+1)  is  ~[y >= c - b]
    out = {}
    variants = {"ok": (False, True), "flip": (True, True)}
    if m.arm == "interval":
        variants["nopol"] = (False, False)  # the row crossed by rup alone: an ok if it verifies
    for var, (flip, with_pol) in variants.items():
        p = Proof(m, links)
        if m.arm == "order":
            ylit = y.ge(t)
            p.emit(rup(neg(x.ge(m.a)), ylit if flip else neg(ylit)))
            out[var] = p.finish()
            continue
        r = p.interval(x, m.a, m.b)
        refute_by_split(p, "ix", neg(r))  # the hole, as one literal
        xb = p.atom(x, m.b + 1)
        yl = p.atom(y, t)
        if with_pol:
            p.emit(f"@g pol {m.ids['L']} {p.atoms[('x', m.b + 1)][0]} + {p.atoms[('y', t)][0]} + s ;")
            p.emit(f"ia +1 {neg(xb)} +1 {neg(yl)} >= 1 : @g ;")
        p.emit(rup(neg(x.ge(m.a)), yl if flip else neg(yl)))
        out[var] = p.finish()
    return out


def sc_cont(m, links):
    """Containment edge ~R' or R between two nested intervals of the free zz."""
    zz, w = m.zz, m.w
    A, B = w // 8 + 3, 7 * w // 8 - 2
    out = {}
    for var, (a1, b1) in {"ok": (A + w // 16 + 1, B - w // 16 - 1), "out": (A - 1, B - w // 16 - 1)}.items():
        p = Proof(m, links)
        outer = p.interval(zz, A, B)
        inner = p.interval(zz, a1, b1)
        p.emit(rup(neg(inner), outer))
        out[var] = p.finish()
    return out


def sc_cover(m, links):
    """Split covering ~R or R1 or R2 of a cell of zz split at mid, and its gap mutation."""
    zz, w = m.zz, m.w
    A, B = w // 8 + 3, 7 * w // 8 - 2
    mid = (A + B) // 2 + 1
    out = {}
    for var, gap in {"ok": 0, "gap": 1}.items():
        p = Proof(m, links)
        r = p.interval(zz, A, B)
        r1 = p.interval(zz, A, mid)
        r2 = p.interval(zz, mid + 1 + gap, B)
        p.emit(rup(neg(r), r1, r2))
        out[var] = p.finish()
    return out


def sc_tree(m, links, edges):
    """A dyadic path from a depth-1 node of zz down to a leaf [v, v]: log2(w) nested
    intervals. With edges, each node has its containment edge to its parent (one rup
    each); the KEY line is ~leaf or top, which unit propagation must walk."""
    zz, w = m.zz, m.w
    v = w // 2 + w // 3 + 1 if w > 4 else 3
    v = min(v, w - 1)
    nodes = []
    lo_, size = 0, w
    while size > 1:
        size //= 2
        if v >= lo_ + size:
            lo_ += size
        nodes.append((lo_, lo_ + size - 1))
    out = {}
    for var, sib in {"ok": False, "sibling": True}.items():
        p = Proof(m, links)
        lits = [p.interval(zz, a_, b_) for a_, b_ in nodes]
        if edges:
            for parent, child in zip(lits, lits[1:]):
                p.emit(rup(neg(child), parent))
        top = lits[0]
        if sib:
            a_, b_ = nodes[0]
            sa, sb = (0, a_ - 1) if a_ > 0 else (b_ + 1, w - 1)
            top = p.interval(zz, sa, sb)
        p.emit(rup(neg(lits[-1]), top))
        out[var] = p.finish()
    return out


def sc_unsat(m, links):
    """The root refutation of the unsat model by bounds and the two holes."""
    x, y = m.x, m.y
    out = {}
    if m.arm == "order":
        p = Proof(m)
        p.emit("@u rup >= 1 ;")
        out["oneline"] = p.finish("@u")  # unit propagation alone does not refute the root
        for var in ("ok", "flip"):
            p = Proof(m)
            p.emit(rup(y.ge(m.a2 - 1)))
            p.emit(rup(neg(x.ge(m.b + 1))))
            # flipped: x >= a is false at this point (x <= b and the hole)
            p.emit(rup(x.ge(m.a)) if var == "flip" else rup(neg(x.ge(m.a))))
            p.emit(rup(y.ge(m.a2)))
            p.emit(rup(y.ge(m.b2 + 1)))
            p.emit(rup(x.ge(m.a - 1)))
            p.emit("@u rup >= 1 ;")
            out[var] = p.finish("@u")
        return out
    for var in ("ok", "flip", "nohole"):
        p = Proof(m, links)
        A = lambda var_, v: p.atom(var_, v)
        B1 = lambda var_, v: p.atoms[(var_.name, v)][0]
        B2 = lambda var_, v: p.atoms[(var_.name, v)][1]
        ylo = A(y, m.a2 - 1)
        p.emit(rup(ylo))
        xhi = A(x, m.b + 1)
        p.emit(f"@g1 pol {m.ids['K2']} {B1(y, m.a2 - 1)} + {B1(x, m.b + 1)} + s ;")
        p.emit(f"ia +1 {neg(ylo)} +1 {neg(xhi)} >= 1 : @g1 ;")
        p.emit(rup(neg(xhi)))
        if var == "nohole":
            xa = A(x, m.a)
            refute_by_split(p, "ix", neg(xa))  # x <= b and the element: no interval literal
        else:
            r = p.interval(x, m.a, m.b)
            refute_by_split(p, "ix", r if var == "flip" else neg(r))
            xa = A(x, m.a)
            p.emit(rup(neg(xa)))
        ya = A(y, m.a2)
        p.emit(f"@g2 pol {m.ids['K1']} {B2(x, m.a)} + {B2(y, m.a2)} + s ;")
        p.emit(f"ia +1 {xa} +1 {ya} >= 1 : @g2 ;")
        p.emit(rup(ya))
        if var == "nohole":
            yb = A(y, m.b2 + 1)
            refute_by_split(p, "iy", yb)
        else:
            r2 = p.interval(y, m.a2, m.b2)
            refute_by_split(p, "iy", neg(r2))
            yb = A(y, m.b2 + 1)
            p.emit(rup(yb))
        xlo = A(x, m.a - 1)
        p.emit(rup(xlo))
        p.emit(f"@g3 pol {m.ids['K2']} {B1(y, m.b2 + 1)} + {B1(x, m.a - 1)} + s ;")
        p.emit(f"ia +1 {neg(yb)} +1 {neg(xlo)} >= 1 : @g3 ;")
        p.emit("@u rup >= 1 ;")
        out[var] = p.finish("@u")
    return out


SCENARIOS = {
    # name: (model kind, arms, builder)
    "hole": ("sat", ("order", "interval"), lambda m, lk: sc_hole(m, lk)),
    "eq": ("sat", ("order", "interval"), lambda m, lk: sc_eq(m, lk)),
    "lin_rup": ("sat", ("order", "interval"), lambda m, lk: sc_lin(m, lk, "rup", False)),
    "lin_pol": ("sat", ("interval",), lambda m, lk: sc_lin(m, lk, "pol", False)),
    "lin_rup_aligned": ("sat", ("order", "interval"), lambda m, lk: sc_lin(m, lk, "rup", True)),
    "jump": ("sat", ("order", "interval"), lambda m, lk: sc_jump(m, lk)),
    "cont": ("sat", ("interval",), lambda m, lk: sc_cont(m, lk)),
    "cover": ("sat", ("interval",), lambda m, lk: sc_cover(m, lk)),
    "tree_edges": ("sat", ("interval",), lambda m, lk: sc_tree(m, lk, True)),
    "tree_noedges": ("sat", ("interval",), lambda m, lk: sc_tree(m, lk, False)),
    "unsat": ("unsat", ("order", "interval"), lambda m, lk: sc_unsat(m, lk)),
}

LINK_MODES = {"order": ("-",), "interval": ("rup", "pol", "none")}


def count(text):
    """mint (red lines), link (chain links), prop (everything else but the trailer),
    and prop_pol: how many prop lines are pol (the rest are rup, ia, del)."""
    c = text.cats
    pols = sum(1 for l in text.splitlines() if ' pol ' in l and not l.startswith('@lk'))
    return {"mint": c.get("mint", 0), "link": c.get("link", 0), "prop": c.get("prop", 0), "prop_pol": pols}


def main():
    outdir, widths = sys.argv[1], [int(a) for a in sys.argv[2:]]
    os.makedirs(outdir, exist_ok=True)
    man = open(os.path.join(outdir, "manifest.tsv"), "w")
    man.write("w\tarm\tmodel\tscenario\tlinks\tvariant\tmint\tlink\tprop\tprop_pol\topb\tpbp\n")
    for w in widths:
        for arm in ("order", "interval"):
            models = {}
            for kind in ("sat", "unsat"):
                m = Model(w, arm, kind)
                path = os.path.join(outdir, f"w{w}", arm, f"{kind}.opb")
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, "w") as f:
                    f.write(m.text())
                models[kind] = (m, path)
            for sc, (kind, arms, build) in SCENARIOS.items():
                if arm not in arms:
                    continue
                m, opb = models[kind]
                for lk in LINK_MODES[arm]:
                    for variant, text in build(m, lk if lk != "-" else "rup").items():
                        d = os.path.join(outdir, f"w{w}", arm, sc)
                        os.makedirs(d, exist_ok=True)
                        pbp = os.path.join(d, f"{lk}.{variant}.pbp")
                        with open(pbp, "w") as f:
                            f.write(text)
                        c = count(text)
                        man.write(
                            f"{w}\t{arm}\t{kind}\t{sc}\t{lk}\t{variant}\t{c['mint']}\t{c['link']}\t"
                            f"{c['prop']}\t{c['prop_pol']}\t{opb}\t{pbp}\n"
                        )
    man.close()


if __name__ == "__main__":
    main()
