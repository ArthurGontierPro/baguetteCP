#!/usr/bin/env python3
"""D-0289: baguette's OFFSET bits against the TWO'S-COMPLEMENT bits of GCS and cake_pb_cp,
measured on the checker alone, and the cost of a comment line per variable.

Encodings of an integer x in [lo, hi]:
  off  x = lo + sum_{i<n} 2^i x_bit_i,  n = bit_length(hi - lo)       (PROOF-FORMAT section 3)
  tc   x = sum_{j<h} 2^j i[x][b<j>] - 2^h i[x][sign] (sign only when lo < 0),
       h = bit_length(hi) if lo >= 0 else bit_length(max(-lo-1, hi))   (section 3b, cake's
       bit_width; GCS likewise). Names in cake's / GCS's spelling.
Each has its two bound rows x >= lo, x <= hi (both written, as baguette does).

Toy family per (enc, lo, w), x and y over [lo, lo+w-1], ell := lo + w//3 (y's bound),
c := 2*lo + w - 1 + w//7:
  sat model    R: x + y <= c
  prop         mint [y >= ell] and [x >= c-ell+1] (the red pair each), the pruning as
               pol R + B1(y) + B1(x) + s, pinned by ia to ~[y>=ell] or ~[x>=c-ell+1]
  prop.flip    the ia claims ~[y>=ell] or ~[x>=c-ell]   (a solution violates it: REJECT)
  reif         a reified bound in the model, z <-> x >= m (two big-M rows), and its use:
               rup ~z or [x >= m] after minting the atom
  unsat model  R: x + y <= c, U: x + y >= c + 1; proof pol R + U -> 0 >= 1
Usage: gen_names.py OUTDIR  (writes OUTDIR/manifest.tsv)
"""

import os
import sys

WIDTHS = [16, 1024, 65536, 1 << 20]
LOS = {"zero": lambda w: 0, "k1000": lambda w: 1000, "g1e9": lambda w: 10**9,
       "straddle": lambda w: -(w // 2), "n1e9": lambda w: -(10**9)}


def neg(l):
    return l[1:] if l.startswith("~") else "~" + l


def norm(terms, rhs):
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


class Var:
    def __init__(self, name, lo, hi, enc):
        self.name, self.lo, self.hi, self.enc = name, lo, hi, enc
        if enc == "off":
            n = (hi - lo).bit_length()
            self.terms = [(1 << i, f"{name}_bit_{i}") for i in range(n)]
            self.const = lo
        else:
            h = hi.bit_length() if lo >= 0 else max(-lo - 1, hi).bit_length()
            self.terms = [(1 << j, f"i[{name}][b{j}]") for j in range(h)]
            if lo < 0:
                self.terms.append((-(1 << h), f"i[{name}][sign]"))
            self.const = 0
        self.nbits = len(self.terms)

    def ge_row(self, k):  # x >= k
        return list(self.terms), k - self.const

    def le_row(self, k):  # x <= k
        return [(-c, l) for c, l in self.terms], -(k - self.const)

    def atom(self, v):
        return f"{self.name}_ge_{v}" if self.enc == "off" else f"i[{self.name}][ge{v}]"

    def comment(self):
        if self.enc == "off":
            return f"* {self.name} = {self.lo} + sum 2^i {self.name}_bit_i, in {self.lo}..{self.hi}"
        return f"* {self.name} in {self.lo}..{self.hi}, two's complement"


def implies(lit, row):
    t, r = norm(*row)
    return t + [(r, neg(lit))], r


def model(enc, lo, w, kind, comments=False):
    hi = lo + w - 1
    x, y = Var("x", lo, hi, enc), Var("y", lo, hi, enc)
    c = 2 * lo + w - 1 + w // 7
    rows = []
    for v in (x, y):
        rows += [v.ge_row(v.lo), v.le_row(v.hi)]
    s = x.terms + y.terms
    sc = x.const + y.const
    rows.append(([(-a, l) for a, l in s], -(c - sc)))  # R
    ids = {"R": len(rows)}
    if kind == "unsat":
        rows.append((list(s), c + 1 - sc))
        ids["U"] = len(rows)
    else:
        m = lo + w // 2 + 1
        rows.append(implies("zz", x.ge_row(m)))
        rows.append(implies("~zz", x.le_row(m - 1)))
    out = [f"* #variable= {x.nbits + y.nbits + 1} #constraint= {len(rows)}"]
    if comments:
        out += [x.comment(), y.comment()]
    out += [fmt(*r) for r in rows]
    return "\n".join(out) + "\n", x, y, c, ids


def mint(v, k):
    """The red pair defining [v >= k]: B1 atom -> v >= k, B2 v >= k -> atom."""
    a = v.atom(k)
    b1 = implies(a, v.ge_row(k))
    b2 = implies(neg(a), v.le_row(k - 1))
    lab = a.replace("[", "_").replace("]", "_")
    return a, [f"@B1{lab} red {fmt(*b1)[:-2]}: {a} -> 0 ;", f"@B2{lab} red {fmt(*b2)[:-2]}: {a} -> 1 ;"], f"@B1{lab}"


def proofs(enc, lo, w, x, y, c, ids):
    head = ["pseudo-Boolean proof version 3.0", f"f {ids['N']} ;"]
    tail = ["output NONE ;", "conclusion NONE ;", "end pseudo-Boolean proof ;"]
    ell = lo + w // 3
    t = c - ell + 1
    out = {}
    for var, tt in {"ok": t, "flip": t - 1}.items():
        ya, ylines, yb1 = mint(y, ell)
        xa, xlines, xb1 = mint(x, t)
        body = ylines + xlines + [f"@g pol {ids['R']} {yb1} + {xb1} + s ;",
                                  f"ia +1 ~{ya} +1 ~{x.atom(tt)} >= 1 : @g ;"]
        if var == "flip":
            fa, flines, _ = mint(x, tt)
            body = ylines + xlines + flines + body[len(ylines) + len(xlines):]
        out[f"prop.{var}"] = "\n".join(head + body + tail) + "\n"
    m = lo + w // 2 + 1
    a, lines, _ = mint(x, m)
    out["reif.ok"] = "\n".join(head + lines + [f"rup +1 ~zz +1 {a} >= 1 ;"] + tail) + "\n"
    a, lines, _ = mint(x, m + 1)
    out["reif.flip"] = "\n".join(head + lines + [f"rup +1 ~zz +1 {a} >= 1 ;"] + tail) + "\n"
    return out


def main():
    root = sys.argv[1]
    os.makedirs(root, exist_ok=True)
    man = open(os.path.join(root, "manifest.tsv"), "w")
    man.write("enc\tlo_kind\tlo\tw\tbits_per_var\tcase\topb\tpbp\n")
    for w in WIDTHS:
        for lk, lof in LOS.items():
            lo = lof(w)
            for enc in ("off", "tc"):
                d = os.path.join(root, f"w{w}", lk, enc)
                os.makedirs(d, exist_ok=True)
                for kind in ("sat", "unsat"):
                    for cm in (False, True) if kind == "sat" else (False,):
                        text, x, y, c, ids = model(enc, lo, w, kind, cm)
                        ids["N"] = text.count(";")
                        opb = os.path.join(d, f"{kind}{'.cmt' if cm else ''}.opb")
                        open(opb, "w").write(text)
                        if cm:
                            if kind == "sat":
                                man.write(f"{enc}\t{lk}\t{lo}\t{w}\t{x.nbits}\tprop.ok.cmt\t{opb}\t{os.path.join(d, 'prop.ok.pbp')}\n")
                            continue
                        if kind == "sat":
                            for case, ptxt in proofs(enc, lo, w, x, y, c, ids).items():
                                p = os.path.join(d, f"{case}.pbp")
                                open(p, "w").write(ptxt)
                                man.write(f"{enc}\t{lk}\t{lo}\t{w}\t{x.nbits}\t{case}\t{opb}\t{p}\n")
                        else:
                            p = os.path.join(d, "unsat.ok.pbp")
                            open(p, "w").write("\n".join([
                                "pseudo-Boolean proof version 3.0", f"f {ids['N']} ;",
                                f"@u pol {ids['R']} {ids['U']} + ;", "output NONE ;",
                                "conclusion UNSAT : @u ;", "end pseudo-Boolean proof ;"]) + "\n")
                            man.write(f"{enc}\t{lk}\t{lo}\t{w}\t{x.nbits}\tunsat.ok\t{opb}\t{p}\n")
    for nv in (10**5, 10**6):
        for cm in (False, True):
            d = os.path.join(root, "many")
            os.makedirs(d, exist_ok=True)
            opb = os.path.join(d, f"v{nv}{'.cmt' if cm else ''}.opb")
            with open(opb, "w") as f:
                f.write(f"* #variable= {4 * nv} #constraint= {2 * nv}\n")
                for k in range(nv):
                    v = Var(f"v{k}", 1000, 1015, "off")
                    if cm:
                        f.write(v.comment() + "\n")
                    f.write(fmt(*v.ge_row(1000)) + "\n" + fmt(*v.le_row(1015)) + "\n")
            p = os.path.join(d, f"v{nv}.pbp")
            open(p, "w").write("pseudo-Boolean proof version 3.0\nf {} ;\noutput NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n".format(2 * nv))
            man.write(f"off\tmany\t1000\t16\t4\tmany{nv}{'.cmt' if cm else ''}\t{opb}\t{p}\n")
    man.close()


if __name__ == "__main__":
    main()
