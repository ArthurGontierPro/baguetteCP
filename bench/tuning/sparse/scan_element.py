#!/usr/bin/env python3
"""agent-sparse (D-0392): the REACH of an encoding change for element results, measured on
D-0306's flattened Challenge files. For every `array_int_element(idx, arr, res)` with a
variable result: the result's declared width (the order ladder it carries), the number of
values it can take (arr over idx's declared domain, inside res's declaration), whether arr
is affine in idx over that domain, the gcd of the values' offsets, and which other
families hold res on the order encoding (compile.ml's held_families). One TSV line per
instance on stdout:  instance  n_elem  n_wide  ladder_wide  n_affine_wide  n_gcd_wide
n_sparse_wide  n_wide_in_lin  n_wide_other_hold  max_width ; with -v, one line per wide
result on stderr. "Wide": declared width >= 64 and at most width/8 values.
  scan_element.py FZN...
"""
import math, re, sys
from functools import reduce

HOLDERS = {"all_different_int", "baguette_global_cardinality", "fzn_global_cardinality",
           "baguette_cumulative", "baguette_regular", "baguette_inverse", "baguette_member",
           "baguette_member_bool", "baguette_table", "baguette_table_bool", "baguette_circuit"}
LIN = {"int_lin_eq", "int_lin_le", "int_lin_ne", "int_lin_le_reif", "int_lin_eq_reif",
       "int_lin_ne_reif"}

ident = r"[A-Za-z_][A-Za-z0-9_]*"
re_var = re.compile(r"^var\s+(.*?):\s*(" + ident + r")\b")
re_arr = re.compile(r"^array\s*\[[^\]]*\]\s*of\s+int\s*:\s*(" + ident + r")[^=]*=\s*\[(.*?)\]")
re_varr = re.compile(r"^array\s*\[[^\]]*\]\s*of\s+var\s+[^:]*:\s*(" + ident + r")[^=]*=\s*\[(.*?)\]")
re_con = re.compile(r"^constraint\s+(" + ident + r")\s*\(")


def con_args(line, start):
    """The text between the '(' ending at [start] and its matching ')'."""
    depth = 1
    i = start
    while i < len(line) and depth:
        c = line[i]
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        i += 1
    return line[start:i - 1]


def dom_of(s):
    s = s.strip()
    m = re.match(r"^(-?\d+)\s*\.\.\s*(-?\d+)$", s)
    if m:
        return ("int", int(m.group(1)), int(m.group(2)))
    m = re.match(r"^\{(.*)\}$", s)
    if m:
        vals = sorted({int(x) for x in m.group(1).split(",") if x.strip()})
        return ("set", vals)
    if s == "bool":
        return ("int", 0, 1)
    return ("free",)


def split_args(s):
    out, depth, cur = [], 0, []
    for ch in s:
        if ch in "[(":
            depth += 1
        elif ch in "])":
            depth -= 1
        if ch == "," and depth == 0:
            out.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if cur:
        out.append("".join(cur).strip())
    return out


def scan(path, verbose):
    doms, arrs, varrs, elems, cons = {}, {}, {}, [], []
    with open(path) as f:
        for line in f:
            if line.startswith("var"):
                m = re_var.match(line)
                if m:
                    doms[m.group(2)] = dom_of(m.group(1))
            elif line.startswith("array"):
                m = re_arr.match(line)
                if m:
                    arrs[m.group(1)] = [int(x) for x in m.group(2).split(",") if x.strip()]
                else:
                    m = re_varr.match(line)
                    if m:
                        varrs[m.group(1)] = [x.strip() for x in m.group(2).split(",")]
            elif line.startswith("constraint"):
                m = re_con.match(line)
                if not m:
                    continue
                name = m.group(1)
                if name != "array_int_element" and name not in HOLDERS and name not in LIN:
                    continue
                args = split_args(con_args(line, m.end()))
                if name == "array_int_element":
                    elems.append(args)
                elif name in HOLDERS or name in LIN:
                    cons.append((name, args))

    def names_in(a):
        a = a.strip()
        if a.startswith("["):
            return [x.strip() for x in a[1:-1].split(",") if x.strip()]
        if a in varrs:
            return varrs[a]
        return [a]

    held, inlin = {}, set()
    for name, args in cons:
        vs = set()
        for a in args:
            vs.update(names_in(a))
        if name in LIN:
            inlin.update(vs)
        else:
            for v in vs:
                held.setdefault(v, set()).add(name)
    # element results and indices held by element itself, counted per variable
    elem_uses = {}
    for a in elems:
        for v in (a[0], a[2]):
            elem_uses[v] = elem_uses.get(v, 0) + 1
    for v, d in doms.items():
        if d[0] == "set" and len(d[1]) >= 2 and d[1][-1] - d[1][0] + 1 > len(d[1]):
            held.setdefault(v, set()).add("holes")

    n_elem = n_wide = ladder = n_aff = n_gcd = n_sparse = n_lin = n_other = 0
    maxw = 0
    for idx, arr, res in elems:
        if res not in doms:
            continue
        vals = arrs.get(arr)
        if vals is None and arr.startswith("["):
            vals = [int(x) for x in arr[1:-1].split(",") if x.strip()]
        if vals is None:
            continue
        n_elem += 1
        n = len(vals)
        if re.match(r"^-?\d+$", idx):
            js = [int(idx)]
        else:
            d = doms.get(idx, ("free",))
            if d[0] == "int":
                js = list(range(max(1, d[1]), min(n, d[2]) + 1))
            elif d[0] == "set":
                js = [j for j in d[1] if 1 <= j <= n]
            else:
                js = list(range(1, n + 1))
        rd = doms[res]
        if rd[0] == "int":
            lo, hi = rd[1], rd[2]
            ok = lambda v: lo <= v <= hi
        elif rd[0] == "set":
            lo, hi = rd[1][0], rd[1][-1]
            ss = set(rd[1])
            ok = lambda v: v in ss
        else:
            lo, hi = min(vals), max(vals)
            ok = lambda v: True
        pairs = [(j, vals[j - 1]) for j in js if ok(vals[j - 1])]
        V = sorted({v for _, v in pairs})
        if not V:
            continue
        width = hi - lo
        maxw = max(maxw, width)
        k = len(V)
        if width < 64 or k > width // 8:
            continue
        n_wide += 1
        ladder += width
        # affine in idx over the supporting indices
        aff = False
        if len(pairs) >= 1:
            if len(pairs) == 1:
                aff = True
            else:
                (j0, v0), (j1, v1) = pairs[0], pairs[1]
                if (v1 - v0) % (j1 - j0) == 0:
                    b = (v1 - v0) // (j1 - j0)
                    aff = all(v == v0 + b * (j - j0) for j, v in pairs)
        g = reduce(math.gcd, [v - V[0] for v in V], 0)
        scaled = (V[-1] - V[0]) // g if g else 0
        if aff:
            n_aff += 1
        elif scaled <= 64:
            n_gcd += 1
        else:
            n_sparse += 1
        if res in inlin:
            n_lin += 1
        other = held.get(res, set())
        if other or elem_uses.get(res, 0) > 1:
            n_other += 1
        if verbose:
            print("%s\t%s\tw=%d\tk=%d\tg=%d\tscaled=%d\taff=%s\tlin=%s\tother=%s\tnelem=%d"
                  % (path.split("/")[-1], res, width, k, g, scaled, aff, res in inlin,
                     ",".join(sorted(other)), elem_uses.get(res, 0)), file=sys.stderr)
    inst = path.split("/")[-1].replace(".baguette.fzn", "")
    print("\t".join(str(x) for x in (inst, n_elem, n_wide, ladder, n_aff, n_gcd, n_sparse,
                                     n_lin, n_other, maxw)))
    sys.stdout.flush()


if __name__ == "__main__":
    verbose = "-v" in sys.argv
    for p in [a for a in sys.argv[1:] if a != "-v"]:
        try:
            scan(p, verbose)
        except Exception as e:  # a file the scanner cannot read is reported, not fatal
            print("%s\tERROR %s" % (p, e))
