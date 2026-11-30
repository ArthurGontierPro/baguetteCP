#!/usr/bin/env python3
"""D-0289: the example model (x in 1000..1007, y in 1000..1003, x + y <= 2005, x >= 1005)
written in two's-complement bits with cake's / GCS's names (option C), and the red pair of
one atom, for the report. Usage: example_c.py"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_names as g  # noqa: E402

for enc in ("off", "tc"):
    x, y = g.Var("x", 1000, 1007, enc), g.Var("y", 1000, 1003, enc)
    rows = [x.ge_row(1000), x.le_row(1007), y.ge_row(1000), y.le_row(1003)]
    s = x.terms + y.terms
    rows.append(([(-a, l) for a, l in s], -(2005 - x.const - y.const)))
    rows.append(x.ge_row(1005))
    print(f"--- {enc}: {x.nbits} + {y.nbits} bits")
    for r in rows:
        print(g.fmt(*r))
    a, lines, _ = g.mint(x, 1006)
    print("\n".join(lines))
