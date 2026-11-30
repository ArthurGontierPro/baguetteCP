#!/usr/bin/env python3
"""D-0289: the lower bounds of the integer variables of a flattened Challenge set, and what the
two's complement bits of cake_pb_cp and GCS would cost against baguette's offset bits.

For every `var LO..HI: name` and `var {v, ...}: name` declaration (one per line, as MiniZinc
writes them; `array ... of var` declarations alias variables already declared and are skipped):

  offset bits  bit_length(HI - LO)                     (PROOF-FORMAT section 3, D-0130)
  tc bits      bit_length(HI) when LO >= 0, else       (PROOF-FORMAT section 3b, cake's
               bit_length(max(-LO - 1, HI)) + 1 sign    bit_width; GCS likewise)

Widths 0 and 1 stay on the order encoding by rule, so the bit totals count width >= 2 only.
Also counts identifiers holding a character outside [A-Za-z0-9_] (sanitised by Lit.sanitize).
Usage: scan_lo.py FLATDIR > out.tsv   (one row per instance, a TOTAL row last)
"""

import os
import re
import sys

DECL = re.compile(r"^var\s+(-?\d+)\.\.(-?\d+)\s*:\s*([^\s:;=]+)")
SETDECL = re.compile(r"^var\s+\{([^}]*)\}\s*:\s*([^\s:;=]+)")
PLAIN = re.compile(r"^[A-Za-z0-9_]+$")


def tc_bits(lo, hi):
    if lo >= 0:
        return hi.bit_length()
    return max(-lo - 1, hi).bit_length() + 1


def scan(path):
    c = dict(n=0, lo0=0, lopos=0, loneg=0, wide=0, offb=0, tcb=0, odd=0, big=0)
    example = ""
    with open(path, "r", errors="replace") as f:
        for line in f:
            if not line.startswith("var "):
                if line.startswith("constraint") or line.startswith("solve"):
                    break
                continue
            m = DECL.match(line)
            if m:
                lo, hi, name = int(m.group(1)), int(m.group(2)), m.group(3)
            else:
                m = SETDECL.match(line)
                if not m:
                    continue
                vals = [int(v) for v in re.split(r"[,\s]+", m.group(1).strip()) if v]
                if not vals:
                    continue
                lo, hi, name = min(vals), max(vals), m.group(2)
            c["n"] += 1
            if lo == 0:
                c["lo0"] += 1
            elif lo > 0:
                c["lopos"] += 1
            else:
                c["loneg"] += 1
            if not PLAIN.match(name):
                c["odd"] += 1
                example = example or name
            if hi - lo >= 2:
                c["wide"] += 1
                o, t = (hi - lo).bit_length(), tc_bits(lo, hi)
                c["offb"] += o
                c["tcb"] += t
                if t - o >= 5:
                    c["big"] += 1
    return c, example


def main():
    root = sys.argv[1]
    keys = ["n", "lo0", "lopos", "loneg", "wide", "offb", "tcb", "big", "odd"]
    print("instance\t" + "\t".join(keys) + "\todd_example")
    tot = dict.fromkeys(keys, 0)
    for dirpath, _, files in sorted(os.walk(root)):
        for fn in sorted(files):
            if not fn.endswith(".baguette.fzn"):
                continue
            c, ex = scan(os.path.join(dirpath, fn))
            for k in keys:
                tot[k] += c[k]
            print(fn + "\t" + "\t".join(str(c[k]) for k in keys) + "\t" + ex, flush=True)
    print("TOTAL\t" + "\t".join(str(tot[k]) for k in keys) + "\t")


if __name__ == "__main__":
    main()
