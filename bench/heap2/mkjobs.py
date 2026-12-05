#!/usr/bin/env python3
"""M21-memory-T6 (D-0334): the job lists of the switch campaign (section 4 of the record).

    mkjobs.py SET IDS_OR_RUNS FZNDIR > JOBS

SET is m, n or h. For m, the second argument lists RUNS (`<id>.defN` or `<id>.defP`, the runs D-0326's `def` saw
stopped by the heap budget); for n and h it lists instance ids, run in both modes. FZNDIR holds
<id>.baguette.fzn. Arms: def (`v=0x400`), defb (the same again, the noise floor), live (BAGUETTE_HEAP_READ=live).
The three arms of one instance and mode are adjacent, so that they run under the same load.
"""
import sys

ARMS = [("def", "OCAMLRUNPARAM=v=0x400"), ("defb", "OCAMLRUNPARAM=v=0x400"),
        ("live", "OCAMLRUNPARAM=v=0x400,BAGUETTE_HEAP_READ=live")]


def main():
    s, lst, fzn = sys.argv[1], sys.argv[2], sys.argv[3]
    runs = []
    for line in open(lst):
        x = line.strip()
        if not x or x.startswith("#"):
            continue
        if s == "m":
            i, m = x.rsplit(".def", 1)
            runs.append((i, m))
        else:
            runs += [(x, "N"), (x, "P")]
    for i, m in runs:
        flags = "--no-proof" if m == "N" else "--proof"
        for a, env in ARMS:
            print(f"{i}.{s}{a}{m} {env} {flags} {fzn}/{i}.baguette.fzn")


if __name__ == "__main__":
    main()
