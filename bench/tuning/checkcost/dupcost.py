#!/usr/bin/env python3
"""agent-checkcost (D-0386): how much of the checker's `rup` time goes to lines whose constraint was
already written earlier in the same proof (a trace line rewritten after the backjump that deleted it).

  dupcost.py PREFIX [MAXLINES]

Streams PREFIX.pbp beside PREFIX.prof.lines (veripb-prof's records, in file order). A `rup` line's key
is the hash of its body (the text after "rup "); a line whose key was seen before is a REPEAT.
Prints lines and seconds for first writes and repeats, and the repeats whose previous copy was still
live (not deleted in between) apart, since those are a duplicate the writer could have cited.
"""
import os
import re
import sys

import numpy as np

REC = np.dtype({"names": ["line", "kind", "ns", "db"], "formats": ["<u4", "u1", "<u4", "<u4"],
                "offsets": [0, 4, 5, 9], "itemsize": 13})
LABEL = re.compile(rb"^@c(\d+) ")
DELID = re.compile(rb"@c(\d+)")


def main():
    prefix = sys.argv[1]
    maxlines = int(sys.argv[2]) if len(sys.argv) > 2 else 1 << 62
    recs = np.fromfile(prefix + ".prof.lines", dtype=REC)
    scale = 1000.0 if os.path.exists(prefix + ".prof.bin") else 1.0
    t_of = {}
    for r in recs:
        if r["kind"] == 0:
            t_of[int(r["line"]) + 1] = float(r["ns"]) * scale
    last = max(t_of) if t_of else 0
    seen = {}  # key -> id of the latest copy
    live = set()
    first_n = rep_n = rep_live_n = 0
    first_t = rep_t = rep_live_t = 0.0
    with open(prefix + ".pbp", "rb") as f:
        for n, line in enumerate(f, 1):
            if n > last or n > maxlines:
                break
            if line.startswith(b"del id"):
                for m in DELID.finditer(line):
                    live.discard(int(m.group(1)))
                continue
            if line.startswith(b"del range"):
                ids = [int(x) for x in DELID.findall(line)]
                if len(ids) == 2:
                    for x in range(ids[0], ids[1]):
                        live.discard(x)
                continue
            m = LABEL.match(line)
            if not m:
                continue
            cid = int(m.group(1))
            rest = line[m.end():]
            if not rest.startswith(b"rup "):
                continue
            key = hash(rest)
            t = t_of.get(n, 0.0)
            prev = seen.get(key)
            if prev is None:
                first_n += 1
                first_t += t
            else:
                rep_n += 1
                rep_t += t
                if prev in live:
                    rep_live_n += 1
                    rep_live_t += t
            seen[key] = cid
            live.add(cid)
    tot = first_t + rep_t
    print(f"rup lines read {first_n + rep_n}, rup time {tot * 1e-9:.1f} s")
    print(f"first writes {first_n} lines {first_t * 1e-9:.1f} s")
    print(f"repeats {rep_n} lines {rep_t * 1e-9:.1f} s ({rep_t / max(tot, 1):.3f} of the rup time)")
    print(f"  of which the previous copy still live {rep_live_n} lines {rep_live_t * 1e-9:.1f} s")


if __name__ == "__main__":
    main()
