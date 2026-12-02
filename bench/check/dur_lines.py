#!/usr/bin/env python3
"""M11-complexity-T22 (D-0311). Which rup lines carry the checker's time.

The instrumented checker (veripb_instr.patch) writes, under D0311_DUR=FILE, one little-endian u32
of microseconds per UNHINTED rup line, in the order of the proof. This script reads them beside the
proof and prints: the share of the rup time carried by the costliest 0.1 %, 1 % and 10 % of the
lines, the time by number of literals of the line, and the costliest lines themselves.

    dur_lines.py P.pbp FILE.dur [TOP]
"""
import struct, sys


def main():
    pbp, dur = sys.argv[1], sys.argv[2]
    top = int(sys.argv[3]) if len(sys.argv) > 3 else 15
    raw = open(dur, "rb").read()
    n = len(raw) // 4
    us = struct.unpack("<%dI" % n, raw[: 4 * n])
    tot = sum(us)
    srt = sorted(us, reverse=True)
    print("rup lines timed %d, total %.1f s, mean %.0f us, median %d us, max %.1f ms" % (n, tot / 1e6, tot / max(1, n), srt[n // 2] if n else 0, (srt[0] if n else 0) / 1e3))
    for f in (0.001, 0.01, 0.1, 0.5):
        k = max(1, int(n * f))
        print("  costliest %5.1f %% of the lines: %5.1f %% of the time (each over %d us)" % (100 * f, 100.0 * sum(srt[:k]) / max(1, tot), srt[k - 1]))
    by_len = {}
    heavy = []
    thr = srt[min(n - 1, top - 1)] if n else 0
    k = 0
    for line in open(pbp, errors="replace"):
        if not line.startswith("@c"):
            continue
        t = line.split(None, 2)
        if t[1] != "rup" or " : " in line:
            continue
        if k >= n:
            break
        d = us[k]
        k += 1
        nl = (len(t[2].split()) - 3) // 2
        b = nl if nl <= 4 else (8 if nl <= 8 else (32 if nl <= 32 else 999))
        e = by_len.setdefault(b, [0, 0])
        e[0] += 1
        e[1] += d
        if d >= thr and len(heavy) < 3 * top:
            heavy.append((d, line[:260].rstrip()))
    print("by number of literals (<=4 exact, then <=8, <=32, more): lines, share of lines, share of time, mean us")
    for b in sorted(by_len):
        c, d = by_len[b]
        print("  %4d  %9d  %5.1f %%  %5.1f %%  %8.0f" % (b, c, 100.0 * c / max(1, k), 100.0 * d / max(1, tot), d / c))
    print("costliest lines:")
    for d, l in sorted(heavy, reverse=True)[:top]:
        print("  %8.1f ms  %s" % (d / 1e3, l))


main()
