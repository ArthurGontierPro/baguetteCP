#!/usr/bin/env python3
"""bench/tuning/lns/stamp.py FILE (D-0320, after D-0303's): copy stdin to stdout unchanged and, for
every `----------` line, append "<k> <seconds since this process started>" to FILE. The time of each
solution of a run, read from the solver's own output stream."""
import sys
import time

t0 = time.monotonic()
k = 0
with open(sys.argv[1], "w") as log:
    for line in sys.stdin:
        sys.stdout.write(line)
        sys.stdout.flush()
        if line.strip() == "----------":
            k += 1
            log.write("%d %.3f\n" % (k, time.monotonic() - t0))
            log.flush()
