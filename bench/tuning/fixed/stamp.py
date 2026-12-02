#!/usr/bin/env python3
"""M19-config-T14 (D-0309), after D-0303's stamp.py: copy stdin to stdout unchanged and, for every
`----------` line, append "<k> <seconds since this process started> <objective or ->" to the file
named by argv[1]. The objective is the solution's `NAME = V;` line, NAME being argv[2] (the
objective variable of the flattened file, made an output variable by prep.py). The time to the
first solution and the incumbents' timeline of a run, read from the solver's own output stream."""
import sys, time

t0 = time.monotonic()
k = 0
obj = "-"
key = (sys.argv[2] + " = ") if len(sys.argv) > 2 and sys.argv[2] != "-" else None
with open(sys.argv[1], "w") as log:
    for line in sys.stdin:
        sys.stdout.write(line)
        if key and line.startswith(key):
            obj = line[len(key):].strip().rstrip(";")
        if line.strip() == "----------":
            sys.stdout.flush()
            k += 1
            log.write("%d %.3f %s\n" % (k, time.monotonic() - t0, obj))
            log.flush()
            obj = "-"
