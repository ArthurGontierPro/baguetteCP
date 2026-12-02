#!/usr/bin/env python3
"""M19-config-T14 (D-0309): runs of a campaign that were started twice at once. dupcheck.py DIR LOG [LOG ...]

A scheduler relaunched while jobs of the previous one are still alive starts those jobs again when they have
no NAME.done yet, and the two then write the same files (job.sh's per-run lock prevents it since it exists).
A launch log line is written for every line of the list, finished runs included, so a run is a suspect when
one of its later launch times precedes the time its NAME.done was written. Prints the suspects, to be removed
and run again. Standard library only."""
import datetime, os, sys

d = sys.argv[1]
launch = {}
for log in sys.argv[2:]:
    for line in open(log):
        f = line.split()
        if len(f) >= 4:
            t = datetime.datetime.fromisoformat(f[0]).timestamp()
            launch.setdefault(f[3], set()).add(t)
for name, ts in sorted(launch.items()):
    done = os.path.join(d, "out", name + ".done")
    if not os.path.exists(done):
        print("%s NOT-DONE" % name)
        continue
    m = os.path.getmtime(done)
    ts = sorted(ts)
    later = [t for t in ts[1:] if t < m - 1]
    if later:
        print("%s launched %s, done %s" % (name, " ".join(datetime.datetime.fromtimestamp(t).strftime("%H:%M:%S") for t in ts),
                                          datetime.datetime.fromtimestamp(m).strftime("%H:%M:%S")))
