#!/usr/bin/env python3
"""D-0344 (agent-pbcost2): veripb's time along its proof. Runs `veripb -p OPB PBP` and writes, each time the
progress percentage changes, `seconds percent` to OUT; the percentage is of the proof's bytes, so a slow stretch of
the curve names a stretch of the file.      pbcost2_vprog.py OUT OPB PBP"""
import re, subprocess, sys, time
out, opb, pbp = sys.argv[1:4]
p = subprocess.Popen(["/users/grad/arthur/.cargo/bin/veripb", "-p", opb, pbp], stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT)
t0 = time.time(); last = None; buf = b""
with open(out, "w") as f:
    while True:
        b = p.stdout.read1(65536)
        if not b:
            break
        buf = (buf + b)[-4096:]
        for m in re.finditer(rb"Progress:\s+([\d.]+)%", buf):
            pc = m.group(1).decode()
            if pc != last:
                last = pc; f.write("%.2f %s\n" % (time.time() - t0, pc)); f.flush()
        tail = buf[-200:]
        if b"VERIFIED" in buf or b"error" in buf.lower():
            f.write("# " + buf[-300:].decode(errors="replace").replace("\n", " | ") + "\n"); f.flush()
            buf = b""
    f.write("# exit %d after %.1f s\n" % (p.wait(), time.time() - t0))
