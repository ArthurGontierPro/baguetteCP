#!/usr/bin/env python3
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). callers.py PERF.data REGEX [DEPTH]: for the samples whose stack holds a frame matching
# REGEX (the innermost such frame), the chain of its DEPTH callers, as a share of all samples.
import sys, subprocess, re, collections
f, rx = sys.argv[1], re.compile(sys.argv[2]); depth = int(sys.argv[3]) if len(sys.argv) > 3 else 2
p = subprocess.Popen(['perf', 'script', '-i', f, '-F', 'ip,sym'], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
strip = re.compile(r'_\d+$'); c = collections.Counter(); total = 0; frames = []
def flush():
    global total
    if not frames: return
    total += 1
    fr = [strip.sub('', x) for x in frames]
    for i, x in enumerate(fr):
        if rx.search(x):
            c[' < '.join(fr[i:i + 1 + depth])] += 1; break
for line in p.stdout:
    s = line.strip()
    if not s: flush(); frames = []
    else:
        t = s.split(None, 1); frames.append(t[1].replace(' (inlined)', '') if len(t) > 1 else t[0])
flush()
for k, n in c.most_common(25): print(f'{n/total*100:6.2f}  {k[:230]}')
