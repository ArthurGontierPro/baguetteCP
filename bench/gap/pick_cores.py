#!/usr/bin/env python3
"""bench/gap/pick_cores.py N [AVOID] -- print the N idlest logical cores, one per line.

Samples /proc/stat for 3 s. A core in AVOID (a list like `84-95,180-191`) is never printed. A
core whose hyperthread sibling is busy counts as half busy, so that a pinned run does not share
a physical core with somebody else's run. At most one logical core per physical core is taken
while enough physical cores are idle. Exit 1 when fewer than N cores are under 50 % busy: the
node is full and the caller must not start.
"""
import sys
import time


def parse(spec):
    out = set()
    for part in spec.split(","):
        if not part:
            continue
        a, _, b = part.partition("-")
        out.update(range(int(a), int(b or a) + 1))
    return out


def sample():
    d = {}
    for l in open("/proc/stat"):
        p = l.split()
        if p[0].startswith("cpu") and p[0] != "cpu":
            v = list(map(int, p[1:]))
            d[int(p[0][3:])] = (sum(v), v[3] + v[4])
    return d


def main(argv):
    n = int(argv[0])
    avoid = parse(argv[1]) if len(argv) > 1 else set()
    a = sample()
    time.sleep(3)
    b = sample()
    busy = {c: 1.0 - (b[c][1] - a[c][1]) / max(1, b[c][0] - a[c][0]) for c in a}
    sib = {}
    for c in busy:
        try:
            s = open("/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list" % c).read().strip()
            sib[c] = [x for x in parse(s) if x != c]
        except OSError:
            sib[c] = []
    score = {c: busy[c] + 0.5 * max([busy.get(s, 0) for s in sib[c]] or [0]) for c in busy if c not in avoid}
    chosen, phys = [], set()
    for c in sorted(score, key=lambda c: (score[c], c)):
        key = min([c] + sib[c])
        if key in phys or score[c] >= 0.5:
            continue
        chosen.append(c)
        phys.add(key)
        if len(chosen) == n:
            break
    if len(chosen) < n:
        sys.stderr.write("pick_cores: only %d idle cores of %d asked\n" % (len(chosen), n))
        return 1
    print("\n".join(map(str, chosen)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
