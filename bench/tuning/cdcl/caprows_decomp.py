#!/usr/bin/env python3
"""D-0377 (agent-caprows): D-0371's pilot (one draw, 300 s, both modes, binary 68fe320e) read for the caps: where `T1`
and `T2` differ from `K` in completion, D-0352 section 1's class of each difference, and the price a conflict over
the whole 300 s trajectory.

Class (D-0352 section 1): the loser is the arm without the answer (VERIFIED with proof). `search` when the loser ran
to its limit with at least as many conflicts as the winner needed, `price` when it made fewer (at the winner's price
a conflict it would have reached them), `check` for an answer whose proof was not VERIFIED, `stop` for exit 5 or 137.

The price over the trajectory: instructions:u a conflict (the pilot's perf stat), arm over K, geometric mean over the
instances where both runs have at least 1 000 conflicts, split into those both ran to 300 s and the rest.

    caprows_decomp.py IDS OUT FZN ARM [ARM ...]
"""
import math
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import seed_rule as sr  # noqa: E402

ac = sr.ac


def instr(out, i, a, m):
    try:
        for l in open(os.path.join(out, f"{i}.{a}{m}.perf")):
            f = l.strip().split(",")
            if len(f) > 2 and f[2].startswith("instructions"):
                return int(f[0])
    except (OSError, ValueError):
        pass
    return None


def rss(out, i, a, m):
    try:
        t = open(os.path.join(out, f"{i}.{a}{m}.time")).read().split()
        return int(t[2])
    except (OSError, IndexError, ValueError):
        return None


def gm(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def main():
    ids_p, out, fzn = sys.argv[1:4]
    arms = sys.argv[4:]
    ids = [l.split("\t")[0].strip() for l in open(ids_p) if l.strip() and not l.startswith("#")]
    data = sr.load(ids, out, fzn, ["K"] + arms)
    for m, mode in (("N", "without proof"), ("P", "with proof")):
        print(f"\n## {mode}")
        for a in arms:
            cls = {}
            lines = []
            for i in ids:
                x, y = data.get((i, "K", m)), data.get((i, a, m))
                if x is None or y is None:
                    continue
                cx, cy = ac.complete(x), ac.complete(y)
                if cx == cy:
                    continue
                win, lose, wa, la = (x, y, "K", a) if cx else (y, x, a, "K")
                if lose["rc"] in (5, 137):
                    c = "stop"
                elif m == "P" and ac.complete(dict(lose, verdict="VERIFIED", trust=True)):
                    c = "check"
                else:
                    c = "search" if lose["c"].get("conflicts", 0) >= win["c"].get("conflicts", 0) else "price"
                cls.setdefault((c, "gain" if cy else "loss"), []).append(i)
                ipc = lambda r, arm: (instr(out, i, arm, m) or 0) / max(r["c"].get("conflicts", 1), 1) / 1e6
                lines.append(f"  {i}: {a} {'gains' if cy else 'loses'}, class {c}; winner {wa} {win['t']:.0f} s "
                             f"{win['c'].get('conflicts', 0)} conflicts {ipc(win, wa):.1f} M instr/conflict, loser {la} "
                             f"{lose['t']:.0f} s {lose['c'].get('conflicts', 0)} conflicts {ipc(lose, la):.1f} M")
            summ = ", ".join(f"{c} {k} {len(v)}" for (c, k), v in sorted(cls.items()))
            print(f"{a} against K: {summ or 'no difference'}")
            print("\n".join(lines))
            # the price over the trajectory
            full, rest, mem = [], [], []
            for i in ids:
                x, y = data.get((i, "K", m)), data.get((i, a, m))
                if x is None or y is None:
                    continue
                kx, ky = x["c"].get("conflicts", 0), y["c"].get("conflicts", 0)
                ix, iy = instr(out, i, "K", m), instr(out, i, a, m)
                rx, ry = rss(out, i, "K", m), rss(out, i, a, m)
                if rx and ry:
                    mem.append(ry / rx)
                if kx < 1000 or ky < 1000 or not ix or not iy:
                    continue
                r = (iy / ky) / (ix / kx)
                (full if not ac.complete(x) and not ac.complete(y) else rest).append(r)
            print(f"  {a}/K instructions a conflict: both to 300 s {gm(full):.3f} (n={len(full)}), the others "
                  f"{gm(rest):.3f} (n={len(rest)}); peak RSS {gm(mem):.3f} (n={len(mem)})")


main()
