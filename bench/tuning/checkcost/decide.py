#!/usr/bin/env python3
"""agent-checkcost (D-0386): the table and the verdict of D-0386 section 5's rule.

  decide.py DECS DECK REGEN KOLD SOLVEPAIR LIMIT

DECS and DECK are pair.sh's output directories for the sets S and K (the new arm's proofs and both
arms' checks), REGEN and KOLD the old arm's runs, SOLVEPAIR solvepair.sh's directory, LIMIT the check
limit of the verified count (3600). A check is VERIFIED when veripb printed a line starting
"s VERIFIED" and exited 0 within the limit.
"""
import os
import re
import statistics
import sys


def read(p):
    try:
        with open(p) as f:
            return f.read()
    except OSError:
        return ""


def kv(s, k):
    m = re.search(k + r"=([0-9.]+)", s)
    return float(m.group(1)) if m else None


def stats_counts(err):
    out = {}
    for ln in err.splitlines():
        m = re.match(r"stats: (nodes|conflicts)\s+(\d+)", ln)
        if m:
            out[m.group(1)] = int(m.group(2))
    return out


def check(d, i, tag, limit):
    vp = read(os.path.join(d, f"{i}.{tag}.vp"))
    done = read(os.path.join(d, f"{i}.{tag}.vdone"))
    if not done:
        return ("RUNNING", None)
    rc = kv(done, "rc")
    t = kv(read(os.path.join(d, f"{i}.{tag}.vtime")), "wall") or kv(done, "wall")
    if rc == 0 and re.search(r"^s VERIFIED", vp, re.M):
        return ("VERIFIED" if t <= limit else "VERIFIED-LATE", t)
    if rc == 124:
        return ("TIMEOUT", t)
    if re.search(r"Checking error|Verification error", vp):
        return ("REFUSED", t)
    return (f"ERROR rc={rc}", t)


MD = "--md" in sys.argv


def main():
    decs, deck, regen, kold, sp, limit = [a for a in sys.argv[1:] if a != "--md"][:6]
    limit = float(limit)
    verdict = {}
    for name, d, old in (("S", decs, regen), ("K", deck, kold)):
        lst = sorted(f[: -len(".solved")] for f in os.listdir(d) if f.endswith(".solved"))
        print(f"\n== set {name}: {len(lst)} instances solved by the new arm")
        print("instance\tstdout\tcounts\told check\tnew check\tratio\told GB\tnew GB")
        vo = vn = 0
        so = sn = 0.0
        lost = []
        same_all = True
        refused = 0
        for i in lst:
            st = read(os.path.join(d, f"{i}.stdout")).strip()
            co = stats_counts(read(os.path.join(old, f"{i}.err")))
            cn = stats_counts(read(os.path.join(d, f"{i}.err")))
            counts = "same" if co and co == cn else f"{co} {cn}"
            if st != "same" or counts != "same":
                same_all = False
            o, to = check(d, i, "old", limit)
            n, tn = check(d, i, "new", limit)
            refused += n == "REFUSED"
            vo += o == "VERIFIED"
            vn += n == "VERIFIED"
            if o == "VERIFIED" and n != "VERIFIED":
                lost.append(i)
            if to and tn and o.startswith("VERIFIED") and n.startswith("VERIFIED"):
                so += to
                sn += tn
            gbo = os.path.getsize(os.path.join(old, f"{i}.pbp")) / 1e9 if os.path.exists(os.path.join(old, f"{i}.pbp")) else float("nan")
            gbn = os.path.getsize(os.path.join(d, f"{i}.pbp")) / 1e9 if os.path.exists(os.path.join(d, f"{i}.pbp")) else float("nan")
            ratio = f"{tn / to:.2f}" if to and tn else "-"
            if MD:
                fo = f"{o} {to:.0f} s" if to else o
                fn = f"{n} {tn:.0f} s" if tn else n
                print(f"| {i} | {fo} | {fn} | {ratio} | {gbo:.2f} | {gbn:.2f} |")
            else:
                print(f"{i}\t{st}\t{counts}\t{o} {to or 0:.0f}\t{n} {tn or 0:.0f}\t{ratio}\t{gbo:.2f}\t{gbn:.2f}")
        print(f"verified within {limit:.0f} s: old {vo}, new {vn}; refused (new) {refused}; lost {lost}")
        if so:
            print(f"sum of check times where both verified: old {so:.0f} s, new {sn:.0f} s, ratio {sn / so:.3f}")
        verdict[name] = dict(vo=vo, vn=vn, lost=lost, same=same_all, refused=refused,
                             ratio=(sn / so if so else None))
    print("\n== solver at equal nodes (solvepair, the two arms at once)")
    rows = sorted(f[: -len(".end")] for f in os.listdir(sp) if f.endswith(".end"))
    wo = {"S": 0.0, "K": 0.0}
    wn = {"S": 0.0, "K": 0.0}
    rr = {"S": [], "K": []}
    slist = set(os.listdir(decs))
    for i in rows:
        a = read(os.path.join(sp, f"{i}.old.time"))
        b = read(os.path.join(sp, f"{i}.new.time"))
        s = "S" if f"{i}.solved" in slist else "K"
        if kv(a, "wall") and kv(b, "wall"):
            wo[s] += kv(a, "wall")
            wn[s] += kv(b, "wall")
            rr[s].append(kv(b, "rss_kb") / kv(a, "rss_kb"))
        print(f"{i}\t{s}\t{read(os.path.join(sp, i + '.stdout')).strip()}\t"
              f"wall {kv(a, 'wall')} {kv(b, 'wall')}\tuser {kv(a, 'user')} {kv(b, 'user')}\t"
              f"rss {kv(a, 'rss_kb')} {kv(b, 'rss_kb')}")
    for s in ("S", "K"):
        if wo[s]:
            print(f"set {s}: sum of solve walls new/old {wn[s] / wo[s]:.3f}, median peak RSS ratio "
                  f"{statistics.median(rr[s]):.3f} over {len(rr[s])}")
    print("\n== the rule (D-0386 section 5)")
    print("1 identity:", verdict["S"]["same"] and verdict["K"]["same"])
    print("2 no refusal:", verdict["S"]["refused"] == 0 and verdict["K"]["refused"] == 0)
    print("3 S gain >= 3:", verdict["S"]["vn"] - verdict["S"]["vo"])
    print("4 K no loss and ratio <= 1:", verdict["K"]["lost"], verdict["K"]["ratio"])


if __name__ == "__main__":
    main()
