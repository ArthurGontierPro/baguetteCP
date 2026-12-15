#!/usr/bin/env python3
"""agent-proofcost3 (D-0393), copied from agent-checkcost (D-0387): the tables and the verdict of D-0387 section 4's rule from dec2.sh's directory.

  decide2.py DIR LIMIT SETFILE... [--md]

Each SETFILE names one set (its basename, e.g. setS.txt) by one instance id a line; the first set is S
(criterion 3), the others are control sets (criterion 4). A check is VERIFIED when veripb printed a line
starting "s VERIFIED" and exited 0, within LIMIT seconds for the counts.
"""
import os
import re
import statistics
import sys

MD = "--md" in sys.argv


def read(p):
    try:
        with open(p) as f:
            return f.read()
    except OSError:
        return ""


def kv(s, k):
    m = re.search(k + r"=([0-9.]+)", s)
    return float(m.group(1)) if m else None


def counts(err):
    out = {}
    for ln in err.splitlines():
        m = re.match(r"stats: (nodes|conflicts)\s+(\d+)", ln)
        if m:
            out[m.group(1)] = int(m.group(2))
    return out


def check(d, i, arm):
    done = read(os.path.join(d, f"{i}.{arm}.vdone"))
    if not done:
        return ("RUNNING", None)
    vp = read(os.path.join(d, f"{i}.{arm}.vp"))
    rc = kv(done, "rc")
    t = kv(read(os.path.join(d, f"{i}.{arm}.vtime")), "wall") or kv(done, "wall")
    if rc == 0 and re.search(r"^s VERIFIED", vp, re.M):
        return ("VERIFIED", t)
    if rc in (124, 143):
        return ("TIMEOUT", t)
    if re.search(r"Checking error|Verification error", vp):
        return ("REFUSED", t)
    return (f"ERROR rc={rc}", t)


def main():
    args = [a for a in sys.argv[1:] if a != "--md"]
    d, limit, setfiles = args[0], float(args[1]), args[2:]
    ok = {}
    for n, sf in enumerate(setfiles):
        name = os.path.basename(sf)
        lst = [l.strip() for l in open(sf) if l.strip()]
        print(f"\n== {name}: {len(lst)} instances")
        if MD:
            print("| instance | main | pool | ratio | GB main | GB pool | solve main | solve pool | RSS ratio |")
            print("|---|---|---|---|---|---|---|---|---|")
        vo = vn = refused = 0
        lost, same = [], True
        so = sn = wo = wn = 0.0
        rss = []
        for i in lst:
            st = read(os.path.join(d, f"{i}.stdout")).strip()
            co, cn = counts(read(os.path.join(d, f"{i}.old.err"))), counts(read(os.path.join(d, f"{i}.new.err")))
            if st != "same" or not co or co != cn:
                same = False
            o, to = check(d, i, "old")
            nw, tn = check(d, i, "new")
            refused += nw == "REFUSED"
            okd_o = o == "VERIFIED" and to <= limit
            okd_n = nw == "VERIFIED" and tn <= limit
            vo += okd_o
            vn += okd_n
            if okd_o and not okd_n:
                lost.append(i)
            if o == "VERIFIED" and nw == "VERIFIED":
                so += to
                sn += tn
            ta, tb = read(os.path.join(d, f"{i}.old.time")), read(os.path.join(d, f"{i}.new.time"))
            if kv(ta, "wall") and kv(tb, "wall"):
                wo += kv(ta, "wall")
                wn += kv(tb, "wall")
                rss.append(kv(tb, "rss_kb") / kv(ta, "rss_kb"))
            go = read(os.path.join(d, f"{i}.old.size")).strip()
            gn = read(os.path.join(d, f"{i}.new.size")).strip()
            fo = f"{o} {to:.0f} s" if to else o
            fn = f"{nw} {tn:.0f} s" if tn else nw
            ratio = f"{tn / to:.2f}" if to and tn and o == "VERIFIED" and nw == "VERIFIED" else "-"
            gbo = f"{int(go) / 1e9:.2f}" if go else "-"
            gbn = f"{int(gn) / 1e9:.2f}" if gn else "-"
            rr = f"{rss[-1]:.2f}" if kv(ta, "wall") and kv(tb, "wall") else "-"
            if MD:
                print(f"| {i} | {fo} | {fn} | {ratio} | {gbo} | {gbn} | {kv(ta, 'wall') or 0:.0f} | {kv(tb, 'wall') or 0:.0f} | {rr} |")
            else:
                print(f"{i}\t{st}\t{'same' if co == cn and co else 'DIFF'}\t{fo}\t{fn}\t{ratio}\t{gbo}\t{gbn}\t{rr}")
        med = statistics.median(rss) if rss else float("nan")
        print(f"verified within {limit:.0f} s: main {vo}, pool {vn}; refused {refused}; lost {lost}; identity {same}")
        if so:
            print(f"check sum where both verified: main {so:.0f} s, pool {sn:.0f} s, ratio {sn / so:.3f}")
        if wo:
            print(f"solve sum: main {wo:.0f} s, pool {wn:.0f} s, ratio {wn / wo:.3f}; median peak RSS ratio {med:.3f} over {len(rss)}")
        ok[name] = dict(n=n, vo=vo, vn=vn, lost=lost, same=same, refused=refused,
                        cr=(sn / so if so else None), sr=(wn / wo if wo else None), rss=med)
    print("\n== the rule")
    names = list(ok)
    print("1 identity:", all(ok[k]["same"] for k in names))
    print("2 no refusal:", all(ok[k]["refused"] == 0 for k in names))
    s = ok[names[0]]
    print("3 S gain:", s["vn"] - s["vo"], ">= 3:", s["vn"] - s["vo"] >= 3)
    for k in names[1:]:
        print(f"4 {k}: lost {ok[k]['lost']} check ratio {ok[k]['cr']}:",
              not ok[k]["lost"] and ok[k]["cr"] is not None and ok[k]["cr"] <= 1.0)
    for k in names:
        print(f"5 {k}: solve ratio {ok[k]['sr']} median RSS {ok[k]['rss']}:",
              ok[k]["sr"] is not None and ok[k]["sr"] <= 1.05 and ok[k]["rss"] <= 1.10)


if __name__ == "__main__":
    main()
