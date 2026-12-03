#!/usr/bin/env python3
"""M11-complexity-T22 (D-0311). What veripb's OWN elaboration says a proof needed.

`veripb -e OUT.elab.pbp F.opb P.pbp` rewrites P with every `rup` followed by the ids its unit
propagation used (its hints), in numeric ids. Read beside the original P (same lines, in order),
this script measures and rewrites:

    elab_trim.py P.pbp P.elab.pbp OUTPREFIX

  * per `rup`: the number of hints, how many are model rows (ids <= f) and how many derived lines;
  * the derived `rup` lines NO later line ever cites (no hint, no pol operand, no ia hint) although
    they were deleted before the end of the proof: lines the checker did not need;
  * OUTPREFIX.cone.pbp: the elaborated proof with each such line replaced by a trivial line
    (`rup >= 0 : ~`), ids unchanged: what the checker costs when only needed lines are written,
    WITH hints;
  * OUTPREFIX.cone_nohint.pbp: the same with the hints removed from the lines that stay: only
    needed lines, no hints;
  * OUTPREFIX.stats: the counts.

The ids of the elaboration are implicit (a rup, pol, ia or soli takes one id, a red two, its
constraint being the second). That rule is CHECKED here against the original proof: at every
`del id @cK ...` of P the elaborated `deld` must name the ids this script computed for those
labels, or the script stops. A proof whose elaboration numbers differently is not analysed.
"""
import sys


def main():
    orig, elab, out = sys.argv[1], sys.argv[2], sys.argv[3]
    # ---- pass 1: ids, citations, deletions
    lab2id = {}  # original label number -> elaborated id (only for derived lines)
    kind = {}  # elaborated id -> 'r' rup, 'o' other
    cited = set()
    deleted = set()
    n_rup = hints = hints_core = 0
    fo = open(orig, "rb")
    fe = open(elab, "rb")
    nf = None
    cur = 0

    def next_orig():
        while True:
            l = fo.readline()
            if not l:
                return None
            if l.startswith(b"%"):
                continue
            return l

    for le in fe:
        t = le.split(None, 1)
        if not t:
            continue
        k = t[0]
        if k == b"qed;" or k == b"qed":
            continue
        lo = next_orig()
        if lo is None:
            break
        if k == b"f":
            nf = int(t[1].strip().rstrip(b";"))
            cur = nf
            continue
        if k in (b"pseudo-Boolean", b"output", b"conclusion", b"end", b"sol"):
            continue
        ow = lo.split(None, 2)
        if k == b"deld":
            ids = [int(x) for x in t[1].replace(b";", b" ").split()]
            deleted.update(ids)
            if ow[1] == b"id":
                labs = [int(x[2:]) for x in lo.split()[2:] if x.startswith(b"@c")]
                want = sorted(lab2id[x] for x in labs if x in lab2id)
                if want != sorted(ids):
                    sys.exit("id rule broken at original line %r: computed %r, elaborated %r" % (lo[:80], want[:5], ids[:5]))
            continue
        # a line that derives a constraint
        if k == b"red":
            cur += 2
        else:
            cur += 1
        if ow[0].startswith(b"@c"):
            lab2id[int(ow[0][2:])] = cur
        if k == b"rup":
            kind[cur] = "r"
            n_rup += 1
            body = t[1]
            j = body.rfind(b":")
            if j >= 0:
                for h in body[j + 1 :].replace(b";", b" ").split():
                    if h != b"~":
                        i = int(h)
                        hints += 1
                        if i <= nf:
                            hints_core += 1
                        else:
                            cited.add(i)
        elif k == b"pol":
            toks = t[1].replace(b";", b" ").split()
            for n, x in enumerate(toks):
                if x.isdigit():
                    nxt = toks[n + 1] if n + 1 < len(toks) else b""
                    if nxt not in (b"*", b"d"):
                        i = int(x)
                        if i > nf:
                            cited.add(i)
        elif k == b"ia":
            j = t[1].rfind(b":")
            if j >= 0:
                for h in t[1][j + 1 :].replace(b";", b" ").split():
                    if h.isdigit() and int(h) > nf:
                        cited.add(int(h))
    fe.close()
    fo.close()
    useless = set(i for i, kk in kind.items() if kk == "r" and i in deleted and i not in cited)
    alive = sum(1 for i, kk in kind.items() if kk == "r" and i not in deleted)
    # ---- pass 2: rewrite
    fe = open(elab, "rb")
    c1 = open(out + ".cone.pbp", "wb")
    c2 = open(out + ".cone_nohint.pbp", "wb")
    cur = nf
    for le in fe:
        t = le.split(None, 1)
        k = t[0] if t else b""
        if k in (b"f", b"pseudo-Boolean", b"output", b"conclusion", b"end", b"sol", b"deld", b"qed;", b"qed"):
            c1.write(le)
            c2.write(le)
            continue
        cur += 2 if k == b"red" else 1
        if k == b"rup":
            if cur in useless:
                c1.write(b"rup >= 0 : ~;\n")
                c2.write(b"rup >= 0 : ~;\n")
            else:
                c1.write(le)
                j = le.rfind(b":")
                c2.write(le[:j].rstrip() + b" ;\n" if j >= 0 else le)
        else:
            c1.write(le)
            c2.write(le)
    c1.close()
    c2.close()
    with open(out + ".stats", "w") as s:
        s.write("model_rows %d\nrup %d\nhints_per_rup %.1f\nhints_core_pct %.1f\n" % (nf, n_rup, hints / max(1, n_rup), 100.0 * hints_core / max(1, hints)))
        s.write("rup_deleted_uncited %d\nrup_deleted_uncited_pct %.1f\nrup_alive_at_end %d\n" % (len(useless), 100.0 * len(useless) / max(1, n_rup), alive))
    print(open(out + ".stats").read(), end="")


main()
