#!/usr/bin/env python3
"""D-0383: the keyed visits by how their key answers (kxdiag build), a conflict.  kc_diag.py DIR"""
import os, re, sys
d = sys.argv[1]
rows = []
for f in sorted(os.listdir(d)):
    if not f.endswith(".diag.err"): continue
    s = open(os.path.join(d, f)).read()
    m = re.search(r"diag: keycopy (.*)", s)
    c = re.search(r"^stats: conflicts\s+(\d+)", s, re.M)
    if not m or not c: continue
    kv = dict(x.split("=") for x in m.group(1).split()); kv = {k: int(v) for k, v in kv.items()}
    conf = max(1, int(c.group(1)))
    inst, arm = f.split(".K.")[0] if ".K." in f else f.split(".T1.")[0], ("K" if ".K." in f else "T1")
    uf, up = kv["unit_fail"], kv["unit_pass"]
    rf = kv["row_fail_own"] + kv["row_fail_other"]; rp = kv["row_pass_otherempty"] + kv["row_pass_othernonempty"]
    suf, sup, srf, srp = kv["seed_unit_fail"], kv["seed_unit_pass"], kv["seed_row_fail"], kv["seed_row_pass"]
    tot = uf + up + rf + rp + suf + sup + srf + srp
    passed = up + rp + sup + srp
    rows.append((inst, arm, tot / conf, passed / max(1, tot), (up + sup) / max(1, tot), (rp + srp) / max(1, tot),
                 kv["row_fail_other"] / max(1, tot), kv["row_pass_othernonempty"] / max(1, tot), (suf+sup+srf+srp)/max(1,tot)))
print("| instance | arm | asks of keys a conflict | answered by the key (declined) | of which unit | of which row cells | row: yes by the other side | row: declined, other side non-empty | from the seed |")
for r in rows:
    print("| %s | %s | %.0f | %.3f | %.3f | %.3f | %.3f | %.3f | %.3f |" % ((r[0][:40], r[1]) + r[2:]))
