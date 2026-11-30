#!/usr/bin/env python3
"""D-0289: which variable names VeriPB 3.0.2 accepts, in the .opb and minted by `red` in the .pbp.

For each candidate name N: model `+1 N +1 other >= 1 ;`, proof `red +1 N2 +1 ~N >= 1 : N2 -> 1 ;`
then `rup +1 N2 +1 other >= 1 ;` where N2 is N with a suffix inside the same family, so that both
the .opb parser and the proof parser see the shape. Usage: charset.py OUTDIR [VERIPB]
"""

import os
import subprocess
import sys

NAMES = [
    "x_ge_5", "x_ge_m3", "x_bit_0",
    "i[x][ge5]", "i[x][ge-3]", "i[x][b0]", "i[x][sign]", "i[x][in1_3]", "i[x][in-3_-1]",
    "x[ge5]", "x[in1_3]", "p[3_x][b0]",
    "x.y", "x$1", "x-1", "x:1", "x@1", "x~1", "x#1", "x'1", "1x", "_x", "[x]", "x[ge5]]",
    "X_INTRODUCED_12_", "i[X_INTRODUCED_12_][ge5]",
]


def main():
    out = sys.argv[1]
    veripb = sys.argv[2] if len(sys.argv) > 2 else os.path.expanduser("~/.cargo/bin/veripb")
    os.makedirs(out, exist_ok=True)
    print("name\tin_opb\tminted_by_red\twording")
    for k, n in enumerate(NAMES):
        d = os.path.join(out, f"n{k}")
        os.makedirs(d, exist_ok=True)
        m = n + "z" if not n.endswith("]") else n[:-1] + "z]"
        with open(os.path.join(d, "m.opb"), "w") as f:
            f.write("* #variable= 2 #constraint= 1\n")
            f.write(f"+1 {n} +1 other >= 1 ;\n")
        with open(os.path.join(d, "p.pbp"), "w") as f:
            f.write("pseudo-Boolean proof version 3.0\nf 1 ;\n")
            f.write(f"red +1 {m} +1 ~{n} >= 1 : {m} -> 1 ;\n")
            f.write(f"rup +1 {m} +1 other >= 1 ;\n")
            f.write("output NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n")
        r = subprocess.run([veripb, os.path.join(d, "m.opb"), os.path.join(d, "p.pbp")],
                           capture_output=True, text=True, timeout=60)
        txt = r.stdout + r.stderr
        ok = r.returncode == 0
        where = "-"
        if not ok:
            where = "opb" if "m.opb" in txt else ("pbp" if "p.pbp" in txt else "?")
        first = ""
        for line in txt.splitlines():
            if "rror" in line or "xpected" in line:
                first = line.strip()[:90]
                break
        print(f"{n}\t{'yes' if ok or where == 'pbp' else 'NO'}\t{'yes' if ok else 'NO'}\t{first}")


if __name__ == "__main__":
    main()
