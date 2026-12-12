#!/usr/bin/env python3
"""D-0362 (agent-cumrow): one line per run of a cumrow_job.sh directory (its out/), for D-0362's tables.

  cumrow_table.py OUTDIR [PREFIX]

Prints: name, wall time, complete answer (1 = a solution of a satisfaction model, the optimum proved or
UNSAT; for an optimisation the last objective in brackets), conflicts, ms per conflict, the proof's verdict
(V verified, R rejected, - not checked), the last objective printed (`-` for a satisfaction model) and, for the BAGUETTE_DIAG runs (`.d`), the cumulative rows handed, the
rows richer than a clause the analysis learned, the capped rows (BAGUETTE_PB_PROPAGATE_MAX), the analyses given
up as too long (BAGUETTE_PB_MAX_TERMS), and the levels a jump skipped per conflict.
"""
import os, re, sys

out, prefix = sys.argv[1], (sys.argv[2] if len(sys.argv) > 2 else "")
def rd(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""
for f in sorted(os.listdir(out)):
    if not f.endswith(".done") or not f.startswith(prefix):
        continue
    n = f[:-5]; b = os.path.join(out, n)
    t = rd(b + ".time").split(); wall = float(t[1]) if len(t) > 1 else float("nan")
    so = rd(b + ".stdout"); se = rd(b + ".stderr")
    complete = "1" if re.search(r"^(==========|=====UNSATISFIABLE=====)$", so, re.M) else "0"
    objs = re.findall(r"^objective = (-?\d+);", so, re.M)
    if complete == "0" and not objs and "----------" in so:
        complete = "1"  # a satisfaction model (no objective printed): a solution is the answer
    m = re.search(r"cdcl-stats: .*?conflicts=(\d+).*?skipped=(\d+) far=(\d+) jump_max=(\d+)", se)
    conf = int(m.group(1)) if m else 0
    sk = f"{int(m.group(2))/conf:.2f}" if m and conf else "-"
    v = rd(b + ".veripb"); verdict = "-" if not v else ("R" if re.search("Checking error|Verification error", v) else ("V" if "exit 0" in v else "?"))
    extra = ""
    if n.endswith(".d"):
        cr = re.search(r"diag: cumulative-rows asked=(\d+) handed=(\d+)", se)
        pr = re.search(r"pb-rows: learned=(\d+) richer=(\d+)", se)
        cap = re.search(r"pb-capped: (\d+)", se)
        tl = re.search(r"too_long:(\d+)", se)
        extra = (f" cumrows={cr.group(2) if cr else 0} learned={pr.group(1) if pr else 0}"
                 f" richer={pr.group(2) if pr else 0} capped={cap.group(1) if cap else 0}"
                 f" toolong={tl.group(1) if tl else 0}")
    sols = so.count("----------")
    obj = objs[-1] if objs else "-"
    print(f"{n} wall={wall:.1f} complete={complete} obj={obj} sols={sols} conflicts={conf} "
          f"ms/conf={(1000*wall/conf if conf else 0):.2f} skip/conf={sk} proof={verdict}{extra}")
