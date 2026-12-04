#!/usr/bin/env python3
"""M21-memory-T5 (D-0326): the two instance lists of the runtime-parameter sweep.

    select.py SERIES5_RUN_A HEAP_AFTER_C.tsv TUNING_SET.lst TUNING_FZN_DIR OUT_DIR

memory.lst (about 60): every run of the proof arm of the series D-0310 (SERIES5_RUN_A, the directory with one
subdirectory per edition) that the heap budget stopped (`heap budget is exhausted` in its log), every run of
D-0308's rerun of the arm without proof (`after_C.tsv`) that still stopped early (STOP-heap, STOP-resident), then
the largest peak resident sets of the proof arm (its `.rss` files) until 60.

ordinary.lst (60): instances of the tuning set (bench/tuning/set.lst) whose flattened file is in TUNING_FZN_DIR,
not in memory.lst, in md5 order of the id, the first 60. So the cost of a setting is seen where memory is not the
issue.

Each line: id<TAB>reason<TAB>series status<TAB>series wall s<TAB>series peak RSS MB."""
import glob, hashlib, os, sys

run_a, after_c, tuning, tfzn, out = sys.argv[1:6]
N_MEM, N_ORD = 60, 60

rows = {}
for f in glob.glob(os.path.join(run_a, "20*", "results.tsv")):
    for line in open(f, errors="replace"):
        c = line.rstrip("\n").split("\t")
        if len(c) >= 4 and not line.startswith("DONE-"):
            rows[c[0]] = c


def rss_mb(i):
    y = i.split("_", 1)[0]
    p = os.path.join(run_a, y, "log", i + ".baguette.rss")
    try:
        return int(open(p).read().strip().split("=")[1]) // 1024
    except (OSError, ValueError, IndexError):
        return -1


def heap_stop(i):
    y = i.split("_", 1)[0]
    p = os.path.join(run_a, y, "log", i + ".baguette.err")
    try:
        return "heap budget is exhausted" in open(p, errors="replace").read()
    except OSError:
        return False


def info(i):
    c = rows.get(i, [i, "-", "-", "-"])
    return "%s\t%s\t%d" % (c[2], c[3], rss_mb(i))


mem = []
for i in sorted(rows):
    if heap_stop(i):
        mem.append((i, "A-heap-stop"))
seen = {i for i, _ in mem}
for line in open(after_c):
    c = line.rstrip("\n").split("\t")
    if c[0] != "id" and len(c) > 7 and c[7].startswith("STOP") and c[0] not in seen:
        mem.append((c[0], "C-" + c[7]))
        seen.add(c[0])
big = sorted(
    (i for i in rows if i not in seen and rows[i][2] != "FLATTEN-FAIL"), key=lambda i: -rss_mb(i)
)
for i in big:
    if len(mem) >= N_MEM:
        break
    mem.append((i, "A-peak-rss"))
    seen.add(i)

ids = [l.split("\t")[0] for l in open(tuning) if l.strip() and not l.startswith("#")]
ids = [i for i in ids if i not in seen and os.path.exists(os.path.join(tfzn, i + ".baguette.fzn"))]
ids.sort(key=lambda i: hashlib.md5(i.encode()).hexdigest())
ordi = [(i, "tuning") for i in ids[:N_ORD]]

os.makedirs(out, exist_ok=True)
for name, lst in (("memory.lst", mem), ("ordinary.lst", ordi)):
    with open(os.path.join(out, name), "w") as f:
        f.write("# id\treason\tD-0310 status\twall s\tpeak RSS MB (D-0310, proof arm)\n")
        for i, r in lst:
            f.write("%s\t%s\t%s\n" % (i, r, info(i)))
    print(name, len(lst))
