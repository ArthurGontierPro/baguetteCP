def perf(p):
    v = {}
    for l in open(p):
        f = l.strip().split(",")
        if len(f) > 2 and f[0].replace(".", "").isdigit():
            v[f[2].split(":")[0]] = float(f[0])
    return v
def stats(p):
    s = open(p).read()
    c = int(re.search(r"^stats: conflicts\s+(\d+)", s, re.M).group(1))
    n = int(re.search(r"^stats: nodes\s+(\d+)", s, re.M).group(1))
    return c, n
def load(d, inst, arm, m):
    o = f"{d}/{inst}.{arm}.{m}.stat"
    if not os.path.exists(o + ".done"):
        return None
    p = perf(o + ".perf"); c, n = stats(o + ".err")
    t = open(o + ".time").read().split()
    return dict(ins=p["instructions"], cyc=p["cycles"], conf=c, nodes=n, rss=int(t[2]), wall=float(t[1]))
