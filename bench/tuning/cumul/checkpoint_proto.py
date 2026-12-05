#!/usr/bin/env python3
"""M25-gap-T3 stage 3 (D-0327), agent-cumul2: the executable specification of the start-checkpoint model.

    checkpoint_proto.py OUT_DIR [--seed N] [--tasks N] [--mutate]

Draws a small cumulative instance (constant durations, resources, capacity; starts over small declared ranges) and
writes, in OUT_DIR:

  model.opb   the order encoding of each start (ladder clauses only), the reified pair comparisons
              before_ij <- (s_i <= s_j), after_ij <- (s_i + d_i >= s_j + 1), act_ij <- before_ij /\\ after_ij (the
              halves the argument needs), and one checkpoint row per task, r_j + sum_i r_i act_ij <= cap. NO row
              indexed by time.
  proof.pbp   for every time point t where cumulative.ml (D-0096) posts a capacity row, that row DERIVED by the
              chain of D-0327 section 4 (starts_at and F_t by `red` pairs, the case of each task that may start at
              t, the no-start line from the row of t - 1, the finish), each ended by an `ia` of the row cumulative.ml
              posts (`>=` form over order literals, ends clipped and folded; timerows.txt lists them, and model.fzn
              is the same instance for baguette, whose .opb holds the same rows).
  model.fzn, timerows.txt  for that comparison.
  check.txt   a brute-force check that the model and the time-indexed rows have the same solutions (projected on
              the starts).

--mutate cites, in the case of the first task that may start at the first derived point, the checkpoint row of
ANOTHER task; veripb must refuse the proof.

Each row is a dict literal -> coefficient over positive and negated literals plus a degree, in `>=` form; a literal is
"name" or "~name". A literal that is a constant (s_ge_k with k <= lo is true, with k > hi false) is folded into the
degree, as cumulative.ml folds the clipped ends.
"""
import itertools, os, random, sys

args = sys.argv[1:]
out = args[0]
seed = int(args[args.index("--seed") + 1]) if "--seed" in args else 1
ntasks = int(args[args.index("--tasks") + 1]) if "--tasks" in args else 3
mutate = "--mutate" in args
rnd = random.Random(seed)

# -------------------------------------------------------------------- the instance
tasks = []
for i in range(ntasks):
    lo = rnd.randint(0, 3)
    hi = lo + rnd.randint(1, 4)
    tasks.append(dict(name="s%d" % (i + 1), lo=lo, hi=hi, d=rnd.randint(1, 3), r=rnd.randint(1, 3)))
cap = max(t["r"] for t in tasks) + rnd.randint(0, 2)


def ge(i, k):
    """The order literal s_i >= k: True, False, or its name."""
    t = tasks[i]
    if k <= t["lo"]:
        return True
    if k > t["hi"]:
        return False
    return "%s_ge_%d" % (t["name"], k)


def neg(l):
    return l[1:] if l.startswith("~") else "~" + l


class Row:
    def __init__(self):
        self.c = {}
        self.deg = 0

    def add(self, coef, lit):
        """Add coef * lit, lit a name, a negated name, or a Python bool constant."""
        if lit is True:
            self.deg -= coef
            return self
        if lit is False:
            return self
        n = neg(lit)
        if n in self.c:  # coef*lit + c*~lit = min + |diff| ...
            c2 = self.c.pop(n)
            m = min(coef, c2)
            self.deg -= m
            coef -= m
            c2 -= m
            if c2:
                self.c[n] = c2
            if not coef:
                return self
        self.c[lit] = self.c.get(lit, 0) + coef
        return self

    def text(self):
        terms = " ".join("+%d %s" % (v, l) for l, v in sorted(self.c.items(), key=lambda x: x[0].lstrip("~")))
        return "%s >= %d" % (terms, self.deg)


def neglit(l):
    if l is True:
        return False
    if l is False:
        return True
    return neg(l)


def window(i):
    t = tasks[i]
    return t["lo"], t["hi"] + t["d"] - 1


# --------------------------------------------------------------------- the .opb
opb, ids = [], {}


def post(key, row):
    opb.append((key, row))
    ids[key] = "@%s" % key


for i, t in enumerate(tasks):
    for k in range(t["lo"] + 1, t["hi"]):
        r = Row().add(1, neglit(ge(i, k + 1))).add(1, ge(i, k))
        r.deg += 1
        post("lad_%d_%d" % (i, k), r)

pairs = []
for j in range(ntasks):
    for i in range(ntasks):
        if i == j:
            continue
        a, b = window(i)
        if b < tasks[j]["lo"] or a > tasks[j]["hi"]:
            continue  # i can never be running when j starts
        pairs.append((i, j))
        ti, tj = tasks[i], tasks[j]
        # ~before_ij -> s_i - s_j >= 1 :  sum s_i_ge - sum s_j_ge + M * before >= 1 + lo_j - lo_i
        r = Row()
        for k in range(ti["lo"] + 1, ti["hi"] + 1):
            r.add(1, ge(i, k))
        for k in range(tj["lo"] + 1, tj["hi"] + 1):
            r.add(1, neglit(ge(j, k)))
            r.deg += 1  # -x = ~x - 1
        r.deg += 1 + tj["lo"] - ti["lo"]
        if r.deg > 0:  # otherwise the comparison cannot fail and the row is trivial
            post("bef_%d_%d" % (i, j), r.add(r.deg, "bef_%d_%d" % (i, j)))
        # ~after_ij -> s_j - s_i >= d_i :  sum s_j_ge - sum s_i_ge + M * after >= d_i + lo_i - lo_j
        r = Row()
        for k in range(tj["lo"] + 1, tj["hi"] + 1):
            r.add(1, ge(j, k))
        for k in range(ti["lo"] + 1, ti["hi"] + 1):
            r.add(1, neglit(ge(i, k)))
            r.deg += 1
        r.deg += ti["d"] + ti["lo"] - tj["lo"]
        if r.deg > 0:  # otherwise the comparison cannot fail and the row is trivial
            post("aft_%d_%d" % (i, j), r.add(r.deg, "aft_%d_%d" % (i, j)))
        # before_ij /\ after_ij -> act_ij
        r = Row().add(1, "act_%d_%d" % (i, j)).add(1, "~bef_%d_%d" % (i, j)).add(1, "~aft_%d_%d" % (i, j))
        r.deg = 1
        post("act_%d_%d" % (i, j), r)
for j in range(ntasks):
    # r_j + sum r_i act_ij <= cap  :  sum r_i ~act_ij >= sum r_i + r_j - cap
    r = Row()
    s = 0
    for (i, jj) in pairs:
        if jj == j:
            r.add(tasks[i]["r"], "~act_%d_%d" % (i, j))
            s += tasks[i]["r"]
    r.deg += s + tasks[j]["r"] - cap
    post("cp_%d" % j, r)



# ------------------------------------------------- the time rows as cumulative.ml writes them
def candidates(t):
    return [i for i in range(ntasks) if window(i)[0] <= t <= window(i)[1]]


def time_row(t):
    """sum_i r_i I_i(t) <= cap in >= form: sum r_i (~s_ge_a + s_ge_(t+1)) >= sum r_i - cap."""
    r = Row()
    tot = 0
    for i in candidates(t):
        ri = tasks[i]["r"]
        r.add(ri, neglit(ge(i, t - tasks[i]["d"] + 1)))
        r.add(ri, ge(i, t + 1))
        tot += ri
    r.deg += tot - cap
    return r


def neg_row(row):
    """not (sum c l >= deg)  ==  sum c ~l >= sum c - deg + 1."""
    r = Row()
    for l, v in row.c.items():
        r.add(v, neg(l))
    r.deg += sum(row.c.values()) - row.deg + 1
    return r


horizon_lo = min(window(i)[0] for i in range(ntasks))
horizon_hi = max(window(i)[1] for i in range(ntasks))
posted = [t for t in range(horizon_lo, horizon_hi + 1) if sum(tasks[i]["r"] for i in candidates(t)) > cap]

# ----------------------------------------------------------------------- the proof
pbp = ["pseudo-Boolean proof version 3.0", "f %d ;" % len(opb)]
n = [0]


def line(body):
    n[0] += 1
    lab = "@p%d" % n[0]
    pbp.append("%s %s ;" % (lab, body))
    return lab


derived = {}
mutated = [False]


def derive(t):
    """The row of t from the row of t - 1 (derived first, or trivial) and the checkpoints."""
    target = time_row(t)
    prev = derived.get(t - 1)
    if prev is None:
        pr = time_row(t - 1)
        prev = line("rup " + pr.text()) if pr.deg <= 0 else derive(t - 1)
    if target.deg <= 0:
        lab = line("rup " + target.text())
        derived[t] = lab
        return lab
    F = "F_%d" % t
    fwd = Row()
    for l, v in target.c.items():
        fwd.add(v, l)
    fwd.deg = target.deg
    fwd.add(max(target.deg, 1), "~" + F)
    lf = line("red %s : %s -> 0" % (fwd.text(), F))
    rev = neg_row(target)
    rev.add(max(rev.deg, 1), F)  # a row the instance violates at the root has a trivial negation
    lr = line("red %s : %s -> 1" % (rev.text(), F))
    starters = [j for j in range(ntasks) if tasks[j]["lo"] <= t <= tasks[j]["hi"]]
    st, st_rev = {}, {}
    for j in starters:
        x = "st_%d_%d" % (j, t)
        a, b = ge(j, t), neglit(ge(j, t + 1))
        f = Row().add(2, "~" + x).add(1, a).add(1, b)
        f.deg += 2
        line("red %s : %s -> 0" % (f.text(), x))
        rv = Row().add(1, x).add(1, neglit(a)).add(1, neglit(b))
        rv.deg += 1
        st_rev[j] = line("red %s : %s -> 1" % (rv.text(), x))
        st[j] = x
    # the case of each j: ~st_j \/ F_t
    cases = []
    for j in starters:
        cp_j = j
        if mutate and not mutated[0]:
            cp_j = (j + 1) % ntasks
            mutated[0] = True
        expr = [lr]
        for i in candidates(t):
            if i == j:
                continue
            if (i, cp_j) not in pairs:
                continue
            ri = tasks[i]["r"]
            # the pin: ~st_j \/ ~s_i_ge_a \/ s_i_ge_(t+1) \/ act_ij, by unit propagation
            pin = Row().add(1, "~" + st[j]).add(1, neglit(ge(i, t - tasks[i]["d"] + 1))).add(1, ge(i, t + 1)).add(1, "act_%d_%d" % (i, cp_j))
            pin.deg += 1
            pl = line("rup " + pin.text())
            expr.append("%s %d * +" % (pl, ri))
        expr.append("%s +" % ids["cp_%d" % cp_j])
        keep = {F, st[j], "~" + F, "~" + st[j]}
        lits = set()
        for i in candidates(t):
            for l in (ge(i, t - tasks[i]["d"] + 1), ge(i, t + 1)):
                if isinstance(l, str):
                    lits.add(l)
        for (i, jj) in pairs:
            if jj == cp_j:
                lits.add("act_%d_%d" % (i, cp_j))
        w = " ".join("%s w" % l for l in sorted(lits) if l not in keep)
        p = line("pol %s %s s" % (" ".join(expr), w))
        cl = Row().add(1, "~" + st[j]).add(1, F)
        cl.deg = 1
        cases.append(line("ia %s : %s" % (cl.text(), p)))
    # the no-start line: F_t \/ some st_j, from the row of t - 1
    expr = [lr, "%s +" % prev]
    lits = {F}
    for i in candidates(t) + [i for i in candidates(t - 1) if i not in candidates(t)]:
        ri = tasks[i]["r"]
        at = t - tasks[i]["d"] + 1
        # ladder s_i_ge_at -> s_i_ge_(at-1), when both are variables
        if isinstance(ge(i, at), str) and isinstance(ge(i, at - 1), str):
            expr.append("%s %d * +" % (ids["lad_%d_%d" % (i, at - 1)], ri))
        if i in st_rev:
            expr.append("%s %d * +" % (st_rev[i], ri))
        for l in (ge(i, at), ge(i, at - 1), ge(i, t), ge(i, t + 1)):
            if isinstance(l, str):
                lits.add(l)
    w = " ".join("%s w" % l for l in sorted(lits) if l != F)
    p = line("pol %s %s s" % (" ".join(expr), w))
    ns = Row().add(1, F)
    for j in starters:
        ns.add(1, st[j])
    ns.deg = 1
    nsl = line("ia %s : %s" % (ns.text(), p))
    fl = line("rup +1 %s >= 1" % F)
    p = line("pol %s %s %d * +" % (lf, fl, max(target.deg, 1)))
    lab = line("ia %s : %s" % (target.text(), p))
    derived[t] = lab
    return lab


for t in posted:
    if t not in derived:
        derive(t)
pbp += ["output NONE ;", "conclusion NONE ;", "end pseudo-Boolean proof ;"]

# ------------------------------------------------------ brute force: the same solutions
def feasible_time(starts):
    for t in range(horizon_lo, horizon_hi + 1):
        if sum(tasks[i]["r"] for i in range(ntasks) if starts[i] <= t < starts[i] + tasks[i]["d"]) > cap:
            return False
    return True


def feasible_checkpoint(starts):
    # the halves force act_ij exactly when i runs at s_j; act may be 0 otherwise, so the least act is the forced one
    for j in range(ntasks):
        load = tasks[j]["r"] + sum(tasks[i]["r"] for (i, jj) in pairs if jj == j
                                   and starts[i] <= starts[j] < starts[i] + tasks[i]["d"])
        if load > cap:
            return False
    return True


bad = sols = 0
for starts in itertools.product(*[range(t["lo"], t["hi"] + 1) for t in tasks]):
    bad += feasible_time(starts) != feasible_checkpoint(starts)
    sols += feasible_time(starts)

os.makedirs(out, exist_ok=True)
nvars = set()
for _, row in opb:
    for l in row.c:
        nvars.add(l.lstrip("~"))
with open(os.path.join(out, "model.opb"), "w") as f:
    f.write("* #variable= %d #constraint= %d\n" % (len(nvars), len(opb)))
    f.write("* D-0327 checkpoint prototype, seed %d, cap %d, tasks %s\n" % (
        seed, cap, " ".join("%s:[%d,%d]d%dr%d" % (t["name"], t["lo"], t["hi"], t["d"], t["r"]) for t in tasks)))
    for key, row in opb:
        f.write("@%s %s ;\n" % (key, row.text()))
with open(os.path.join(out, "proof.pbp"), "w") as f:
    f.write("\n".join(pbp) + "\n")
with open(os.path.join(out, "model.fzn"), "w") as f:
    # the same instance for baguette, whose .opb rows the time rows above are compared with
    for t in tasks:
        f.write("var %d..%d: %s :: output_var;\n" % (t["lo"], t["hi"], t["name"]))
    f.write("constraint baguette_cumulative([%s],[%s],[%s],%d);\nsolve satisfy;\n" % (
        ",".join(t["name"] for t in tasks), ",".join(str(t["d"]) for t in tasks),
        ",".join(str(t["r"]) for t in tasks), cap))
with open(os.path.join(out, "timerows.txt"), "w") as f:
    for t in posted:
        f.write(time_row(t).text() + "\n")
with open(os.path.join(out, "check.txt"), "w") as f:
    f.write("time rows %d (at %s), derived points %d, proof lines %d, model rows %d, solutions %d, solutions that differ %d\n" % (
        len(posted), posted, len(derived), n[0], len(opb), sols, bad))
print(open(os.path.join(out, "check.txt")).read().strip())
