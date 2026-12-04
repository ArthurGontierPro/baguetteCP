#!/usr/bin/env python3
"""agent-cumul: the Challenge instances (all 16 editions) outside the held-out set whose model may reach
baguette_cumulative: the model file, or a .mzn of its directory it includes, names cumulative, disjunctive
or diffn (the three globals mznlib routes to it). Prints id, family (the list's problem column), model.
    candidates.py HELDOUT_IDS > candidates.tsv"""
import glob, os, re, sys
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../challenge")
CORPUS = "/scratch/arthur/mznc"
held = set(l.strip() for l in open(sys.argv[1]) if l.strip())
pat = re.compile(r"\b(cumulative|disjunctive|disjunctive_strict|diffn|diffn_nonstrict)\s*\(")
cache = {}


def mentions(model):
    if model in cache:
        return cache[model]
    p = os.path.join(CORPUS, model)
    texts = []
    try:
        texts.append(open(p, errors="replace").read())
    except OSError:
        cache[model] = None
        return None
    d = os.path.dirname(p)
    for inc in re.findall(r'include\s+"([^"]+)"', texts[0]):
        q = os.path.join(d, inc)
        if os.path.exists(q):
            texts.append(open(q, errors="replace").read())
    hit = any(pat.search(re.sub(r"%[^\n]*", "", t)) for t in texts)
    cache[model] = hit
    return hit


n = 0
for f in sorted(glob.glob(ROOT + "/20*.lst")):
    for l in open(f):
        if l.startswith("#") or not l.strip():
            continue
        c = l.rstrip("\n").split("\t")
        i, model, prob = c[0], c[1], c[4]
        n += 1
        if i in held:
            continue
        if mentions(model):
            print("%s\t%s\t%s" % (i, prob, model))
print("# %d instances listed" % n, file=sys.stderr)
