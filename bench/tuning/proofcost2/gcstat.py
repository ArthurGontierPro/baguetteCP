#!/usr/bin/env python3
# agent-proofcost2 (D-0391). gcstat.py DIR BUDGET: per instance, the runtime's counters at exit (OCAMLRUNPARAM=v=0x400 in
# PREFIX.err) of the proof run over the run without proof: allocated words, promoted words, minor and major
# collections, top heap words; then the proof run's absolute numbers.
import sys, os
d, budget = sys.argv[1], sys.argv[2]
K = ['allocated_words', 'promoted_words', 'minor_collections', 'major_collections', 'top_heap_words']
def load(f):
    r = {}
    if not os.path.exists(f): return r
    for l in open(f, errors='replace'):
        p = l.strip().split(': ')
        if len(p) == 2 and p[0] in K:
            try: r[p[0]] = float(p[1])
            except ValueError: pass
    return r
print('id\talloc_ratio\tpromoted_ratio\tminor_ratio\tmajor_ratio\ttopheap_ratio\talloc_p_Gw\tpromoted_p_Gw\tmajor_p\ttopheap_p_GB')
for l in open(budget):
    id = l.split('\t')[0]
    P, N = load(f'{d}/{id}.proof.err'), load(f'{d}/{id}.noproof.err')
    def rt(k): return f'{P[k]/N[k]:.2f}' if k in P and k in N and N[k] > 0 else '-'
    print('\t'.join([id] + [rt(k) for k in K] + [f"{P.get('allocated_words',0)/1e9:.2f}", f"{P.get('promoted_words',0)/1e9:.2f}", f"{P.get('major_collections',0):.0f}", f"{P.get('top_heap_words',0)*8/1e9:.2f}"]))
