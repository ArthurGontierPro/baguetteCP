#!/usr/bin/env python3
# D-0361 (agent-pbsearch): before the divergence, rows that are clauses read as clauses (one literal per variable and side) against the clause loop's clause, and the bump sets as variables. pbsearch_cmpnorm.py PREFIX... (PREFIX.L.err, PREFIX.K.err)
import re,sys
def rd(p):
    d={}
    for l in open(p):
        if l.startswith('lt '): d[int(l.split()[1])]=l
    return d
def parse(lit):
    neg=lit.startswith('~'); s=lit[1:] if neg else lit
    m=re.match(r'(.*)__ge_(m?\d+)$',s)
    if not m: return (s,neg,None)
    k=int(m.group(2).replace('m','-')); return (m.group(1),neg,k)
def norm(lits):
    best={}
    other=set()
    for l in lits:
        v,neg,k=parse(l)
        if k is None: other.add(l); continue
        key=(v,neg)
        if key not in best: best[key]=k
        else: best[key]= max(best[key],k) if neg else min(best[key],k)
    return frozenset(list(best.items())+[(o,None) for o in other])
def vars_(lits): return frozenset(parse(l)[0] for l in lits)
for inst in sys.argv[1:]:
    L=rd(inst+'.L.err'); K=rd(inst+'.K.err')
    eq=neq=rich=bumpeq=bumpneq=0; ex=None
    for n in sorted(K):
        if n not in L: break
        a=L[n]; b=K[n]
        if a.split()[2:4]!=b.split()[2:4]: break
        m=re.search(r' row j=(\d+) t=\S+ lbd=\S+ \[(.*?) >= (\d+)\] bump \[(.*)\]',b)
        if not m: continue
        la=re.search(r' j=\S+ t=\S+ lbd=\S+ \[(.*?)\](?: pbjump=\d+)? bump \[(.*)\]',a)
        clits=la.group(1).split(); cb=la.group(2).split()
        deg=int(m.group(3)); toks=m.group(2).split(); cs=[int(x) for x in toks[0::2]]; ls=toks[1::2]
        if vars_(m.group(4).split())==vars_(cb): bumpeq+=1
        else: bumpneq+=1
        if not all(c>=deg for c in cs): rich+=1; continue
        if norm(ls)==norm(clits): eq+=1
        else:
            neq+=1
            if ex is None: ex=(n,sorted(norm(ls)-norm(clits))[:4],sorted(norm(clits)-norm(ls))[:4])
    print(inst[5:40],"| clause rows = L's clause (as clauses):",eq,"differ:",neq,"richer rows:",rich,"| bump variable set equal:",bumpeq,"differ:",bumpneq, ex)
