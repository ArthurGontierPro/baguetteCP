#!/usr/bin/env python3
# D-0361 (agent-pbsearch): the first conflict where two BAGUETTE_LEARN_TRACE=1 runs part company (level or newest decision), and the first whose learned constraint differs. pbsearch_ltcmp.py A.err B.err
import sys,re
def rd(p):
    out=[]
    for l in open(p):
        if not l.startswith('lt '): continue
        m=re.match(r'lt (\d+) d=(\d+) (?:dec=(\S+) )?(\S+) j=(\d+) t=(\d+)(?: lbd=(\d+))? \[(.*?)\](?: pbjump=\d+)?(?: bump \[(.*)\])?',l)
        if not m: out.append(None); continue
        n,d,dec,kind,j,t,lbd,lits,bump=m.groups()
        out.append(dict(n=int(n),d=d,dec=dec,kind=kind,j=j,t=t,lbd=lbd,lits=lits,bump=bump))
    return out
a,b=rd(sys.argv[1]),rd(sys.argv[2])
first_state=None; first_learn=None; nrow=0
for x,y in zip(a,b):
    if x is None or y is None: continue
    if (x['d'],x['dec'])!=(y['d'],y['dec']) and first_state is None: first_state=(x['n'])
    if first_state: break
    if y['kind']=='row': nrow+=1
    if (x['lits']!=y['lits'] or x['j']!=y['j'] or x['t']!=y['t'] or x['lbd']!=y['lbd']) and first_learn is None: first_learn=x['n']
print("first learned difference at conflict",first_learn,"; first state (level/decision) difference at conflict",first_state,"; rows learned before:",nrow)
# print the lines around first_state
for x,y in zip(a,b):
    if x and y and first_state and first_state-6 <= x['n'] <= first_state:
        print("L %d d=%s dec=%s %s j=%s t=%s lbd=%s |lits|=%d |bump|=%d"%(x['n'],x['d'],x['dec'],x['kind'],x['j'],x['t'],x['lbd'],len(x['lits'].split()),len((x['bump'] or '').split())))
        print("X %d d=%s dec=%s %s j=%s t=%s lbd=%s |lits|=%d |bump|=%d"%(y['n'],y['d'],y['dec'],y['kind'],y['j'],y['t'],y['lbd'],len(y['lits'].split()),len((y['bump'] or '').split())))
