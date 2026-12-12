#!/usr/bin/env python3
# D-0361 (agent-pbsearch): conflicts per instance and arm, geometric mean of four seeds, as a markdown table. pbsearch_ctab.py DIR[:DIR] IDS ARM...
import sys,math,re,os
D=sys.argv[1].split(':'); ids=[l.strip() for l in open(sys.argv[2]) if l.strip()]; arms=sys.argv[3:]
def c(i,a,s):
    for d in D:
        p=f"{d}/{i}.{a}{s}N.err"
        if os.path.exists(p):
            m=re.search(r'stats: conflicts\s+(\d+)',open(p).read()); return int(m.group(1)) if m else None
print("| instance | "+" | ".join(arms)+" |"); print("|---"*(len(arms)+1)+"|")
for i in ids:
    row=[]
    for a in arms:
        xs=[c(i,a,s) for s in range(4)]; xs=[x for x in xs if x]
        row.append("%.0f"%math.exp(sum(math.log(max(x,1)) for x in xs)/len(xs)) if xs else "-")
    print("| %s | %s |"%(i[5:],' | '.join(row)))
