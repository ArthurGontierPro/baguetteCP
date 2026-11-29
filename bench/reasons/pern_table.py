import os,re
import sys
TAG=sys.argv[1] if len(sys.argv)>1 else "final"
W='/scratch/arthur/reasons-work/pernode'
budg={"handball12":3000,"costas13":3000,"chessboard4":2500,"rcpsp11":5000}
def instr(f):
    for l in open(f):
        if 'instructions' in l:
            return int(l.split(',')[0])
    return None
for inst,n in budg.items():
    for mode in ["pf","np"]:
        for s in ["free","fixed"]:
            r={}
            for tag in ["old",TAG]:
                a=instr(f"{W}/{tag}.{inst}.{mode}.{s}.{n}.perf"); b=instr(f"{W}/{tag}.{inst}.{mode}.{s}.1.perf")
                r[tag]=(a-b)/(n-1)
                r[tag+'md5']=open(f"{W}/{tag}.{inst}.{mode}.{s}.{n}.md5").read().split()
            same='same .opb, .pbp, stdout' if r['oldmd5']==r[TAG+"md5"] else 'DIFF'
            if mode=='np': same = 'same stdout' if r['oldmd5']==r[TAG+"md5"] else 'DIFF'
            ch=100*(r[TAG]-r['old'])/r['old']
            print(f"| {inst} | {'yes' if mode=='pf' else 'no'} | {s} | {n} | {r['old']/1e6:.3f} -> {r[TAG]/1e6:.3f} | {ch:+.2f} % | {same} |")
