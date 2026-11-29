import sys
W='/scratch/arthur/reasons-work/pernode'
def instr(f):
    for l in open(f):
        if 'instructions' in l: return int(l.split(',')[0])
def pn(tag,inst,mode,s,n):
    return (instr(f"{W}/{tag}.{inst}.{mode}.{s}.{n}.perf")-instr(f"{W}/{tag}.{inst}.{mode}.{s}.1.perf"))/(n-1)
for line in sys.argv[1:]:
    tag,inst,mode,s,n=line.split(':'); n=int(n)
    o=pn('old',inst,mode,s,n); x=pn(tag,inst,mode,s,n)
    same=open(f"{W}/old.{inst}.{mode}.{s}.{n}.md5").read()==open(f"{W}/{tag}.{inst}.{mode}.{s}.{n}.md5").read()
    print(f"{tag} {inst} {mode} {s}: {o/1e6:.3f} -> {x/1e6:.3f} ({100*(x-o)/o:+.2f} %) {'same' if same else 'DIFF'}")
