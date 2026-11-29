import subprocess,sys
A,B=sys.argv[1],sys.argv[2]
out=subprocess.run(["bash","/scratch/arthur/reasons-work/report.sh",A,B],capture_output=True,text=True).stdout
d={}
for l in out.splitlines():
    f=l.split('\t')
    i,arm,tag,sig=f[0],f[1],f[2],f[3]
    kv=dict(x.split('=',1) for x in f[5:11])
    s=f"REFUSED at node {kv['nodes']}" if sig=='heap-budget' else f"time limit, {kv['nodes']} nodes"
    sol=int(kv['sol'])
    if sol: s+=f", {sol} solution" + ("s" if sol>1 else "")
    s+=f" ({int(kv['rss'])/1000:.1f} GB)"
    d[(i,arm,tag)]=s
short={"2026_tdtsp_inst_20_56_00":"tdtsp 20_56","2015_tdtsp_inst_20_25_00":"tdtsp 20_25","2026_warehouse_oly20":"warehouse oly20","2026_warehouse_wlp02":"warehouse wlp02","2026_warehouse_wlp22":"warehouse wlp22","2019_nside_HARD_2000_500":"nside HARD","2026_nside_MEDIUM_2000_500":"nside MEDIUM","2025_ihtc-2024-marte_i11":"ihtc i11","2020_whirlpool_d21":"whirlpool d21","2020_whirlpool_d29":"whirlpool d29"}
for i in short:
    if (i,'B',A) in d:
        print(f"| {short[i]} | {d[(i,'B',A)]} | {d.get((i,'B',B),'-')} | {d.get((i,'D',A),'-')} | {d.get((i,'D',B),'-')} |")
