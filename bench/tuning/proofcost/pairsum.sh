#!/bin/bash
# agent-proofcost (D-0384). pairsum.sh DIR: per instance, the summed user time of A and B over the rounds both finished,
# B/A, wall B/A, and whether every round gave one stdout, .opb and .pbp md5 to both.
cd "$1" || exit 1
for id in $(ls *.A.r1.sum 2>/dev/null | sed 's/.A.r1.sum//'); do
  awk -v id="$id" 'FNR==1{split(FILENAME,f,"."); side=f[length(f)-2]; r=f[length(f)-1]}
    { for(i=1;i<=NF;i++){split($i,kv,"="); v[side,r,kv[1]]=kv[2]} rs[r]=1 }
    END{ ua=ub=wa=wb=0; same=1; n=0
      for(r in rs){ if(!((("A",r,"user") in v) && (("B",r,"user") in v))) continue; n++
        ua+=v["A",r,"user"]; ub+=v["B",r,"user"]
        split(v["A",r,"wall"],x,":"); wa+=x[1]*60+x[2]; split(v["B",r,"wall"],y,":"); wb+=y[1]*60+y[2]
        if(v["A",r,"md5_out"]!=v["B",r,"md5_out"] || v["A",r,"md5_pbp"]!=v["B",r,"md5_pbp"] || v["A",r,"md5_opb"]!=v["B",r,"md5_opb"] || v["A",r,"nodes"]!=v["B",r,"nodes"]) same=0 }
      if(n>0) printf "%-50s n=%d userA=%8.1f userB=%8.1f B/A=%.3f wallB/A=%.3f identical=%s\n", substr(id,1,50), n, ua, ub, ub/ua, wb/wa, (same?"yes":"NO") }' $id.A.r*.sum $id.B.r*.sum
done
