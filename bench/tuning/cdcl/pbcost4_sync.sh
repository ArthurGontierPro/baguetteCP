#!/bin/bash
# D-0348 (agent-pbcost4): gathers the campaign `pbcost4`'s run files (no proofs) from its three nodes into the results
# directory, with each scheduler's logs and state; prints the number of runs done.   pbcost4_sync.sh
D=/cluster/arthur/baguette-results/pbcost4
mkdir -p $D/out $D/camp
for n in local fataepyc-07 fataepyc-04; do
  if [ $n = local ]; then C=/scratch/arthur/cdcl/pbcost4/camp; S=$C; R="bash -c"; tag=06
  else tag=${n#fataepyc-}; C=/scratch/arthur/cdcl/pbcost4_$tag/camp; S=$n:$C; R="ssh $n"; fi
  rsync -a --exclude '*.lock' $S/out/ $D/out/
  mkdir -p $D/camp/$tag
  rsync -a $S/pbcost4-$tag.jobs $S/pbcost4-$tag.jobs.started $S/launch.uptime $S/launch.ps $S/launch.md5 $S/sched.log \
    $S/sched.pid $D/camp/$tag/ 2>/dev/null
  $R "ls $C/pbcost4-$tag.jobs.done $C/ALARM $C/pbcost4-$tag.jobs.stopped 2>/dev/null" > $D/camp/$tag/state.txt
done
ls $D/out/*.done 2>/dev/null | wc -l
