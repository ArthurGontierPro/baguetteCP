#!/bin/bash
# D-0314 (agent-reif): the census over the 400 held-out instances and the 24 of D-0311's reified list,
# 16 workers pinned to CPUs 116-131 (bench/check/pool.sh). PIDs in /scratch/arthur/reif/census_pool.pid.
W=/scratch/arthur/reif
R=/cluster/arthur/baguette-results/reif
: > $W/census_jobs.txt
grep -v '^#' $R/camp/heldout.lst | cut -f1 | while read -r n; do
  [ -z "$n" ] && continue
  echo "$R/tools/census_one.sh $n /scratch/arthur/compare2/fzn/$n.baguette.fzn" >> $W/census_jobs.txt
done
while read -r n; do
  [ -z "$n" ] && continue
  echo "$R/tools/census_one.sh $n /scratch/arthur/check/fzn/$n.baguette.fzn" >> $W/census_jobs.txt
done < $R/camp/a_instances.lst
cd $W
setsid nohup bash /scratch/arthur/wt-reif/bench/check/pool.sh $W/census_jobs.txt $W/census_pool.pid $(seq 116 131) > $W/census_pool.log 2>&1 < /dev/null &
echo "launched $! with $(wc -l < $W/census_jobs.txt) jobs"
