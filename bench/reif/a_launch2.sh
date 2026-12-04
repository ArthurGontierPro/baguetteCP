#!/bin/bash
# D-0314 (agent-reif): campaign A again on the release build of the branch merged with main 0a45698b
# (D-0312 and D-0313 in), output in /scratch/arthur/reif/runA2. Same jobs as a_launch.sh.
#   a_launch2.sh TAG CPU...     a pool of workers on the given CPUs; several pools share one queue (POOL_COUNTER)
W=/scratch/arthur/reif
R=/cluster/arthur/baguette-results/reif
tag=$1; shift
[ -f $W/a2_jobs.txt ] || sed "s|^|A_BIN=$W/bin/main-m.exe A_RUN=runA2 |" $W/a_jobs.txt > $W/a2_jobs.txt
cd $W
POOL_COUNTER=$W/a2_jobs.next setsid nohup bash /scratch/arthur/wt-reif/bench/check/pool.sh $W/a2_jobs.txt $W/a2_pool_$tag.pid "$@" > $W/a2_pool_$tag.log 2>&1 < /dev/null &
echo "launched $!"
