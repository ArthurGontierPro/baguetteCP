#!/bin/bash
# D-0314 (agent-reif): start campaign A detached, 16 workers pinned to CPUs 132-147 (bench/check/pool.sh's
# pool: one job per CPU at a time). The pool's PID and its workers' are in /scratch/arthur/reif/a_pool.pid,
# and every solver and checker writes its own pidfile (a_one.sh).
W=/scratch/arthur/reif
R=/cluster/arthur/baguette-results/reif
: > $W/a_jobs.txt
k=0
while read -r n; do
  [ -z "$n" ] && continue
  case $((k % 3)) in
    0) arms="bigm clauses rung" ;;
    1) arms="clauses rung bigm" ;;
    2) arms="rung bigm clauses" ;;
  esac
  for a in $arms; do echo "$R/tools/a_one.sh $n $a" >> $W/a_jobs.txt; done
  k=$((k + 1))
done < $R/camp/a_instances.lst
uptime > $W/a_launch.uptime
ps -u arthur -o pid,etime,comm,args | cut -c1-160 > $W/a_launch.ps
df -h /scratch > $W/a_launch.df
cd $W
setsid nohup bash /scratch/arthur/wt-reif/bench/check/pool.sh $W/a_jobs.txt $W/a_pool.pid $(seq 132 147) > $W/a_pool.log 2>&1 < /dev/null &
echo "launched $!"
