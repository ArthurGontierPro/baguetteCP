#!/bin/bash
# D-0304 (compare5's launch.sh, D-0301): start the campaign on fataepyc-06, detached; scheduler PID in $C/sched.pid, job PIDs in $C/all.jobs.pids.
C=/scratch/arthur/slack400
R=/cluster/arthur/baguette-results/slack400
cp $R/camp/all.jobs $C/all.jobs
uptime > $C/launch.uptime; ps -u arthur -o pid,etime,comm,args | cut -c1-160 > $C/launch.ps; df -h /scratch > $C/launch.df
cd $C
setsid nohup bash $R/tools/sched.sh $C/all.jobs > $C/sched.log 2>&1 < /dev/null &
echo $! > $C/sched.pid
cat $C/sched.pid
