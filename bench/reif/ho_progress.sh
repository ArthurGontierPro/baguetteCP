#!/bin/bash
# D-0301: one line of progress on fataepyc-06.
C=/scratch/arthur/reif/ho
d=$(ls $C/out 2>/dev/null | grep -c '\.done$')
mine=0; for p in $(cat $C/all.jobs.pids 2>/dev/null); do kill -0 $p 2>/dev/null && mine=$((mine+1)); done
node=$(ps -u arthur -o comm= | grep -cE '^(main|veripb)')
free=$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)
echo "$(date -Is) done=$d/$(wc -l < $C/all.jobs) mine=$mine arthur_main+veripb=$node free=${free}G proofs_inflight=$(du -sBG $C/proofs 2>/dev/null | cut -f1) load=$(cut -d' ' -f1-3 /proc/loadavg) sched_alive=$(kill -0 $(cat $C/sched.pid 2>/dev/null) 2>/dev/null && echo y || echo n) alarm=$( [ -f $C/ALARM ] && wc -l < $C/ALARM || echo 0) alldone=$( [ -f $C/all.jobs.done ] && echo y || echo n)"
