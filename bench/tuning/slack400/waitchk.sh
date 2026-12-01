#!/bin/bash
# D-0301: wait up to $1 s (default 3600) for the campaign's end or an alarm, then print progress.
L=${1:-3600}; end=$(( $(date +%s) + L ))
while [ $(date +%s) -lt $end ]; do
  [ -f /scratch/arthur/slack400/all.jobs.done ] || [ -f /scratch/arthur/slack400/ALARM ] && break
  sleep 30
done
bash /cluster/arthur/baguette-results/slack400/tools/progress.sh
