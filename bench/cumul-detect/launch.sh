#!/bin/bash
# M25-gap-T3 continued (D-0340). The detection campaign on fataepyc-06:
#   launch.sh LIST PHASES...      (LIST: one .fzn path a line)
# C, BIN as job.sh; J parallel runs (default 64). Writes its own PID to $C/pid (kill that
# PID, and only it, to stop the campaign: xargs and the runs are its children).
set -u
L=$1; shift
J=${J:-64}
D=$(cd "$(dirname "$0")" && pwd)
mkdir -p $C
echo $$ > $C/pid
for P in "$@"; do
  echo "$(date -Is) phase $P" >> $C/progress
  xargs -a "$L" -P $J -I{} bash $D/job.sh $P {}
done
echo "$(date -Is) done" >> $C/progress
