#!/usr/bin/env bash
# D-0277: where nmseq_478's node 8 spends its time past 193 s with the new binary (no proof
# lines, no clock poll): one run under the series' setting, perf record of ITS PID for 15 s at
# about 250 s, then the run is stopped by that PID.
set -u
W=/scratch/arthur/hashcons-work
O=$W/runs/perf478; mkdir -p $O
F=/scratch/arthur/reasons-work/fzn07/flat/2013/work/2013_nmseq_478.baguette.fzn
(
  ulimit -v 16777216
  $W/bin/main-new.exe --stats -f --max-heap-mb 8192 --time-limit 300 --proof $O/run $F > $O/run.out 2> $O/run.err &
  echo $! > $O/run.pid
  wait
) &
sleep 250
P=$(cat $O/run.pid)
perf record -g -p $P -o $O/perf.data -- sleep 15 > $O/perf.log 2>&1
perf report -i $O/perf.data --no-children --stdio 2> /dev/null | grep -v '^#' | grep -v '^$' | head -60 > $O/report.txt
perf report -i $O/perf.data --children --stdio 2> /dev/null | grep -E '^ +[0-9]' | head -40 > $O/report_children.txt
kill $P
sleep 2
rm -f $O/run.opb $O/run.pbp $O/perf.data
date -Is > $O/done
