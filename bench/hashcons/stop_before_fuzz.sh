#!/usr/bin/env bash
# D-0277: keep the node at 8 runs. When the factor lane has finished, stop lanes.sh (its
# process group, from lanes/pid) before its fuzz lane, which is run on its own at the end at -j 8.
L=/scratch/arthur/hashcons-work/lanes
until [ -f $L/factor.rc ] || [ -f $L/ALL.done ]; do sleep 2; done
P=$(cat $L/pid)
kill -- -$P 2> /dev/null
sleep 2
# fuzz children that left the group (their own sessions under timeout): only those whose
# parent chain is in our group were started by lanes.sh; list for the record
ps -u arthur -o pid,pgid,ppid,args | grep fuzz_lane | grep -v grep > $L/stopped_fuzz.txt
date -Is > $L/stopped_before_fuzz
