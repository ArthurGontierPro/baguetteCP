#!/usr/bin/env bash
# D-0277: run the tuning-set lines not yet started at P at once (the first dispatcher's bash and
# xargs stopped by their PIDs; the runs they started go on).
set -u
W=/scratch/arthur/hashcons-work
P=${1:-6}
D=$(cat $W/q_tuneBF.txt.pid)
X=$(pgrep -P $D xargs)
kill $D $X 2> /dev/null
sleep 2
: > $W/q_tuneBF2.txt
while read id arm tag; do
  [ -f $W/runs/$tag/$arm/$id.err ] || echo "$id $arm $tag" >> $W/q_tuneBF2.txt
done < $W/q_tuneBF.txt
bash $W/dispatch.sh $W/q_tuneBF2.txt $P > $W/q_tuneBF2.log 2>&1
date -Is > $W/widen_tune.done
