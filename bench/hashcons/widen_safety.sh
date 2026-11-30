#!/usr/bin/env bash
# D-0277: once the lanes are stopped before the fuzz lane, run the safety lines not yet started
# at P more at once. The first dispatcher's bash and xargs are stopped by their PIDs (the run
# they started goes on); the remaining lines go to a new queue.
set -u
W=/scratch/arthur/hashcons-work
P=${1:-3}
until [ -f $W/lanes/stopped_before_fuzz ]; do sleep 5; done
D=$(cat $W/q_safety.txt.pid)
X=$(pgrep -P $D xargs)
kill $D $X 2> /dev/null
sleep 2
: > $W/q_safety2.txt
while read id arm tag; do
  [ -f $W/runs/$tag/$arm/$id.err ] || echo "$id $arm $tag" >> $W/q_safety2.txt
done < $W/q_safety.txt
AS_KB=10485760 bash $W/dispatch.sh $W/q_safety2.txt $P > $W/q_safety2.log 2>&1
date -Is > $W/widen_safety.done
