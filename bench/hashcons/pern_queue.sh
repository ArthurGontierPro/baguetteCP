#!/usr/bin/env bash
# D-0277: the per-node queue, old (base) and new (TAG) interleaved; lines "TAG INST MODE SEARCH N"
# usage: pern_queue.sh NEWTAG "inst:N inst:N ..." > queue
NEW=$1; LIST=$2
for x in $LIST; do
  i=${x%%:*}; n=${x##*:}
  for m in pf np; do
    for s in free fixed; do
      for t in base $NEW; do
        echo "$t $i $m $s $n"
        echo "$t $i $m $s 1"
      done
    done
  done
done
