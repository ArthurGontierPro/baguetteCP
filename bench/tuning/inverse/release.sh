#!/bin/bash
# agent-inverse (D-0396): the reservations made by hand for the pairs started before pair3.sh (S's handball18 and 10),
# released when their rows exist. Pidfile /scratch/arthur/inverse/res/release.pid.
echo $$ > /scratch/arthur/inverse/res/release.pid
while ls /scratch/arthur/inverse/res/r.S.manual.* > /dev/null 2>&1; do
  for f in /scratch/arthur/inverse/res/r.S.manual.*; do id=${f##*/r.S.manual.}; [ -e /scratch/arthur/inverse/S/$id.on.row ] && rm -f "$f"; done
  sleep 60
done
