#!/bin/bash
# agent-proofcost (D-0384): on fataepyc-04, once q5n is done, the 1 200 s rerun of half the 73 (72 runs) and the
# all_different amo-rows measurement (16 runs): 88 runs at most.
R=/scratch/arthur/proofcost/runs; B=/scratch/arthur/proofcost/bin; S=/cluster/arthur/baguette-results/proofcost/scripts
echo $$ > $R/chain04.pid
while [ ! -e $R/q5n/DONE ]; do sleep 20; done
date -u > $R/rr04.started
PAR=36 $S/rerun.sh /cluster/arthur/baguette-results/proofcost/lost73_h04.txt $R/rr04 $B/p0.exe $B/p5.exe > $R/rr04.log 2>&1 &
$S/envpairs.sh $R/amo 8 proof $B/p5.exe /cluster/arthur/baguette-results/proofcost/amo8.tsv BAGUETTE_ALLDIFF_ROWS=amo > /dev/null 2>&1 &
wait
