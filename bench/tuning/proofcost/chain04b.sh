#!/bin/bash
# agent-proofcost (D-0384): on fataepyc-04, once rr04's solves are over (no p0.exe solver left), the p8 rerun of the 04 half.
R=/scratch/arthur/proofcost/runs; B=/scratch/arthur/proofcost/bin; S=/cluster/arthur/baguette-results/proofcost/scripts
echo $$ > $R/chain04b.pid
sleep 60
while ps -u arthur -o args | grep -q "^/scratch/arthur/proofcost/bin/p0.exe"; do sleep 20; done
date -u > $R/rn04.started
PAR=36 $S/rerun1.sh /cluster/arthur/baguette-results/proofcost/lost73_h04.txt $R/rn04 $B/p9.exe new9 > $R/rn04.log 2>&1
