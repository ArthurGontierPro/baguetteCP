#!/bin/bash
# agent-sparse (D-0392): the equal-node measurement of D (reported beside, section 7): both arms at
# BAGUETTE_NODE_LIMIT=10000 with proof (checked, cap 3 660 s), then without proof. PID in /scratch/arthur/sparse/run_B.pid.
set -u
S=/cluster/arthur/baguette-results/sparse; W=/scratch/arthur/sparse
echo $$ > "$W/run_B.pid"
B=$S/bin/main-scale-39007701.exe
bash $S/scripts/pair.sh "off|$B|BAGUETTE_NODE_LIMIT=10000" "on|$B|BAGUETTE_ELEMENT_SCALE=on BAGUETTE_NODE_LIMIT=10000" \
  $S/D.ids $W/campfzn $W/Bp 3660 40 proof > $W/Bp.log 2>&1
bash $S/scripts/pair.sh "off|$B|BAGUETTE_NODE_LIMIT=10000" "on|$B|BAGUETTE_ELEMENT_SCALE=on BAGUETTE_NODE_LIMIT=10000" \
  $S/D.ids $W/campfzn $W/Bn 3660 40 noproof > $W/Bn.log 2>&1
