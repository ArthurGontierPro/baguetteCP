#!/bin/bash
# agent-proofcost (D-0384): on fataepyc-07, once the p9 rerun's solves are over: the amo-rows check (16 runs) and, in the
# clone at the branch head, runtest plain then under BAGUETTE_DEBUG=1; once both diff lanes are done, the scaling lane.
export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
R=/scratch/arthur/proofcost/runs; B=/scratch/arthur/proofcost/bin; S=/cluster/arthur/baguette-results/proofcost/scripts
echo $$ > $R/chain07.pid
while ps -u arthur -o args | grep -q "^/scratch/arthur/proofcost/bin/p9.exe"; do sleep 20; done
date -u > $R/chain07.started
$S/amocheck.sh $R/amochk $B/p5.exe /cluster/arthur/baguette-results/proofcost/amo8.tsv > /dev/null 2>&1 &
cd /scratch/arthur/proofcost/clone && eval "$(opam env --switch=baguette)"
( ( ulimit -v 4000000; /usr/bin/time -v -o $R/rt.time timeout 1800 dune runtest --root . --force -j 16 ) > $R/rt.log 2>&1; echo "rc=$?" >> $R/rt.log
  ( ulimit -v 4000000; BAGUETTE_DEBUG=1 /usr/bin/time -v -o $R/rtd.time timeout 1800 dune runtest --root . --force -j 16 ) > $R/rtd.log 2>&1; echo "rc=$?" >> $R/rtd.log ) &
while ! { grep -q '^rc=' $R/diff2.log 2>/dev/null && grep -q '^rc=' $R/diffdbg2.log 2>/dev/null; }; do sleep 20; done
( ./scripts/scaling_lane.sh -j 16 > $R/scaling.log 2>&1; echo "rc=$?" >> $R/scaling.log ) &
wait
