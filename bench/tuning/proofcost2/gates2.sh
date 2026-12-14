#!/bin/bash
# agent-proofcost2 (D-0391): once the runtest gate (pid in runs/gate1.pid) is gone, the differential lane plain and
# --debug and the scaling lane, -j 16, in the clone on fataepyc-04. Logs in runs/.
R=/scratch/arthur/proofcost2/runs; C=/scratch/arthur/proofcost2/clone
echo $$ > $R/gate2.pid
while kill -0 "$(cat $R/gate1.pid)" 2>/dev/null; do sleep 10; done
cd $C || exit 1
eval "$($HOME/.local/bin/opam env --switch=baguette)"; export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
./scripts/diff_lane.sh --tier all -j 16 > $R/diff_plain.log 2>&1; echo "exit=$?" >> $R/diff_plain.log
./scripts/diff_lane.sh --tier all --debug -j 16 > $R/diff_debug.log 2>&1; echo "exit=$?" >> $R/diff_debug.log
./scripts/scaling_lane.sh -j 16 > $R/scaling.log 2>&1; echo "exit=$?" >> $R/scaling.log
touch $R/gates2.DONE
