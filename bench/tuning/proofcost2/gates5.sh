#!/bin/bash
# agent-proofcost2 (D-0391): gates4.sh, but the lanes wait for chain8 (the p8 checks) so that the node stays under 92
# runs. Waits first for a leftover runtest child (PID $1) of the stopped gates4.sh.
R=/scratch/arthur/proofcost2/runs; C=/scratch/arthur/proofcost2/clone
echo $$ > $R/gate5.pid
while [ -n "${1:-}" ] && kill -0 "$1" 2>/dev/null; do sleep 5; done
cd $C || exit 1
eval "$($HOME/.local/bin/opam env --switch=baguette)"; export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
git log --oneline -1 > $R/rt5_head.log; md5sum _build/default/bin/main.exe >> $R/rt5_head.log
(ulimit -v 4000000; /usr/bin/time -v -o $R/rt5_plain.time timeout 1800 dune runtest --root . --force -j 8) > $R/rt5_plain.log 2>&1; echo "exit=$?" >> $R/rt5_plain.log
(ulimit -v 4000000; BAGUETTE_DEBUG=1 /usr/bin/time -v -o $R/rt5_debug.time timeout 1800 dune runtest --root . --force -j 8) > $R/rt5_debug.log 2>&1; echo "exit=$?" >> $R/rt5_debug.log
while [ ! -e $R/chain8.DONE ]; do sleep 15; done
./scripts/diff_lane.sh --tier all -j 12 > $R/diff5_plain.log 2>&1; echo "exit=$?" >> $R/diff5_plain.log
./scripts/diff_lane.sh --tier all --debug -j 12 > $R/diff5_debug.log 2>&1; echo "exit=$?" >> $R/diff5_debug.log
./scripts/scaling_lane.sh -j 12 > $R/scaling5.log 2>&1; echo "exit=$?" >> $R/scaling5.log
touch $R/gates5.DONE
