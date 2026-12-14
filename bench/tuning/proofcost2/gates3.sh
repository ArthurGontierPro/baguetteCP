#!/bin/bash
# agent-proofcost2 (D-0391): once gates2.sh is done, the clone moved to the branch head and the suites run again there,
# plain and under BAGUETTE_DEBUG=1, --force, under ulimit -v 4000000, peak RSS by /usr/bin/time.
R=/scratch/arthur/proofcost2/runs; C=/scratch/arthur/proofcost2/clone
echo $$ > $R/gate3.pid
while [ ! -e $R/gates2.DONE ]; do sleep 15; done
cd $C || exit 1
eval "$($HOME/.local/bin/opam env --switch=baguette)"; export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
git pull -q --ff-only origin wave234-proofcost2 > $R/rt3_pull.log 2>&1; git log --oneline -1 >> $R/rt3_pull.log
dune build -j 16 --root . >> $R/rt3_pull.log 2>&1; echo "build=$?" >> $R/rt3_pull.log
(ulimit -v 4000000; /usr/bin/time -v -o $R/rt3_plain.time timeout 1800 dune runtest --root . --force -j 8) > $R/rt3_plain.log 2>&1; echo "exit=$?" >> $R/rt3_plain.log
(ulimit -v 4000000; BAGUETTE_DEBUG=1 /usr/bin/time -v -o $R/rt3_debug.time timeout 1800 dune runtest --root . --force -j 8) > $R/rt3_debug.log 2>&1; echo "exit=$?" >> $R/rt3_debug.log
touch $R/gates3.DONE
