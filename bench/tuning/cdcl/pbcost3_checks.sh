#!/bin/bash
# D-0346: checks of change 2 (commit c046d5e7) in the disposable clone c2: the dev build, the unit
# tests (--force), the free model lane under P (count) with BAGUETTE_DEBUG=1, the diff lane (the default
# byte-identical). One detached chain, its PID in checks2.pid.
cd ${CLONE:-/scratch/arthur/pbcost3/c2}
L=/scratch/arthur/pbcost3
setsid nohup bash -c "echo \$\$ > $L/checks2.pid; eval \"\$(opam env --switch=baguette)\";
  dune build --root . bin/ test/ > $L/build2.log 2>&1;
  (ulimit -v 4000000; timeout 1800 dune runtest --root . --force) > $L/runtest2.log 2>&1; echo \$? > $L/runtest2.exit;
  env BAGUETTE_PB_ONLY=on BAGUETTE_PB_WAKE=count BAGUETTE_PB_CLAUSE=rowclause BAGUETTE_DEBUG=1 timeout 7200 ./scripts/free_model_tests.sh > $L/free2.log 2>&1; echo \$? > $L/free2.exit;
  (ulimit -v 4000000; timeout 3600 ./scripts/diff_lane.sh --tier all -j 16) > $L/diff2.log 2>&1; echo \$? > $L/diff2.exit" > /dev/null 2>&1 < /dev/null &
exit 0
