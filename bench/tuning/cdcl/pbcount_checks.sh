#!/bin/bash
# D-0353 (agent-pbcount): D-0350's launch_checks.sh for this worktree. The dev build, the unit tests (--force), the diff
# lane (the default byte-identical), and the free model lane under the arm given (env, comma-separated) with
# BAGUETTE_DEBUG=1. One detached chain, its PID in OUT/NAME.pid.      pbcount_checks.sh OUT NAME ARMENV [WT]
L=$1; N=$2; E=$3; WT=${4:-/scratch/arthur/wt-pbcount}
mkdir -p $L
setsid nohup bash -c "echo \$\$ > $L/$N.pid; cd $WT; eval \"\$(opam env --switch=baguette)\";
  dune build --root . bin/ test/ > $L/$N.build.log 2>&1; md5sum _build/default/bin/main.exe > $L/$N.md5; git log --oneline -1 > $L/$N.head;
  (ulimit -v 4000000; timeout 1800 dune runtest --root . --force) > $L/$N.runtest.log 2>&1; echo \$? > $L/$N.runtest.exit;
  (ulimit -v 4000000; timeout 3600 ./scripts/diff_lane.sh --tier all -j 16) > $L/$N.diff.log 2>&1; echo \$? > $L/$N.diff.exit;
  env ${E//,/ } BAGUETTE_DEBUG=1 timeout 7200 ./scripts/free_model_tests.sh > $L/$N.free.log 2>&1; echo \$? > $L/$N.free.exit" > /dev/null 2>&1 < /dev/null &
exit 0
