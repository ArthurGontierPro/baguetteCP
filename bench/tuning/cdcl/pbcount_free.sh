#!/bin/bash
# D-0353 (agent-pbcount): the free model lane alone on the worktree's dev build (built by pbcount_checks.sh before),
# under the arm given (env, comma-separated) with BAGUETTE_DEBUG=1. Detached, its PID in OUT/NAME.pid.
#   pbcount_free.sh OUT NAME ARMENV [WT]
L=$1; N=$2; E=$3; WT=${4:-/scratch/arthur/wt-pbcount}
mkdir -p $L
setsid nohup bash -c "echo \$\$ > $L/$N.pid; cd $WT; md5sum _build/default/bin/main.exe > $L/$N.md5;
  env ${E//,/ } BAGUETTE_DEBUG=1 timeout 7200 ./scripts/free_model_tests.sh > $L/$N.free.log 2>&1; echo \$? > $L/$N.free.exit" > /dev/null 2>&1 < /dev/null &
exit 0
