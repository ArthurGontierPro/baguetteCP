#!/bin/bash
# D-0361 (agent-pbsearch): pbcount_checks.sh for wt-pbsearch, with the unit run's peak RSS. checks.sh OUT NAME ARMENV
L=$1; N=$2; E=$3; WT=/scratch/arthur/wt-pbsearch
mkdir -p $L
setsid nohup bash -c "echo \$\$ > $L/$N.pid; cd $WT; eval \"\$(opam env --switch=baguette)\";
  dune build --root . bin/ test/ > $L/$N.build.log 2>&1; md5sum _build/default/bin/main.exe > $L/$N.md5; git log --oneline -1 > $L/$N.head;
  (ulimit -v 4000000; /usr/bin/time -f 'RSS %M kB wall %e' -o $L/$N.runtest.time timeout 1800 dune runtest --root . --force) > $L/$N.runtest.log 2>&1; echo \$? > $L/$N.runtest.exit;
  (ulimit -v 4000000; timeout 3600 ./scripts/diff_lane.sh --tier all -j 16) > $L/$N.diff.log 2>&1; echo \$? > $L/$N.diff.exit;
  env \${E//,/ } BAGUETTE_DEBUG=1 timeout 7200 ./scripts/free_model_tests.sh > $L/$N.free.log 2>&1; echo \$? > $L/$N.free.exit; touch $L/$N.done" > /dev/null 2>&1 < /dev/null &
exit 0
