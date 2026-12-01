#!/bin/bash
# D-0300: the checks of the branch, sequential, each log apart (after /scratch/arthur/diag2/checks.sh, D-0287),
# then the model suites under the new switch values with BAGUETTE_DEBUG=1 (every declined wake re-run by the
# engine's I-P7 check, the index compared with the scan). Usage: checks.sh WORKTREE LOGDIR
cd "$1" || exit 1
eval "$(opam env --switch=baguette)"
L=$2
mkdir -p $L
: > $L/summary
git rev-parse HEAD > $L/head
dune build --root . bin/ test/ > $L/build.log 2>&1; echo "build rc=$?" >> $L/summary
md5sum _build/default/bin/main.exe >> $L/head
scripts/check_fmt.sh > $L/fmt.log 2>&1; echo "fmt rc=$?" >> $L/summary
python3 scripts/check_test_widths.py > $L/widths.log 2>&1; echo "widths rc=$?" >> $L/summary
(ulimit -v 4000000; /usr/bin/time -f 'PEAK %M KB' timeout 1800 dune runtest --root . --force) > $L/runtest.log 2>&1; echo "runtest rc=$?" >> $L/summary
scripts/run_model_tests.sh > $L/models.log 2>&1; echo "models rc=$?" >> $L/summary
scripts/free_model_tests.sh > $L/free.log 2>&1; echo "free rc=$?" >> $L/summary
scripts/check_determinism.sh > $L/determinism.log 2>&1; echo "determinism rc=$?" >> $L/summary
scripts/diff_lane.sh --tier all -j 6 > $L/diff.log 2>&1; echo "diff rc=$?" >> $L/summary
scripts/diff_lane.sh --tier all --debug -j 6 > $L/diffdebug.log 2>&1; echo "diffdebug rc=$?" >> $L/summary
for w in slack new; do
  BAGUETTE_DEBUG=1 BAGUETTE_PB_WAKE=$w scripts/run_model_tests.sh > $L/models-$w.log 2>&1; echo "models $w debug rc=$?" >> $L/summary
  BAGUETTE_DEBUG=1 BAGUETTE_PB_WAKE=$w scripts/free_model_tests.sh > $L/free-$w.log 2>&1; echo "free $w debug rc=$?" >> $L/summary
done
BAGUETTE_DEBUG=1 BAGUETTE_PB_WAKE=slack BAGUETTE_PRIORITY=two scripts/free_model_tests.sh > $L/free-slack-two.log 2>&1; echo "free slack two debug rc=$?" >> $L/summary
for y in 1 200; do
  BAGUETTE_DEBUG=1 BAGUETTE_PROBE=yield BAGUETTE_PROBE_YIELD=$y scripts/run_model_tests.sh > $L/models-yield$y.log 2>&1; echo "models yield $y debug rc=$?" >> $L/summary
done
echo DONE >> $L/summary
