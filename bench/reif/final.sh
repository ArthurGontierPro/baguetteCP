#!/bin/bash
# final.sh : the final checks of the worktree on its dev binary, after the unit suite: fmt, widths, model tests,
# free model tests, determinism, .scp tests, both diff lanes. One summary line each in logs/final.summary.
cd /scratch/arthur/wt-reif || exit 1
eval "$(opam env --switch=baguette)"
L=/scratch/arthur/reif/logs
S=$L/final.summary
: > "$S"
echo "head $(git rev-parse --short HEAD) binary $(md5sum < _build/default/bin/main.exe | cut -c1-32)" >> "$S"
scripts/check_fmt.sh > $L/final-fmt.log 2>&1; echo "check_fmt rc=$? $(tail -1 $L/final-fmt.log)" >> "$S"
python3 scripts/check_test_widths.py > $L/final-widths.log 2>&1; echo "check_test_widths rc=$? $(tail -1 $L/final-widths.log | cut -c1-100)" >> "$S"
taskset -c 108-115 ./scripts/run_model_tests.sh > $L/final-models.log 2>&1; echo "run_model_tests rc=$? pass=$(grep -c '^PASS' $L/final-models.log) fail=$(grep -c '^FAIL' $L/final-models.log)" >> "$S"
taskset -c 108-115 scripts/free_model_tests.sh > $L/final-free.log 2>&1; echo "free_model_tests rc=$? fail=$(grep -c '^FAIL' $L/final-free.log)" >> "$S"
taskset -c 108-115 scripts/check_determinism.sh > $L/final-det.log 2>&1; echo "check_determinism rc=$? $(tail -1 $L/final-det.log | cut -c1-150)" >> "$S"
taskset -c 108-115 scripts/run_scp_tests.sh > $L/final-scp.log 2>&1; echo "run_scp_tests rc=$? $(tail -1 $L/final-scp.log | cut -c1-100)" >> "$S"
taskset -c 116-131 scripts/diff_lane.sh --tier all -j 16 > $L/final-diff.log 2>&1; echo "diff plain rc=$? $(grep 'diff_lane: ok\|diff_lane: FAIL' $L/final-diff.log | cut -c1-120)" >> "$S"
taskset -c 116-131 scripts/diff_lane.sh --tier all -j 16 --debug > $L/final-diff-debug.log 2>&1; echo "diff debug rc=$? $(grep 'diff_lane: ok\|diff_lane: FAIL' $L/final-diff-debug.log | cut -c1-120)" >> "$S"
echo done >> "$S"
