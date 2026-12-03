#!/bin/bash
# M19-config-T20 (D-0315): the checks asked before finishing, one after the other, detached, on the worktree.
#   checks.sh WORKTREE OUT [J]
# Builds bin/ and test/ first and stops if the build fails. Then, each with its log in OUT and one line in
# OUT/verdicts: check_fmt, check_test_widths, dune runtest --force (ulimit -v 4000000), run_model_tests,
# free_model_tests, check_determinism, both differential lanes (cores 0-83), the scaling lane. DONE at the end.
# The PID of this script is OUT/pid. Nothing here re-records anything.
W=$1; OUT=$2; J=${3:-8}
mkdir -p "$OUT"; echo $$ > "$OUT/pid"
cd "$W" || exit 1
eval "$(opam env --switch=baguette)"
: > "$OUT/verdicts"
if ! dune build --root . bin/ test/ > "$OUT/build.log" 2>&1; then echo "BUILD FAILED" >> "$OUT/verdicts"; echo DONE >> "$OUT/verdicts"; exit 1; fi
git rev-parse HEAD > "$OUT/head"; git status --short | grep -v '_build_' > "$OUT/status"
md5sum _build/default/bin/main.exe > "$OUT/binary.md5"
one() { n=$1; shift; "$@" > "$OUT/$n.log" 2>&1; echo "$n rc=$? $(tail -1 "$OUT/$n.log" | cut -c1-160)" >> "$OUT/verdicts"; }
one fmt scripts/check_fmt.sh
one widths python3 scripts/check_test_widths.py
one runtest bash -c 'ulimit -v 4000000; timeout 1800 dune runtest --root . --force'
echo "runtest ok=$(grep -c '^ok' "$OUT/runtest.log") FAIL=$(grep -c '^FAIL' "$OUT/runtest.log")" >> "$OUT/verdicts"
one models ./scripts/run_model_tests.sh
one free ./scripts/free_model_tests.sh
one determinism ./scripts/check_determinism.sh
one diff taskset -c 0-83 ./scripts/diff_lane.sh --tier all -j "$J"
one diffdebug taskset -c 0-83 ./scripts/diff_lane.sh --tier all --debug -j "$J"
one scaling taskset -c 0-83 ./scripts/scaling_lane.sh -j "$J"
echo DONE >> "$OUT/verdicts"
