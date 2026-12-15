#!/bin/bash
# agent-sparse (D-0394): on the merged tree in a clone on fataepyc-07: build, fmt, widths, the unit suites (plain and
# BAGUETTE_DEBUG=1), the model suite, the differential lane re-recorded and run clean, its debug pass re-recorded and run
# clean, the scaling lane. Each logged with its exit code in OUT/summary.txt.  final.sh CLONE OUT  (PID in OUT/final.pid)
set -u
C="$1"; O="$2"; mkdir -p "$O"; echo $$ > "$O/final.pid"
cd "$C" || exit 2
export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
eval "$(opam env --switch=baguette)"
git log --oneline -1 > "$O/head.txt"
dune build --root . -j 16 > "$O/build.log" 2>&1; echo "build rc=$?" >> "$O/summary.txt"
./scripts/check_fmt.sh > "$O/fmt.log" 2>&1; echo "fmt rc=$? $(tail -1 "$O/fmt.log")" >> "$O/summary.txt"
python3 scripts/check_test_widths.py > "$O/widths.log" 2>&1; echo "widths rc=$? $(tail -1 "$O/widths.log")" >> "$O/summary.txt"
( ulimit -v 4000000; /usr/bin/time -f 'peak_rss_kb=%M wall=%e' timeout 1800 dune runtest --root . --force -j 16 ) > "$O/rt.log" 2>&1
echo "runtest rc=$? ok=$(grep -c '^ok' "$O/rt.log") FAIL=$(grep -c '^FAIL' "$O/rt.log") $(tail -1 "$O/rt.log")" >> "$O/summary.txt"
( ulimit -v 4000000; BAGUETTE_DEBUG=1 /usr/bin/time -f 'peak_rss_kb=%M wall=%e' timeout 1800 dune runtest --root . --force -j 16 ) > "$O/rtd.log" 2>&1
echo "runtest-debug rc=$? ok=$(grep -c '^ok' "$O/rtd.log") FAIL=$(grep -c '^FAIL' "$O/rtd.log") $(tail -1 "$O/rtd.log")" >> "$O/summary.txt"
timeout 3600 ./scripts/run_model_tests.sh > "$O/models.log" 2>&1
echo "models rc=$? PASS=$(grep -c '^PASS' "$O/models.log") FAIL=$(grep -c '^FAIL' "$O/models.log")" >> "$O/summary.txt"
timeout 3600 ./scripts/diff_lane.sh --tier all -j 16 --update > "$O/diff-update.log" 2>&1; echo "diff-update rc=$? $(tail -1 "$O/diff-update.log")" >> "$O/summary.txt"
timeout 1800 ./scripts/diff_lane.sh --tier all -j 16 > "$O/diff.log" 2>&1; echo "diff rc=$? $(tail -1 "$O/diff.log")" >> "$O/summary.txt"
timeout 3600 ./scripts/diff_lane.sh --tier all -j 16 --debug --update > "$O/diffd-update.log" 2>&1; echo "diff-debug-update rc=$? $(tail -1 "$O/diffd-update.log")" >> "$O/summary.txt"
timeout 3600 ./scripts/diff_lane.sh --tier all -j 16 --debug > "$O/diffd.log" 2>&1; echo "diff-debug rc=$? $(tail -1 "$O/diffd.log")" >> "$O/summary.txt"
timeout 3000 ./scripts/scaling_lane.sh -j 16 > "$O/scaling.log" 2>&1; echo "scaling rc=$? $(tail -1 "$O/scaling.log")" >> "$O/summary.txt"
git status --short bench/diff | wc -l > "$O/refs_changed.txt"; git diff --stat bench/diff | tail -1 >> "$O/refs_changed.txt"
echo done >> "$O/summary.txt"
