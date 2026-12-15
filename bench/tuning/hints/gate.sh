#!/bin/bash
# agent-hints (D-0397), on fataepyc-04 in a clone of the branch: the checks before the report, in order (D-0386's gate.sh with a run of the suite under BAGUETTE_HINTS=all),
# each under `ulimit -v 4000000` where the suite asks for it, logs and exit codes in OUT.
set -u
C="$1"; OUT="$2"
export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
eval "$(opam env --switch=baguette)"
cd "$C" || exit 1
mkdir -p "$OUT"; echo $$ > "$OUT/gate.pid"
git log --oneline -1 > "$OUT/head.txt"
./scripts/check_fmt.sh > "$OUT/fmt.log" 2>&1; echo "fmt rc=$?" >> "$OUT/summary.txt"
python3 scripts/check_test_widths.py > "$OUT/widths.log" 2>&1; echo "widths rc=$?" >> "$OUT/summary.txt"
( ulimit -v 4000000; /usr/bin/time -f 'peak_rss_kb=%M wall=%e' -o "$OUT/runtest.time" timeout 1800 dune runtest --root . --force -j 16 ) > "$OUT/runtest.log" 2>&1
echo "runtest rc=$? ok=$(grep -c -E '(^| )ok( |$)' "$OUT/runtest.log") FAIL=$(grep -c FAIL "$OUT/runtest.log") $(cat "$OUT/runtest.time")" >> "$OUT/summary.txt"
( ulimit -v 4000000; export BAGUETTE_DEBUG=1; /usr/bin/time -f 'peak_rss_kb=%M wall=%e' -o "$OUT/runtest_debug.time" timeout 3600 dune runtest --root . --force -j 16 ) > "$OUT/runtest_debug.log" 2>&1
echo "runtest_debug rc=$? ok=$(grep -c -E '(^| )ok( |$)' "$OUT/runtest_debug.log") FAIL=$(grep -c FAIL "$OUT/runtest_debug.log") $(cat "$OUT/runtest_debug.time")" >> "$OUT/summary.txt"
if [ "${HINTS_SUITE:-1}" = 1 ]; then
( ulimit -v 4000000; export BAGUETTE_HINTS=all; /usr/bin/time -f 'peak_rss_kb=%M wall=%e' -o "$OUT/runtest_hints.time" timeout 3600 dune runtest --root . --force -j 16 ) > "$OUT/runtest_hints.log" 2>&1
echo "runtest_hints rc=$? ok=$(grep -c -E '(^| )ok( |$)' "$OUT/runtest_hints.log") FAIL=$(grep -c FAIL "$OUT/runtest_hints.log") $(cat "$OUT/runtest_hints.time")" >> "$OUT/summary.txt"
fi
dune build --root . -j 16 --profile release --build-dir _build_release bin/main.exe > "$OUT/release.log" 2>&1
scripts/diff_lane.sh --tier all -j 16 > "$OUT/diff.log" 2>&1; echo "diff rc=$? $(tail -1 "$OUT/diff.log")" >> "$OUT/summary.txt"
scripts/diff_lane.sh --tier all -j 16 --debug > "$OUT/diff_debug.log" 2>&1; echo "diff_debug rc=$? $(tail -1 "$OUT/diff_debug.log")" >> "$OUT/summary.txt"
scripts/scaling_lane.sh -j 16 > "$OUT/scaling.log" 2>&1; echo "scaling rc=$? $(tail -1 "$OUT/scaling.log")" >> "$OUT/summary.txt"
echo done >> "$OUT/summary.txt"
