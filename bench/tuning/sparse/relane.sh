#!/bin/bash
# agent-sparse (D-0394): in a clone on fataepyc-07 at the default-change commit: build, the model suite (the default is the
# switch on), the differential lane re-recorded and run clean, the debug pass re-recorded and run clean.
#   relane.sh CLONE OUT      (PID in OUT/relane.pid)
set -u
C="$1"; O="$2"; mkdir -p "$O"; echo $$ > "$O/relane.pid"
cd "$C" || exit 2
export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
eval "$(opam env --switch=baguette)"
git log --oneline -1 > "$O/head.txt"
dune build --root . -j 16 > "$O/build.log" 2>&1; echo "build rc=$?" >> "$O/summary.txt"
( OUT="$O/models" timeout 3600 ./scripts/run_model_tests.sh ) > "$O/models.log" 2>&1
echo "models rc=$? PASS=$(grep -c '^PASS' "$O/models.log") FAIL=$(grep -c '^FAIL' "$O/models.log")" >> "$O/summary.txt"
timeout 3600 ./scripts/diff_lane.sh --tier all -j 16 --update > "$O/diff-update.log" 2>&1; echo "diff-update rc=$? $(tail -1 "$O/diff-update.log")" >> "$O/summary.txt"
timeout 1800 ./scripts/diff_lane.sh --tier all -j 16 > "$O/diff.log" 2>&1; echo "diff rc=$? $(tail -1 "$O/diff.log")" >> "$O/summary.txt"
timeout 3600 ./scripts/diff_lane.sh --tier all -j 16 --debug --update > "$O/diffd-update.log" 2>&1; echo "diff-debug-update rc=$? $(tail -1 "$O/diffd-update.log")" >> "$O/summary.txt"
timeout 3600 ./scripts/diff_lane.sh --tier all -j 16 --debug > "$O/diffd.log" 2>&1; echo "diff-debug rc=$? $(tail -1 "$O/diffd.log")" >> "$O/summary.txt"
echo done >> "$O/summary.txt"
