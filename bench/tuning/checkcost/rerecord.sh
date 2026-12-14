#!/bin/bash
# agent-checkcost (D-0387), on fataepyc-04 in a clone of the branch at the default-change commit: re-record the
# differential lane (plain and --debug) and run each clean after it, logs and exit codes in OUT.
#   rerecord.sh CLONE OUT
set -u
C="$1"; OUT="$2"
export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
eval "$(opam env --switch=baguette)"
cd "$C" || exit 1
mkdir -p "$OUT"; echo $$ > "$OUT/rerecord.pid"
git log --oneline -1 > "$OUT/head.txt"
dune build --root . -j 16 > "$OUT/build.log" 2>&1
dune build --root . -j 16 --profile release --build-dir _build_release bin/main.exe >> "$OUT/build.log" 2>&1
scripts/diff_lane.sh --tier all -j 16 --update > "$OUT/update.log" 2>&1; echo "update rc=$? $(tail -1 "$OUT/update.log")" >> "$OUT/summary.txt"
scripts/diff_lane.sh --tier all -j 16 > "$OUT/clean.log" 2>&1; echo "clean rc=$? $(tail -1 "$OUT/clean.log")" >> "$OUT/summary.txt"
scripts/diff_lane.sh --tier all -j 16 --debug --update > "$OUT/update_debug.log" 2>&1; echo "update_debug rc=$? $(tail -1 "$OUT/update_debug.log")" >> "$OUT/summary.txt"
scripts/diff_lane.sh --tier all -j 16 --debug > "$OUT/clean_debug.log" 2>&1; echo "clean_debug rc=$? $(tail -1 "$OUT/clean_debug.log")" >> "$OUT/summary.txt"
echo done >> "$OUT/summary.txt"
