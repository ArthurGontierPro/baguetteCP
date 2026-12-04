#!/bin/bash
# M19-config-T18 (D-0315): both differential lanes on the worktree's dev build, one after the other, detached.
#   lanes.sh WORKTREE OUT [J] [EXTRA diff_lane.sh arguments, e.g. --update]
# Builds bin/ first and stops if the build fails (a lane on a stale binary proves nothing). Logs in OUT:
# build.log, diff.log, diffdebug.log, verdicts (one line per pass, then DONE). The PID of this script is
# OUT/pid. Pinned to cores 0-83 (the gates hold 84-95 on fataepyc-06).
W=$1; OUT=$2; J=${3:-8}; shift 3
mkdir -p "$OUT"
echo $$ > "$OUT/pid"
cd "$W" || exit 1
eval "$(opam env --switch=baguette)"
if ! dune build --root . bin/ > "$OUT/build.log" 2>&1; then echo "BUILD FAILED" > "$OUT/verdicts"; echo DONE >> "$OUT/verdicts"; exit 1; fi
md5sum _build/default/bin/main.exe > "$OUT/binary.md5"
git rev-parse HEAD > "$OUT/head"
: > "$OUT/verdicts"
taskset -c 0-83 ./scripts/diff_lane.sh --tier all -j "$J" "$@" > "$OUT/diff.log" 2>&1
echo "plain rc=$? $(tail -1 "$OUT/diff.log" | cut -c1-200)" >> "$OUT/verdicts"
taskset -c 0-83 ./scripts/diff_lane.sh --tier all --debug -j "$J" "$@" > "$OUT/diffdebug.log" 2>&1
echo "debug rc=$? $(tail -1 "$OUT/diffdebug.log" | cut -c1-200)" >> "$OUT/verdicts"
echo DONE >> "$OUT/verdicts"
