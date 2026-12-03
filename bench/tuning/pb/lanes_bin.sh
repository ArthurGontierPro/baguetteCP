#!/bin/bash
# M19-config-T18 (D-0315): both differential lanes for a GIVEN binary, keeping every run's files, detached.
#   lanes_bin.sh WORKTREE BIN OUT [J]
# No build and no --update: this shows what a binary changes against the recorded reference, and the kept runs
# (OUT/keep, OUT/keep-debug) are what obs_answers.py reads to compare the answers. Logs: OUT/diff.log,
# OUT/diffdebug.log, OUT/verdicts (one line per pass, then DONE). PID in OUT/pid. Cores 0-83.
W=$1; BIN=$2; OUT=$3; J=${4:-8}
mkdir -p "$OUT"
echo $$ > "$OUT/pid"
cd "$W" || exit 1
md5sum "$BIN" > "$OUT/binary.md5"
: > "$OUT/verdicts"
taskset -c 0-83 ./scripts/diff_lane.sh --tier all -j "$J" --bin "$BIN" --keep "$OUT/keep" > "$OUT/diff.log" 2>&1
echo "plain rc=$? $(tail -1 "$OUT/diff.log" | cut -c1-200)" >> "$OUT/verdicts"
taskset -c 0-83 ./scripts/diff_lane.sh --tier all --debug -j "$J" --bin "$BIN" --keep "$OUT/keep-debug" > "$OUT/diffdebug.log" 2>&1
echo "debug rc=$? $(tail -1 "$OUT/diffdebug.log" | cut -c1-200)" >> "$OUT/verdicts"
echo DONE >> "$OUT/verdicts"
