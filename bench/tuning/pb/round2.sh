#!/bin/bash
# M19-config-T18 (D-0315): the second tuning round, started on the node when the first has finished.
#   round2.sh FIRST SECOND BIN NAME=ENV [NAME=ENV ...]
# FIRST and SECOND are campaign directories under /scratch/arthur/pb (FIRST with arms on, off, ts, b2k, g1, g3,
# gi). Waits for FIRST's scheduler to end, writes FIRST's tables (arms.sh), draws the instances on which some
# arm differs from `on` (round2.py), writes the job list of the given arms on them, links FIRST's `on` and `off`
# runs into SECOND/out (the same default, run in FIRST on the same node at the same parallelism) and launches
# SECOND. Its own PID is in SECOND.round2.pid.
T=$(cd "$(dirname "$0")" && pwd)
R=/cluster/arthur/baguette-results/pb
FIRST=$1; SECOND=$2; BIN=$3; shift 3
N1=$(basename "$FIRST"); N2=$(basename "$SECOND")
echo $$ > "$SECOND.round2.pid"
until [ -e "$FIRST/$N1.jobs.done" ]; do sleep 20; done
bash "$T/arms.sh" "$FIRST" "$R" "$N1" on off ts b2k g1 g3 gi > "$R/$N1-arms.txt"
tar czf "$R/$N1-out.tgz" -C "$FIRST" out launch.md5 launch.uptime "$N1.jobs"
python3 "$T/round2.py" "$R" "$N1" on off ts b2k g1 g3 gi > "$R/lists/round2.ids"
F=/scratch/arthur/pb/fzn
: > "$R/jobs/$N2.jobs"
for G in codes:.fzn study:.baguette.fzn tuning:.baguette.fzn; do
  D=${G%%:*}; SUF=${G#*:}
  grep -x -F -f "$R/lists/$D.ids" "$R/lists/round2.ids" > "$R/lists/round2-$D.ids"
  python3 "$T/mkjobs_where.py" "$F/$D" "$SUF" "$R/lists/round2-$D.ids" "$@" >> "$R/jobs/$N2.jobs"
done
mkdir -p "$SECOND/out"
while read -r i; do
  for a in on off; do
    for f in "$FIRST/out/$i.${a}N".*; do [ -e "$f" ] && ln -sf "$f" "$SECOND/out/"; done
  done
done < "$R/lists/round2.ids"
STUDY=1 MAXP=${MAXP:-72} NODECAP=${NODECAP:-80} MINFREE=2000 bash "$T/launch.sh" "$SECOND" "$R/jobs/$N2.jobs" "$BIN" 0-95
