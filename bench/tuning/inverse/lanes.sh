#!/bin/bash
# agent-inverse (D-0396). lanes.sh TREE OUTPREFIX: the differential lane (--tier all -j 16), its --debug pass, and the
# scaling lane (-j 16) in TREE after `dune build --root .`, each to OUTPREFIX.<lane>.log with its exit code in .rc.
# Pidfile OUTPREFIX.pid.
set -u
T=$1; O=$2
echo $$ > "$O.pid"
export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
cd "$T" && eval "$(opam env --switch=baguette)" && dune build --root . 2> "$O.build.log"
scripts/diff_lane.sh --tier all -j 16 > "$O.diff.log" 2>&1; echo $? > "$O.diff.rc"
scripts/diff_lane.sh --tier all --debug -j 16 > "$O.diffdebug.log" 2>&1; echo $? > "$O.diffdebug.rc"
scripts/scaling_lane.sh -j 16 > "$O.scaling.log" 2>&1; echo $? > "$O.scaling.rc"
