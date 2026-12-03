#!/bin/bash
# M19-config-T18 (D-0315): start a campaign when another has finished, on the node this runs on.
#   after.sh DONEFILE DIR JOBS BIN CORES     (the last four are launch.sh's arguments; its environment
#   variables STUDY, MAXP, NODECAP, MINFREE, TL pass through)
# Waits for DONEFILE (a scheduler's <jobs>.done) to exist, then calls launch.sh. Its own PID is in
# DIR.after.pid. Nothing is killed and nothing is launched while the file is missing.
T=$(cd "$(dirname "$0")" && pwd)
W=$1; shift
echo $$ > "$1.after.pid"
until [ -e "$W" ]; do sleep 20; done
bash "$T/launch.sh" "$@"
