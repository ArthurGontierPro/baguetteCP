#!/bin/bash
# agent-isfam (D-0390), on fataepyc-07, detached: the differential lane (--tier all, then --debug)
# and the scaling lane of a clone, each -j 16, logs and exit codes next to OUT.
#   lanes.sh CLONE OUT "ENV"
set -u
CL="$1"; OUT="$2"; ENVS="$3"
mkdir -p "$OUT"; echo $$ > "$OUT/lanes.pid"
cd "$CL" || exit 2
export PATH=$HOME/.cargo/bin:$HOME/.local/bin:$PATH
eval "$(opam env --switch=baguette)"
git log --oneline -1 > "$OUT/head.txt"
dune build --root . bin/ > "$OUT/build.log" 2>&1 || { echo "rc=build" > "$OUT/diff.rc"; exit 3; }
md5sum _build/default/bin/main.exe >> "$OUT/head.txt"
# shellcheck disable=SC2086
env $ENVS scripts/diff_lane.sh --tier all -j 16 > "$OUT/diff.log" 2>&1; echo "rc=$?" > "$OUT/diff.rc"
# shellcheck disable=SC2086
env $ENVS scripts/diff_lane.sh --tier all -j 16 --debug > "$OUT/diffdebug.log" 2>&1; echo "rc=$?" > "$OUT/diffdebug.rc"
# shellcheck disable=SC2086
env $ENVS scripts/scaling_lane.sh -j 16 > "$OUT/scaling.log" 2>&1; echo "rc=$?" > "$OUT/scaling.rc"
