#!/bin/bash
# agent-inverse (D-0396). runtest.sh TREE LOG [VAR=VALUE ...]: `dune runtest --root . --force` in TREE under
# ulimit -v 4000000 and a 1 800 s timeout, the environment given, with GNU time -v for the peak RSS.
# Writes LOG, LOG.time, LOG.rc. Pidfile LOG.pid.
set -u
T=$1; L=$2; shift 2
echo $$ > "$L.pid"
export PATH=$HOME/.local/bin:$HOME/.cargo/bin:$PATH
cd "$T" && eval "$(opam env --switch=baguette)"
( ulimit -v 4000000; env "$@" /usr/bin/time -v -o "$L.time" timeout 1800 dune runtest --root . --force -j 16 ) > "$L" 2>&1
echo $? > "$L.rc"
