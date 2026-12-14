#!/bin/bash
# agent-isfam (D-0390), on fataepyc-07, detached: the unit suites of a clone, under the CLAUDE.md caps,
# with an environment setting (e.g. BAGUETTE_CITES=read), every check forced.
#   runtest_on.sh CLONE OUTLOG "ENV"
set -u
CL="$1"; LOG="$2"; ENVS="$3"
echo $$ > "$LOG.pid"
cd "$CL" || exit 2
export PATH=$HOME/.cargo/bin:$HOME/.local/bin:$PATH
eval "$(opam env --switch=baguette)"
command -v dune > /dev/null || { echo "no dune on PATH" > "$LOG"; echo "rc=127" > "$LOG.rc"; exit 127; }
# shellcheck disable=SC2086
( ulimit -v 4000000; exec env $ENVS /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$LOG.time" timeout 3600 dune runtest --root . --force -j 16 ) > "$LOG" 2>&1
echo "rc=$?" > "$LOG.rc"
