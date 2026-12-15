#!/bin/bash
# agent-inverse (D-0396). batch3.sh (pair3.sh, a 4th list column = the pair's expected proofs in GB) LIST OUT BIN_OFF BIN_ON: pair.sh over LIST ("id sense N" per line),
# PAR instances at a time (default 8, so 2 x PAR solves then 2 x PAR checks at most). Pidfile OUT/pid.
set -u
LIST=$1; OUT=$2; BOFF=$3; BON=$4; PAR=${PAR:-8}
mkdir -p "$OUT"; echo $$ > "$OUT/pid"
export OUT BOFF BON
grep -v '^#' "$LIST" | xargs -P "$PAR" -L 1 bash -c '/cluster/arthur/baguette-results/inverse/scripts/pair3.sh $0 $1 $2 $OUT $BOFF $BON $3'
touch "$OUT/DONE"
