#!/bin/bash
# M19-config-T18 (D-0315): the tables of a "where" campaign with several arms, on the node that ran it.
#   arms.sh CAMPAIGN_DIR RESULTS_DIR NAME BASE ARM [ARM ...]
# Writes RESULTS_DIR/NAME-<arm>-vs-<base>.txt (where.py, arm against base) for every arm, RESULTS_DIR/NAME-phases.txt
# (phases.py of every arm, all runs, codes, Challenge), and prints the ALL lines of each table. IDS (default
# RESULTS_DIR/lists/where.ids) is the list of instances. The instance
# files are the three directories under /scratch/arthur/pb/fzn.
T=$(cd "$(dirname "$0")" && pwd)
C=$1; R=$2; N=$3; BASE=$4; shift 4
F=/scratch/arthur/pb/fzn/codes,/scratch/arthur/pb/fzn/study,/scratch/arthur/pb/fzn/tuning
: > "$R/$N-phases.txt"
for A in "$@" "$BASE"; do
  for G in "all:" "codes:X2_ H_" "challenge:20"; do
    echo "== $A ${G%%:*}" >> "$R/$N-phases.txt"
    python3 "$T/phases.py" "$C/out" "$A" ${G#*:} >> "$R/$N-phases.txt"
  done
done
for A in "$@"; do
  python3 "$T/where.py" "$C/out" "$F" "${IDS:-$R/lists/where.ids}" "$A" "$BASE" > "$R/$N-$A-vs-$BASE.txt"
  echo "== $A against $BASE"
  grep -E '^(family|ALL|codes)' "$R/$N-$A-vs-$BASE.txt" | cut -f1-14
done
