#!/bin/bash
# D-0323 continued (agent-defaults): the job list of the factor campaign of BAGUETTE_PB_GATE and BAGUETTE_PB_BUDGET
# (README.md, "D-0323: the gate's parameters as factors"), made once on fataepyc-06.
#   fac_prep.sh
# Instances: the tuning set (bench/tuning/set.lst, the 173 whose flattened file exists in /scratch/arthur/lnstune/fzn,
# D-0307's files), the 40 guards and 6 codes instances of bench/gap (flatten.sh's files and /cluster's codes), and the
# 4 held-out instances watched (D-0315: auto lost their only incumbent with proof), D-0267's files.
# Writes under R=/cluster/arthur/baguette-results/defaults/fac: lists/{tuning,gc,watch,all}.ids, lists/families.tsv,
# lists/fzn.md5, all.jobs (ten arms, both modes, mkjobs_verdict.py's order). Links in /scratch/arthur/defaults/fzn/fac.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
R=/cluster/arthur/baguette-results/defaults/fac
F=/scratch/arthur/defaults/fzn/fac
TUN=/scratch/arthur/lnstune/fzn
GAPF=/scratch/arthur/gap/fzn/bag
CODES=/cluster/arthur/baguette-results/gap/codes
HELD=/scratch/arthur/compare2/fzn
mkdir -p "$R/lists" "$F"
: > "$R/lists/tuning.ids"
grep -v '^#' "$ROOT/bench/tuning/set.lst" | cut -f1 | while read -r i; do
  if [ -s "$TUN/$i.baguette.fzn" ]; then
    echo "$i" >> "$R/lists/tuning.ids"
    ln -sf "$TUN/$i.baguette.fzn" "$F/$i.baguette.fzn"
  fi
done
{ grep -v '^#' "$ROOT/bench/gap/guard.lst" | cut -f1; grep -v '^#' "$ROOT/bench/gap/codes.lst" | cut -f1; } > "$R/lists/gc.ids"
grep -v '^#' "$ROOT/bench/gap/guard.lst" | cut -f1 | while read -r i; do ln -sf "$GAPF/$i.fzn" "$F/$i.baguette.fzn"; done
grep -v '^#' "$ROOT/bench/gap/codes.lst" | cut -f1 | while read -r i; do ln -sf "$CODES/$i.fzn" "$F/$i.baguette.fzn"; done
printf '%s\n' 2020_hoist-benchmark-for-minizinc_PU_2_8_1 2024_hoist-benchmark_PU_2_8_4 2024_portal_small_3 \
  2026_orthorio_challenge_03 > "$R/lists/watch.ids"
while read -r i; do ln -sf "$HELD/$i.baguette.fzn" "$F/$i.baguette.fzn"; done < "$R/lists/watch.ids"
# An instance in two lists (a guard drawn into the tuning set) runs once.
cat "$R/lists/tuning.ids" "$R/lists/gc.ids" "$R/lists/watch.ids" | awk '!seen[$0]++' > "$R/lists/all.ids"
{ grep -v '^#' "$ROOT/bench/tuning/set.lst" | cut -f1,2; grep -v '^#' "$ROOT/bench/gap/guard.lst" | cut -f1,2
  grep -v '^#' "$ROOT/bench/gap/codes.lst" | cut -f1,2; grep -v '^#' "$ROOT/bench/tuning/heldout.lst" | cut -f1,2; } \
  > "$R/lists/families.tsv"
( cd "$F" && md5sum -- $(sed 's/$/.baguette.fzn/' "$R/lists/all.ids") ) > "$R/lists/fzn.md5"
B=BAGUETTE_PB_BUDGET
python3 -I "$HERE/mkjobs_verdict.py" "$F" "$R/lists/all.ids" \
  alw=BAGUETTE_PB_GATE=always \
  auto=BAGUETTE_PB_GATE=auto \
  gate=BAGUETTE_PB_GATE=auto,$B=0 \
  bud=BAGUETTE_PB_GATE=always,$B=2000 \
  d1=BAGUETTE_PB_GATE=global:4:64:1,$B=2000 \
  d7=BAGUETTE_PB_GATE=global:4:64:7,$B=2000 \
  c8=BAGUETTE_PB_GATE=global:4:8:3,$B=2000 \
  c512=BAGUETTE_PB_GATE=global:4:512:3,$B=2000 \
  b500=BAGUETTE_PB_GATE=auto,$B=500 \
  b50k=BAGUETTE_PB_GATE=auto,$B=50000 > "$R/all.jobs"
echo "$(grep -c . "$R/lists/tuning.ids") tuning, $(grep -c . "$R/lists/gc.ids") guards and codes, $(grep -c . "$R/lists/watch.ids") watched; $(grep -c . "$R/all.jobs") jobs"
