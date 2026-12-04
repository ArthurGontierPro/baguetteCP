#!/bin/bash
# D-0324 (agent-defaults): what the held-out campaign of BAGUETTE_REIF_REASON=rung needs, made once on the node
# it runs on (README.md, "D-0324").
#   rr_prep.sh HELDOUT_FZN_DIR GUARD_FZN_DIR
# HELDOUT_FZN_DIR holds <id>.baguette.fzn for the held-out set (D-0267's files: /scratch/arthur/compare2/fzn on
# fataepyc-06, /scratch/arthur/pb/fzn/heldout on fataepyc-07). GUARD_FZN_DIR holds <id>.fzn for bench/gap's
# guards (/scratch/arthur/gap/fzn/bag on fataepyc-06, flatten.sh's). The codes files are read from
# /cluster/arthur/baguette-results/gap/codes.
# Writes, under R=/cluster/arthur/baguette-results/defaults/rr: lists/heldout.ids (affected.lst), lists/gc.ids
# (guards then codes), lists/heldout.fam and lists/gc.fam (id, family), and all.jobs (the three arms, both modes).
# On the node: /scratch/arthur/defaults/fzn/rr/<id>.baguette.fzn, one link per instance, and the md5 of every
# file it points to in R/lists/fzn.md5.
set -eu
H=$1; G=$2
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
R=/cluster/arthur/baguette-results/defaults/rr
F=/scratch/arthur/defaults/fzn/rr
mkdir -p "$R/lists" "$F"
cp "$HERE/affected.lst" "$R/lists/heldout.ids"
{ grep -v '^#' "$ROOT/bench/gap/guard.lst" | cut -f1; grep -v '^#' "$ROOT/bench/gap/codes.lst" | cut -f1; } > "$R/lists/gc.ids"
grep -v '^#' "$ROOT/bench/tuning/heldout.lst" | cut -f1,2 > "$R/lists/heldout.fam"
{ grep -v '^#' "$ROOT/bench/gap/guard.lst" | cut -f1,2; grep -v '^#' "$ROOT/bench/gap/codes.lst" | cut -f1,2; } > "$R/lists/gc.fam"
while read -r i; do ln -sf "$H/$i.baguette.fzn" "$F/$i.baguette.fzn"; done < "$R/lists/heldout.ids"
grep -v '^#' "$ROOT/bench/gap/guard.lst" | cut -f1 | while read -r i; do ln -sf "$G/$i.fzn" "$F/$i.baguette.fzn"; done
grep -v '^#' "$ROOT/bench/gap/codes.lst" | cut -f1 | while read -r i; do
  ln -sf "/cluster/arthur/baguette-results/gap/codes/$i.fzn" "$F/$i.baguette.fzn"
done
cat "$R/lists/heldout.ids" "$R/lists/gc.ids" > "$R/lists/all.ids"
miss=0
while read -r i; do [ -s "$F/$i.baguette.fzn" ] || { echo "MISSING $i"; miss=1; }; done < "$R/lists/all.ids"
[ "$miss" = 0 ] || exit 1
( cd "$F" && md5sum -- $(sed 's/$/.baguette.fzn/' "$R/lists/all.ids") ) > "$R/lists/fzn.md5"
python3 -I "$ROOT/bench/tuning/pb/mkjobs_verdict.py" "$F" "$R/lists/all.ids" def=- defb=- clr=BAGUETTE_REIF_REASON=rung > "$R/all.jobs"
echo "$(grep -c . "$R/lists/all.ids") instances, $(grep -c . "$R/all.jobs") jobs"
