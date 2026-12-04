#!/bin/bash
# M19-config-T18 (D-0315): what the verdict campaign needs on the node, made once.
#   prep_verdict.sh HELDOUT.lst
# Writes under /cluster/arthur/baguette-results/pb: lists/heldout.ids, lists/verdict.ids (held-out then codes),
# lists/verdict-families.tsv (id, family: the held-out list's, and `codes-sum`, `codes-xor`, `codes-H` for the
# codes set). On the node it is run on, makes /scratch/arthur/pb/fzn/verdict with one link <id>.baguette.fzn per
# instance (the held-out files and the codes files), so that one job list covers both sets and the codes runs
# sit among the held-out ones in the campaign's order.
R=/cluster/arthur/baguette-results/pb
H=$1
grep -v '^#' "$H" | cut -f1 > "$R/lists/heldout.ids"
cat "$R/lists/heldout.ids" "$R/lists/codes.ids" > "$R/lists/verdict.ids"
grep -v '^#' "$H" | cut -f1,2 > "$R/lists/verdict-families.tsv"
while read -r i; do
  case $i in
    X2_*_e2) f=codes-sum ;;
    X2_*) f=codes-xor ;;
    *) f=codes-H ;;
  esac
  printf '%s\t%s\n' "$i" "$f" >> "$R/lists/verdict-families.tsv"
done < "$R/lists/codes.ids"
F=/scratch/arthur/pb/fzn
mkdir -p "$F/verdict"
while read -r i; do ln -sf "$F/heldout/$i.baguette.fzn" "$F/verdict/$i.baguette.fzn"; done < "$R/lists/heldout.ids"
while read -r i; do ln -sf "$F/codes/$i.fzn" "$F/verdict/$i.baguette.fzn"; done < "$R/lists/codes.ids"
ls "$F/verdict" | wc -l
for i in $(cat "$R/lists/verdict.ids"); do [ -s "$F/verdict/$i.baguette.fzn" ] || echo "MISSING $i"; done
