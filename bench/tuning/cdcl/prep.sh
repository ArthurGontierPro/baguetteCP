#!/bin/bash
# M19-config-T23 (D-0328): the instance lists and the flattened files of the campaigns, made once on fataepyc-06.
#   prep.sh REPO
# Writes /cluster/arthur/baguette-results/cdcl/lists/:
#   tune.ids       the tuning set's instances with a flattened file (/scratch/arthur/lnstune/fzn, D-0307's, 173),
#                  the guards of bench/gap/guard.lst not already there, the codes of bench/gap/codes.lst, and QR48 f3
#                  (D-0207's `qr3.b.fzn`), the D-0219 named instances among them;
#   named.ids      the six instances D-0219 and D-0224 name (flowshop-workers ex6, tpp 7_5_30_1, nside EASY_200_50,
#                  rotating-workforce e-80, QR48 f3, costas 14);
#   heldout.ids    bench/tuning/heldout.lst's 400;
#   families.tsv   id, family, set (tuning, guard, codes, heldout).
# and one link /scratch/arthur/cdcl/fzn/all/<id>.baguette.fzn per instance. The held-out files are D-0315's (the
# 400 flattened on 2026-11-28 with the mznlib of 2026-11-27, which has not changed since), copied from fataepyc-07.
R=${1:-.}
L=/cluster/arthur/baguette-results/cdcl/lists
F=/scratch/arthur/cdcl/fzn/all
mkdir -p $L $F
: > $L/families.tsv
: > $L/tune.ids
grep -v '^#' $R/bench/tuning/set.lst | while IFS=$'\t' read -r id fam ed tier; do
  if [ -s /scratch/arthur/lnstune/fzn/$id.baguette.fzn ]; then
    ln -sf /scratch/arthur/lnstune/fzn/$id.baguette.fzn $F/$id.baguette.fzn
    echo $id >> $L/tune.ids; printf '%s\t%s\ttuning\n' $id $fam >> $L/families.tsv
  fi
done
grep -v '^#' $R/bench/gap/guard.lst | while IFS=$'\t' read -r id fam rest; do
  if ! grep -qx "$id" $L/tune.ids; then
    ln -sf /scratch/arthur/gap/fzn/bag/$id.fzn $F/$id.baguette.fzn
    echo $id >> $L/tune.ids; printf '%s\t%s\tguard\n' $id $fam >> $L/families.tsv
  else
    sed -i "s/^$id\t\(.*\)\ttuning$/$id\t\1\ttuning+guard/" $L/families.tsv
  fi
done
grep -v '^#' $R/bench/gap/codes.lst | while IFS=$'\t' read -r id fam rest; do
  ln -sf /cluster/arthur/baguette-results/gap/codes/$id.fzn $F/$id.baguette.fzn
  echo $id >> $L/tune.ids; printf '%s\tcodes\tcodes\n' $id >> $L/families.tsv
done
ln -sf /cluster/arthur/baguette-results/pernode2/fzn/qr3.b.fzn $F/qr48_f3.baguette.fzn
echo qr48_f3 >> $L/tune.ids; printf 'qr48_f3\tcodes\tnamed\n' >> $L/families.tsv
printf '%s\n' 2021_flowshop-workers_5stat_ex6 2012_tpp_tpp_7_5_30_1 2019_nside_EASY_200_50 \
  2022_rotating-workforce-scheduling_rws-instance-e-80-s-1 qr48_f3 2011_costas-array_14 > $L/named.ids
grep -v '^#' $R/bench/tuning/heldout.lst | cut -f1 > $L/heldout.ids
grep -v '^#' $R/bench/tuning/heldout.lst | while IFS=$'\t' read -r id fam rest; do
  printf '%s\t%s\theldout\n' $id $fam >> $L/families.tsv
  ln -sf /scratch/arthur/cdcl/fzn/heldout/$id.baguette.fzn $F/$id.baguette.fzn
done
wc -l $L/*.ids
for i in $(cat $L/tune.ids $L/named.ids); do [ -s $F/$i.baguette.fzn ] || echo "MISSING $i"; done
