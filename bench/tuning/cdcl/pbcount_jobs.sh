#!/bin/bash
# D-0353 (agent-pbcount): a job list for pbcount_runner.sh at THREE BUDGETS a instance (the late regime of D-0352).
#   pbcount_jobs.sh OUTDIR MODE FZNDIR ARM:BIN:ENV ...      (ENV comma-separated, "-" for none)
# The instances: D-0350's sample (sample.lst, each budget the nodes P reached in 15 s, times 1, 3 and 6) and four
# instances outside it at their own base (hrc exp1-1-5145 and both qr72 bags 8 000, costas 16 1 200: times 1, 3, 6,
# so hrc at D-0352's 8 000 / 24 000 / 48 000). An output is OUTDIR/b<k>/<inst>.<arm>, k = 1, 3, 6.
OUT=$1; MODE=$2; F=$3; shift 3
S=${SAMPLE:-/scratch/arthur/pbcost5/sample.lst}
L="$(cat $S)
2017_hrc_exp1-1-5145 8000
H_qr72_bag_def 8000
H_qr72_bag_u1 8000
2011_costas-array_16 1200"
for k in ${MULTS:-1 3 6}; do
  echo "$L" | while read i n; do
    [ -z "$i" ] && continue
    for a in "$@"; do
      name=${a%%:*}; r=${a#*:}; b=${r%%:*}; e=${r#*:}
      echo "$OUT/b$k/$i.$name $e $b $MODE $F/$i.baguette.fzn $(( n * k ))"
    done
  done
done
