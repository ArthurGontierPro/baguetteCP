#!/usr/bin/env bash
# D-0277: the fuzz lane's one disagreement is MiniZinc's own compile (`minizinc -c`, before any
# baguette run) failing with std::bad_alloc under the lane's `ulimit -v 4000000`. Reproduce it
# alone, twice, with the lane's solver config: no baguette binary is executed by `-c`.
W=/scratch/arthur/hashcons-work
M=$W/fuzz-out/wide-3/bad/2203_2_FLATTEN-ERROR/m.mzn
C=$W/fuzz-out/wide-2/fuzz.msc
O=$W/flatten_check; mkdir -p $O
for i in 1 2; do
  ( ulimit -v 4000000; timeout 60 /scratch/arthur/mzn/MiniZincIDE-2.10.1-x86_64-linux-gnu/bin/minizinc -c --solver $C $M -o $O/m$i.fzn --ozn $O/m$i.ozn > $O/out$i.txt 2> $O/err$i.txt; echo "rc=$?" >> $O/err$i.txt )
done
grep -h 'bad_alloc\|rc=' $O/err*.txt > $O/summary.txt
