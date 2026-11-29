#!/usr/bin/env bash
# D-0277: the heap-census probe (D-0273/D-0275's memprobe + census + table census) of commit C
# into bin/probe-TAG.exe, in the detached worktree /scratch/arthur/wt-hashcons-probe.
# Never committed to lib/ or bin/.  usage: build_probe.sh COMMIT TAG [EXTRA_PATCH...]
set -eu
C=$1; TAG=$2; shift 2
W=/scratch/arthur/hashcons-work
S=/cluster/arthur/baguette-results/instances/scripts
R=/cluster/arthur/baguette/bench/reasons
P=/scratch/arthur/wt-hashcons-probe
[ -d $P ] || git -C /scratch/arthur/wt-hashcons worktree add --detach $P $C > /dev/null
cd $P
git checkout -q -- .
rm -f lib/proof/memprobe.ml
git checkout -q --detach $C
L=$W/build_probe_$TAG.log
patch -p1 -F3 < $S/memprobe_head2.patch > $L
cp $S/memprobe_stopnode.ml lib/proof/memprobe.ml
patch -p1 < $R/census.patch >> $L
patch -p1 < $R/tablecensus_lib.patch >> $L
patch -p1 < $R/tablecensus_main.patch >> $L
for x in "$@"; do patch -p1 < $x >> $L; done
eval "$(opam env --switch=baguette)"
dune build --root . --profile release --build-dir _build_release bin/main.exe >> $L 2>&1
cp _build_release/default/bin/main.exe $W/bin/probe-$TAG.exe
chmod u+w $W/bin/probe-$TAG.exe
md5sum $W/bin/probe-$TAG.exe
