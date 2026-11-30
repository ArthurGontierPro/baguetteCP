#!/usr/bin/env bash
# D-0275: the trail-census probe of commit C into bin/probe-TAG.exe. The probe is D-0273's
# (bench/refused/memprobe.patch adapted: /cluster/arthur/baguette-results/instances/scripts/
# memprobe_head2.patch and memprobe_stopnode.ml) plus census.patch (this directory): the trail
# walked entry by entry, by part and by propagator, BAGUETTE_MEMPROBE_AT_NODE=N (probe at node N,
# then exit) and the Combine summand-run scan. Never committed to lib/ or bin/.
# usage: build_probe.sh COMMIT TAG      (worktree /scratch/arthur/wt-reasons-probe, detached)
set -eu
D=$(cd "$(dirname "$0")" && pwd)
C=$1; TAG=$2
W=/scratch/arthur/reasons-work
S=/cluster/arthur/baguette-results/instances/scripts
P=/scratch/arthur/wt-reasons-probe
cd $P
git checkout -q -- .
rm -f lib/proof/memprobe.ml
git checkout -q --detach $C
patch -p1 -F3 < $S/memprobe_head2.patch > $W/build_probe_$TAG.log
cp $S/memprobe_stopnode.ml lib/proof/memprobe.ml
patch -p1 < $D/census.patch >> $W/build_probe_$TAG.log
eval "$(opam env --switch=baguette)"
dune build --root . --profile release --build-dir _build_release bin/main.exe >> $W/build_probe_$TAG.log 2>&1
cp _build_release/default/bin/main.exe $W/bin/probe-$TAG.exe
chmod u+w $W/bin/probe-$TAG.exe
md5sum $W/bin/probe-$TAG.exe
