#!/usr/bin/env bash
# D-0275: build_probe.sh plus the hash-consing table census: tablecensus_lib.patch (this branch) or
# tablecensus_lib_main.patch (a tree without Rows), and tablecensus_main.patch (bin/main.ml)
set -eu
C=$1; TAG=$2; LIBP=$3
W=/scratch/arthur/reasons-work
bash $W/build_probe.sh $C $TAG > /dev/null
cd /scratch/arthur/wt-reasons-probe
patch -p1 < $W/$LIBP >> $W/build_probe_$TAG.log
patch -p1 < $W/tablecensus_main.patch >> $W/build_probe_$TAG.log
eval "$(opam env --switch=baguette)"
dune build --root . --profile release --build-dir _build_release bin/main.exe >> $W/build_probe_$TAG.log 2>&1
cp _build_release/default/bin/main.exe $W/bin/probe-$TAG.exe
chmod u+w $W/bin/probe-$TAG.exe
md5sum $W/bin/probe-$TAG.exe
