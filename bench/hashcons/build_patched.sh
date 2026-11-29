#!/usr/bin/env bash
# D-0277: release build of commit C plus patches into bin/main-TAG.exe (probe worktree).
# usage: build_patched.sh COMMIT TAG [PATCH...]
set -eu
C=$1; TAG=$2; shift 2
W=/scratch/arthur/hashcons-work
P=/scratch/arthur/wt-hashcons-probe
cd $P
git checkout -q -- .
rm -f lib/proof/memprobe.ml
git checkout -q --detach $C
L=$W/build_$TAG.log
: > $L
for x in "$@"; do patch -p1 < $x >> $L; done
eval "$(opam env --switch=baguette)"
dune build --root . --profile release --build-dir _build_release bin/main.exe >> $L 2>&1
cp _build_release/default/bin/main.exe $W/bin/main-$TAG.exe
chmod u+w $W/bin/main-$TAG.exe
md5sum $W/bin/main-$TAG.exe
