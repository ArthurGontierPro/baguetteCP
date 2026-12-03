#!/bin/bash
# build_cl.sh : the dev binary of the worktree with `clauses` as the default, without leaving the source
# changed: the constant is flipped, the binary built into _build_cl and copied to
# /scratch/arthur/reif/bin/main-cl-dev.exe, and the constant put back.
cd /scratch/arthur/wt-reif || exit 1
eval "$(opam env --switch=baguette)"
grep -q '^let reif_rows_default = Bigm$' lib/flatzinc/compile.ml || { echo "the default is not Bigm in the source"; exit 1; }
sed -i 's/^let reif_rows_default = Bigm$/let reif_rows_default = Clauses/' lib/flatzinc/compile.ml
dune build --root . --build-dir _build_cl bin/main.exe 2>&1 | head -20
sed -i 's/^let reif_rows_default = Clauses$/let reif_rows_default = Bigm/' lib/flatzinc/compile.ml
install -m 755 _build_cl/default/bin/main.exe /scratch/arthur/reif/bin/main-cl-dev.exe
md5sum /scratch/arthur/reif/bin/main-cl-dev.exe
git status --short | grep -v '^??'
