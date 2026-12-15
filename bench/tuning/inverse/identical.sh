#!/bin/bash
# agent-inverse (D-0396). identical.sh BIN_A BIN_B MODELS_DIR OUT [VAR=VALUE ...]: every model solved by both
# binaries with --proof (BAGUETTE_SAT_PROOF=full), once with --fixed-search and once with the free search,
# the environment given to both; prints one line per (model, search) whose stdout, .opb or .pbp md5 differ,
# and a count. Memory cap 4 GB, 60 s a run.
set -u
A=$1; B=$2; M=$3; O=$4; shift 4
mkdir -p "$O"; n=0; d=0
for f in "$M"/*.fzn; do
  b=$(basename "$f" .fzn)
  for s in fixed free; do
    fl=(); [ $s = fixed ] && fl=(--fixed-search)
    for t in a b; do
      bin=$A; [ $t = b ] && bin=$B
      ( ulimit -v 4000000; cd "$O" && env BAGUETTE_SAT_PROOF=full "$@" timeout 60 "$bin" "${fl[@]}" --proof "$b.$s.$t" "$f" > "$b.$s.$t.out" 2> /dev/null )
    done
    n=$((n+1))
    h() { cat "$O/$b.$s.$1.out" "$O/$b.$s.$1.opb" "$O/$b.$s.$1.pbp" 2>/dev/null | md5sum | cut -c1-12; }
    if [ "$(h a)" != "$(h b)" ]; then d=$((d+1)); echo "DIFF $b $s"; fi
    rm -f "$O/$b.$s".[ab].{out,opb,pbp}
  done
done
echo "compared $n, differing $d"
