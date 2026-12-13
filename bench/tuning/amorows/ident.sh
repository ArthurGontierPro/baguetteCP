#!/bin/bash
# agent-amorows (D-0385). ident.sh BIN LIST OUT PAR NODES TIMEOUT: each .fzn of LIST under BIN with
# BAGUETTE_ALLDIFF_ROWS unset (A, the default `auto`) and =amo (B), both modes (noproof, proof), at the node
# budget NODES, the two sides of a mode at the same time. Writes OUT/<id>.<A|B>.<mode>.{out,err} and
# OUT/<id>.<mode>.cmp = "same|DIFF stdout=.. search=.." where search compares the search counters of --stats
# (nodes decisions conflicts maxdepth exhausted skipped learned restarts pb-tried pb-learned pb-steps minimised
# glob-prune cls-prune pb-prune pb-inst). Proofs written to OUT and deleted at once.
set -u
BIN=$1; LIST=$2; OUT=$3; PAR=$4; NODES=$5; TO=$6
mkdir -p "$OUT"; echo $$ > "$OUT/pid"
export BIN OUT NODES TO
xargs -P "$PAR" -L 1 bash -c 'f=$0; id=$(basename "$f" .fzn); id=${id%.baguette}
  one() { side=$1; mode=$2; shift 2; p=$OUT/$id.$side.$mode
    if [ "$mode" = proof ]; then pr=(--proof "$p"); else pr=(--no-proof); fi
    ( ulimit -v 16777216; exec systemd-run --user --scope -q -p MemoryMax=32G env BAGUETTE_NODE_LIMIT=$NODES "$@" \
        timeout -k 10 "$TO" "$BIN" --stats --max-heap-mb 8192 "${pr[@]}" "$f" ) > "$p.out" 2> "$p.err"
    echo $? > "$p.rc"; rm -f "$p.opb" "$p.pbp"
    grep -E "^stats: (nodes|decisions|conflicts|maxdepth|exhausted|skipped|learned|restarts|pb-tried|pb-learned|pb-steps|minimised|glob-prune|cls-prune|pb-prune|pb-inst) " "$p.err" | awk "{print \$2, \$3}" > "$p.search"
  }
  for mode in noproof proof; do
    one A $mode & one B $mode BAGUETTE_ALLDIFF_ROWS=amo & wait
    a=$OUT/$id.A.$mode; b=$OUT/$id.B.$mode
    so=same; cmp -s $a.out $b.out || so=DIFF; ss=same; cmp -s $a.search $b.search || ss=DIFF
    [ -s $a.search ] || ss=EMPTY
    echo "$so$ss" | grep -q DIFF && v=DIFF || v=same
    echo "$v stdout=$so search=$ss rcA=$(cat $a.rc) rcB=$(cat $b.rc) nodes=$(awk "/^nodes/{print \$2}" $a.search)/$(awk "/^nodes/{print \$2}" $b.search)" > $OUT/$id.$mode.cmp
  done' < "$LIST"
touch "$OUT/DONE"
