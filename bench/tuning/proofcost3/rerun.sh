#!/bin/bash
# agent-proofcost3 (D-0393), after D-0391 and D-0384. rerun.sh LIST OUT BIN_OLD BIN_NEW: each instance of LIST ("id sense" per line) solved by
# both binaries at the same time with the series' settings (D-0378: --stats --max-heap-mb 8192 --proof, 1 200 s,
# 16 GiB address space, MemoryMax=32G); an answer complete by tools/compare/compare.py's classify (OPT, UNSAT, or
# SAT on a satisfaction model) is checked by VeriPB 3.0.2 (scripts/checker.sh's resolution) at 3 600 s under
# MemoryMax=64G, verdict by compare.py's verdict. Every proof is deleted once judged (a TIMEOUT's at once).
# One row per run: OUT/<id>.<old|new>.row. PAR instances at a time (2 x PAR runs). Pidfile OUT/pid.
# NEWENV (VAR=VALUE) is given to the new binary alone (D-0393).
# (D-0391) $S holds byte copies of scripts/checker.sh and tools/compare/compare.py next to these scripts.
set -u
LIST=$1; OUT=$2; OLD=$3; NEW=$4; PAR=${PAR:-36}
S=/cluster/arthur/baguette-results/proofcost3/scripts
mkdir -p "$OUT"; echo $$ > "$OUT/pid"
. "$S/checker.sh"; baguette_resolve_veripb || exit 1
export OUT OLD NEW S VERIPB INST NEWENV
grep -v '^#' "$LIST" | xargs -P "$PAR" -L 1 bash -c 'id=$0; sense=$1
  one() {
    tag=$1; bin=$2; p=$OUT/$id.$tag
    env=; [ $tag = new ] && env=${NEWENV:-}
    KEEP=1 $S/run1.sh $bin ${INST:-/scratch/arthur/proofcost3/inst}/$id.fzn $p proof 1200 $env > /dev/null
    rc=$(sed -n "s/^rc=\([0-9]*\).*/\1/p" $p.sum)
    cls=$(python3 $S/compare.py classify baguette $rc $p.out $p.err $sense - 153)
    status=$(printf "%s" "$cls" | cut -f1)
    complete=0
    case $status in OPT|UNSAT) complete=1 ;; SAT) [ "$sense" = sat ] && complete=1 ;; esac
    verdict=-; ct=-; vb=-
    if [ $complete = 1 ] && [ -s $p.pbp ] && [ -s $p.opb ]; then
      vb=$(( $(stat -c%s $p.pbp) + $(stat -c%s $p.opb) ))
      t0=$(date +%s)
      timeout -k 30 3600 systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 $VERIPB $p.opb $p.pbp > $p.vp 2>&1
      vrc=$?
      ct=$(( $(date +%s) - t0 ))
      verdict=$(python3 $S/compare.py verdict $vrc $p.vp $status - | cut -f1)
    fi
    rm -f $p.opb $p.pbp
    printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\n" "$id" "$tag" "$status" "$verdict" "$ct" "$vb" "$(cat $p.sum)" > $p.row
  }
  one old $OLD & one new $NEW & wait'
touch "$OUT/DONE"
