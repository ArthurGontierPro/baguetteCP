#!/bin/bash
# agent-proofcost (D-0384). heap1.sh BIN ID OUT MODE [VAR=VALUE ...]: one run without the heap budget
# (--max-heap-mb none), MemoryMax=32G, 16 GiB address space, OCAMLRUNPARAM=v=0x400 (the GC totals at exit).
bin=$1; id=$2; out=$3; mode=$4; shift 4
extra=(); pr=(--proof "$out/$id.$mode"); [ "$mode" = noproof ] && { extra=(--no-proof); pr=(); }
( ulimit -v 16777216; exec systemd-run --user --scope -q -p MemoryMax=32G /usr/bin/time -v -o "$out/$id.$mode.time" \
   env OCAMLRUNPARAM=v=0x400 "$@" timeout -k 30 1200 "$bin" --stats "${extra[@]}" --max-heap-mb none "${pr[@]}" /scratch/arthur/proofcost/inst/$id.fzn ) > "$out/$id.$mode.out" 2> "$out/$id.$mode.err"
echo "rc=$?" >> "$out/$id.$mode.time"
[ -e "$out/$id.$mode.pbp" ] && { ls -l "$out/$id.$mode.pbp" "$out/$id.$mode.opb" > "$out/$id.$mode.ls"; wc -l < "$out/$id.$mode.pbp" >> "$out/$id.$mode.ls"; }
