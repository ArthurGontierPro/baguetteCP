#!/bin/bash
# agent-proofcost (D-0384). amocheck.sh OUT BIN LIST: each instance at its node budget, default rows (A) and
# BAGUETTE_ALLDIFF_ROWS=amo (B), at the same time, proofs KEPT and checked by veripb 3.0.2 (3 600 s, MemoryMax=64G);
# OUT/<id>.<A|B>.chk = "vrc=.. secs=.. last verdict line". Proofs deleted once checked.
set -u
OUT=$1; BIN=$2; LIST=$3; S=/cluster/arthur/baguette-results/proofcost/scripts
mkdir -p "$OUT"; echo $$ > "$OUT/pid"
. "$S/checker.sh"; baguette_resolve_veripb || exit 1
export OUT BIN S VERIPB
awk -F'\t' '{print $1, $4}' "$LIST" | xargs -P 8 -L 1 bash -c 'id=$0; n=$1
  one() { side=$1; shift; p=$OUT/$id.$side
    KEEP=1 $S/run1.sh $BIN /scratch/arthur/proofcost/inst/$id.fzn $p proof 1200 BAGUETTE_NODE_LIMIT=$n "$@" > /dev/null
    t0=$(date +%s)
    timeout -k 30 3600 systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 $VERIPB $p.opb $p.pbp > $p.vp 2>&1
    vrc=$?
    echo "vrc=$vrc secs=$(( $(date +%s) - t0 )) $(grep "^s \|Checking error\|Verification error" $p.vp | tail -1)" > $p.chk
    rm -f $p.opb $p.pbp
  }
  one A & one B BAGUETTE_ALLDIFF_ROWS=amo & wait'
touch "$OUT/DONE"
