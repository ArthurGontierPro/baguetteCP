#!/bin/bash
# agent-amorows (D-0385). selmeasure.sh OUT BIN LIST PAR: each line "id fzn nodes" of LIST solved with proof at the node
# budget `nodes` twice AT THE SAME TIME, A with BAGUETTE_ALLDIFF_ROWS unset (the default `auto`) and B with =amo, under
# the series' flags (--stats --max-heap-mb 8192, 16 GiB address space, MemoryMax=32G, 1 200 s); then both proofs checked
# AT THE SAME TIME by veripb 3.0.2 (3 600 s, its own MemoryMax=64G scope). OUT/<id>.<A|B>.sum: rc wall user rss nodes
# pbp/opb bytes, md5 of stdout; OUT/<id>.<A|B>.chk: vrc, check seconds, peak RSS, last verdict line. Proofs deleted
# once checked; a rejected one (veripb rc 1 with "Checking error"/"Verification error") is kept.
set -u
OUT=$1; BIN=$2; LIST=$3; PAR=$4
mkdir -p "$OUT"; echo $$ > "$OUT/pid"
. /cluster/arthur/baguette/scripts/checker.sh; baguette_resolve_veripb || exit 1
export OUT BIN VERIPB
xargs -P "$PAR" -L 1 bash -c 'id=$0; fzn=$1; n=$2
  solve() { side=$1; shift; p=$OUT/$id.$side
    rm -f $p.out $p.err $p.opb $p.pbp $p.time
    ( ulimit -v 16777216; exec systemd-run --user --scope -q -p MemoryMax=32G /usr/bin/time -v -o $p.time \
        env BAGUETTE_NODE_LIMIT=$n "$@" timeout -k 30 1200 $BIN --stats --max-heap-mb 8192 --proof $p $fzn ) > $p.out 2> $p.err
    rc=$?
    w=$(awk -F": " "/Elapsed/{print \$2}" $p.time); u=$(awk -F": " "/User time/{print \$2}" $p.time)
    m=$(awk -F": " "/Maximum resident/{print \$2}" $p.time); nd=$(awk "/^stats: nodes /{print \$3; exit}" $p.err)
    pb=$(stat -c%s $p.pbp 2>/dev/null || echo 0); ob=$(stat -c%s $p.opb 2>/dev/null || echo 0)
    echo "rc=$rc wall=$w user=$u rss_kb=$m nodes=$nd pbp_bytes=$pb opb_bytes=$ob md5_out=$(md5sum < $p.out | cut -c1-12)" > $p.sum
  }
  check() { side=$1; p=$OUT/$id.$side
    if [ ! -s $p.pbp ]; then echo "vrc=- secs=0 rss_kb=0 no proof" > $p.chk; return; fi
    t0=$(date +%s.%N)
    timeout -k 30 3600 systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 /usr/bin/time -f "%M" -o $p.vrss $VERIPB $p.opb $p.pbp > $p.vp 2>&1
    vrc=$?; t1=$(date +%s.%N)
    echo "vrc=$vrc secs=$(echo "$t1 - $t0" | bc) rss_kb=$(tail -1 $p.vrss 2>/dev/null) $(grep -E "^s |Checking error|Verification error" $p.vp | tail -1)" > $p.chk
    if grep -qE "Checking error|Verification error" $p.vp; then touch $OUT/ALARM; else rm -f $p.opb $p.pbp; fi
  }
  solve A & solve B BAGUETTE_ALLDIFF_ROWS=amo & wait
  check A & check B & wait' < "$LIST"
touch "$OUT/DONE"
