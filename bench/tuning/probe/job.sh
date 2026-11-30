#!/bin/bash
# D-0286 (M19-config-T17): one run, after bench/tuning/diag/job.sh (D-0283) with the binary per arm.
#   job.sh NAME BIN ENV FLAGS FZN        (ENV comma-separated, FLAGS with ';' for spaces)
# 300 s, --stats --max-heap-mb 8192, BAGUETTE_DIAG=1 BAGUETTE_PROBE_STATS=1 in every arm (the main binary
# ignores BAGUETTE_DIAG), scope MemoryMax=16G, outer timeout 420 s. With --proof, veripb (3600 s,
# MemoryMax=16G) on a complete answer, then the proof is deleted unless REJECTED (ALARM).
C=${DIAG_DIR:-/scratch/arthur/diag2}
VERIPB=/users/grad/arthur/.cargo/bin/veripb
TL=300
N=$1; BIN=$2; E=$3; F=${4//;/ }; Z=$5
mkdir -p $C/out $C/proofs
o=$C/out/$N
[ -f $o.done ] && exit 0
uptime > $o.load
E="BAGUETTE_DIAG=1 BAGUETTE_PROBE_STATS=1 ${E//,/ }"
PF=""
if [[ " $F " == *" --proof "* ]]; then F=${F//--proof/}; PF="--proof $C/proofs/$N"; fi
env $E systemd-run --user --scope -q -p MemoryMax=16G \
  perf stat -e instructions:u -x, -o $o.perf \
  /usr/bin/time -f 'TIME %e %M' -o $o.time \
  timeout $((TL + 120)) $BIN $F $PF --stats --max-heap-mb 8192 --time-limit $TL $Z > $o.stdout 2> $o.stderr
echo $? > $o.exit
if [ -n "$PF" ]; then
  P=$C/proofs/$N
  stat -c %s $P.pbp 2>/dev/null > $o.pbpsize
  stat -c %s $P.opb 2>/dev/null > $o.opbsize
  if grep -q -E '^(==========|=====UNSATISFIABLE=====)$' $o.stdout || { grep -q -- '^----------$' $o.stdout && grep -q -E '^solve[[:space:]].*satisfy' $Z; }; then
    systemd-run --user --scope -q -p MemoryMax=16G /usr/bin/time -f 'VTIME %e %M' -o $o.vtime \
      timeout 3600 $VERIPB $P.opb $P.pbp > $o.veripb 2>&1; echo "exit $?" >> $o.veripb
  fi
  if [ -s $o.veripb ] && grep -q -E 'Checking error|Verification error' $o.veripb; then
    echo "$N REJECTED $(date -Is)" >> $C/ALARM
  else
    rm -f $P.pbp $P.opb $P.opb.rows $P.*.rows
  fi
fi
touch $o.done
