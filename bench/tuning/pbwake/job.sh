#!/bin/bash
# D-0300 (M19-config-T16/T17 continued): one run, bench/tuning/classes/job.sh (D-0287) with the time limit and
# the proof hash as options. <out>/<name>.pid is the PID of the `timeout` that runs the solver (exec'd by
# pidexec.sh, so a TERM to it stops the solver), <name>.vpid the same for the checker.
#   job.sh NAME BIN ENV FLAGS FZN        (ENV comma-separated, FLAGS with ';' for spaces)
# --stats --max-heap-mb 8192, BAGUETTE_DIAG=1 in every arm, scope MemoryMax=16G, timeout TL + 120 s.
# TL (default 300) and HASH=1 (md5 of the .pbp, the pre-measurement's identity check) come from the
# scheduler's environment. With --proof, veripb (3600 s, MemoryMax=16G) on a complete answer, the proof deleted
# unless REJECTED; its size kept in <name>.pbpsize.
C=${PW_DIR:-/scratch/arthur/pbwake/camp}
PIDEXEC=$(dirname "$(readlink -f "$0")")/pidexec.sh
VERIPB=/users/grad/arthur/.cargo/bin/veripb
TL=${TL:-300}
N=$1; BIN=$2; E=$3; F=${4//;/ }; Z=$5
mkdir -p $C/out $C/proofs
o=$C/out/$N
[ -f $o.done ] && exit 0
uptime > $o.load
E="BAGUETTE_DIAG=1 ${E//,/ }"
PF=""
if [[ " $F " == *" --proof "* ]]; then F=${F//--proof/}; PF="--proof $C/proofs/$N"; fi
env $E systemd-run --user --scope -q -p MemoryMax=16G \
  $PIDEXEC $o.pid \
  timeout $((TL + 120)) perf stat -e instructions:u -x, -o $o.perf \
  /usr/bin/time -f 'TIME %e %M' -o $o.time \
  $BIN $F $PF --stats --max-heap-mb 8192 --time-limit $TL $Z > $o.stdout 2> $o.stderr
echo $? > $o.exit
if [ -n "$PF" ]; then
  P=$C/proofs/$N
  stat -c %s $P.pbp 2>/dev/null > $o.pbpsize
  stat -c %s $P.opb 2>/dev/null > $o.opbsize
  [ "$HASH" = 1 ] && md5sum < $P.pbp > $o.pbpmd5
  if grep -q -E '^(==========|=====UNSATISFIABLE=====)$' $o.stdout || { grep -q -- '^----------$' $o.stdout && grep -q -E '^solve[[:space:]].*satisfy' $Z; }; then
    systemd-run --user --scope -q -p MemoryMax=16G \
      $PIDEXEC $o.vpid \
      timeout 3600 /usr/bin/time -f 'VTIME %e %M' -o $o.vtime $VERIPB $P.opb $P.pbp > $o.veripb 2>&1
    echo "exit $?" >> $o.veripb
  fi
  if [ -s $o.veripb ] && grep -q -E 'Checking error|Verification error' $o.veripb; then
    echo "$N REJECTED $(date -Is)" >> $C/ALARM
  else
    rm -f $P.pbp $P.opb $P.opb.rows $P.*.rows
  fi
fi
touch $o.done
