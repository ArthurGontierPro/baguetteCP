#!/bin/bash
# D-0362 (agent-cumrow): one run of the cumulative-row study. nogoods_job.sh's shape (bench/tuning/cdcl/) with
# the FULL stderr kept (the BAGUETTE_DIAG lines come at exit, after the --stats block that job.sh's tail cut):
#   cumrow_job.sh NAME ENV FLAGS FZN     (ENV comma-separated or "-", FLAGS with ';' for spaces)
# C (the run directory, under /scratch/arthur/cdcl), BIN and TL (default 300) come from the environment. The run
# writes its PID to $C/out/NAME.pid, runs in its own MemoryMax=32G scope under timeout TL+120. With --proof a
# complete answer's proof is checked by veripb (3600 s, 64G scope) and deleted once judged; a REJECTED proof is
# kept and named in $C/ALARM.
VERIPB=/users/grad/arthur/.cargo/bin/veripb
TL=${TL:-300}
N=$1; E=$2; F=${3//;/ }; Z=$4
case "$C" in /scratch/arthur/cdcl/?*) ;; *) echo "cumrow_job.sh: C=$C is not under /scratch/arthur/cdcl" >&2; exit 2 ;; esac
mkdir -p $C/out $C/proofs
o=$C/out/$N
[ -f $o.done ] && exit 0
echo $$ > $o.pid
uptime > $o.load
[ "$E" = "-" ] && E=""
[ "$F" = "-" ] && F=""
E="BAGUETTE_CDCL_STATS=1 ${E//,/ }"
PF=""
if [[ " $F " == *" --proof "* ]]; then F=${F//--proof/}; PF="--proof $C/proofs/$N"; fi
env $E systemd-run --user --scope -q -p MemoryMax=32G \
  /usr/bin/time -f 'TIME %e %M' -o $o.time \
  timeout $((TL + 120)) $BIN $F $PF --stats --max-heap-mb 8192 --time-limit $TL $Z 2> $o.stderr > $o.stdout
echo $? > $o.exit
if [ -n "$PF" ]; then
  P=$C/proofs/$N
  stat -c %s $P.pbp 2>/dev/null > $o.pbpsize
  if grep -q -E '^(==========|=====UNSATISFIABLE=====|----------)$' $o.stdout; then
    systemd-run --user --scope -q -p MemoryMax=64G /usr/bin/time -f 'VTIME %e %M' -o $o.vtime \
      timeout 3600 $VERIPB $P.opb $P.pbp > $o.veripb 2>&1; echo "exit $?" >> $o.veripb
  fi
  if [ -s $o.veripb ] && grep -q -E 'Checking error|Verification error' $o.veripb; then
    echo "$N REJECTED $(date -Is)" >> $C/ALARM
  else
    rm -f $P.pbp $P.opb
  fi
fi
touch $o.done
