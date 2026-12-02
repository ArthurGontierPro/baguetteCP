#!/bin/bash
# M19-config-T14 (D-0309, agent-fixed, fataepyc-06). One measured run, after D-0307's cmp/tools/job.sh:
#   job.sh NAME ENV FLAGS FZN        (ENV comma-separated or "-", FLAGS with ';' for spaces)
# C (the campaign directory) and BIN come from the environment. TL s (default 300), --stats --max-heap-mb 8192,
# own scope MemoryMax=16G, timeout TL+120. stdout goes through stamp.py, which writes NAME.sols (the time and
# the objective of each solution). STUDY=1 (the study campaigns) adds BAGUETTE_DIAG=1 and keeps only the tail of
# stdout. With --proof the proof is checked by veripb (timeout 3600, MemoryMax=16G) when the run gave a complete
# answer (an optimum, UNSATISFIABLE, or a solution of a satisfaction model), and deleted after the check, except
# when the checker REJECTED it (kept as evidence, and ALARM written). The PID of this job is in the scheduler's
# JOBS.pids; the solver under it ends by its own --time-limit, or by timeout.
T=$(cd "$(dirname "$0")" && pwd)
VERIPB=/users/grad/arthur/.cargo/bin/veripb
TL=${TL:-300}
N=$1; E=$2; F=${3//;/ }; Z=$4
mkdir -p $C/out $C/proofs
o=$C/out/$N
[ -f $o.done ] && exit 0
mkdir $o.lock 2>/dev/null || exit 0   # a second scheduler on the same list (the tail, reversed) must not run it twice
OBJ=$(grep -m1 '^solve' $Z | sed -n 's/.*\(minimize\|maximize\) \([A-Za-z0-9_]*\) *;.*/\2/p')
[ -z "$OBJ" ] && OBJ=-
uptime > $o.load
[ "$E" = "-" ] && E=""
E=${E//,/ }
[ -n "$STUDY" ] && E="BAGUETTE_DIAG=1 $E"
PF=""
if [[ " $F " == *" --proof "* ]]; then F=${F//--proof/}; PF="--proof $C/proofs/$N"; fi
env $E systemd-run --user --scope -q -p MemoryMax=16G \
  perf stat -e instructions:u -x, -o $o.perf \
  /usr/bin/time -f 'TIME %e %M' -o $o.time \
  timeout $((TL + 120)) $BIN $F $PF --stats --max-heap-mb 8192 --time-limit $TL $Z 2> $o.stderr | python3 -u $T/stamp.py $o.sols $OBJ > $o.stdout
echo ${PIPESTATUS[0]} > $o.exit
if [ -n "$PF" ]; then
  P=$C/proofs/$N
  stat -c %s $P.pbp 2>/dev/null > $o.pbpsize
  stat -c %s $P.opb 2>/dev/null > $o.opbsize
  if grep -q -E '^(==========|=====UNSATISFIABLE=====)$' $o.stdout || { [ "$OBJ" = "-" ] && grep -q '^----------$' $o.stdout; }; then
    systemd-run --user --scope -q -p MemoryMax=16G /usr/bin/time -f 'VTIME %e %M' -o $o.vtime \
      timeout 3600 $VERIPB $P.opb $P.pbp > $o.veripb 2>&1; echo "exit $?" >> $o.veripb
  fi
  if [ -s $o.veripb ] && grep -q -E 'Checking error|Verification error' $o.veripb; then
    echo "$N REJECTED $(date -Is)" >> $C/ALARM
  else
    rm -f $P.pbp $P.opb $P.opb.rows $P.*.rows
  fi
fi
if [ -n "$STUDY" ]; then tail -c 20000 $o.stdout > $o.stdout.tail && mv $o.stdout.tail $o.stdout; fi
touch $o.done
rmdir $o.lock
