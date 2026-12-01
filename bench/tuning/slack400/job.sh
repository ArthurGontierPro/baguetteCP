#!/bin/bash
# D-0304 (agent-pbwake): compare5's job.sh (D-0301, agent-compare) unchanged in what it measures, with paths of its own
# and a pidfile: <out>/<name>.pid is the PID of the `timeout` that runs the solver (pidexec.sh writes it and execs,
# so no wrapper in between: a TERM to it stops the solver), <name>.vpid the same for veripb's timeout.
# Origin: after prio/tools/job.sh (D-0246) and minim/tools/job.sh (D-0241):
#   job.sh NAME ENV FLAGS FZN        (ENV comma-separated or "-", FLAGS with ';' for spaces)
# 300 s, --stats --max-heap-mb 8192, own scope MemoryMax=32G, timeout TL+120 as D-0241. With --proof the
# proof is checked by veripb (timeout 3600, MemoryMax=32G, as D-0241) when the run gave a complete answer,
# and deleted after the check, except when the checker REJECTED it (kept as evidence, and ALARM written).
C=/scratch/arthur/slack400
PIDEXEC=/cluster/arthur/baguette-results/slack400/tools/pidexec.sh
BIN=$C/bin/main.exe
VERIPB=/users/grad/arthur/.cargo/bin/veripb
TL=300
N=$1; E=$2; F=${3//;/ }; Z=$4
mkdir -p $C/out $C/proofs
o=$C/out/$N
[ -f $o.done ] && exit 0
uptime > $o.load
[ "$E" = "-" ] && E=""
E=${E//,/ }
PF=""
if [[ " $F " == *" --proof "* ]]; then F=${F//--proof/}; PF="--proof $C/proofs/$N"; fi
env $E systemd-run --user --scope -q -p MemoryMax=32G \
  perf stat -e instructions:u -x, -o $o.perf \
  /usr/bin/time -f 'TIME %e %M' -o $o.time \
  $PIDEXEC $o.pid timeout $((TL + 120)) $BIN $F $PF --stats --max-heap-mb 8192 --time-limit $TL $Z > $o.stdout 2> $o.stderr
echo $? > $o.exit
if [ -n "$PF" ]; then
  P=$C/proofs/$N
  stat -c %s $P.pbp 2>/dev/null > $o.pbpsize
  stat -c %s $P.opb 2>/dev/null > $o.opbsize
  if grep -q -E '^(==========|=====UNSATISFIABLE=====)$' $o.stdout || { grep -q -- '^----------$' $o.stdout && grep -q -E '^solve[[:space:]].*satisfy' $Z; }; then
    systemd-run --user --scope -q -p MemoryMax=32G /usr/bin/time -f 'VTIME %e %M' -o $o.vtime \
      $PIDEXEC $o.vpid timeout 3600 $VERIPB $P.opb $P.pbp > $o.veripb 2>&1; echo "exit $?" >> $o.veripb
  fi
  if [ -s $o.veripb ] && grep -q -E 'Checking error|Verification error' $o.veripb; then
    echo "$N REJECTED $(date -Is)" >> $C/ALARM
  else
    rm -f $P.pbp $P.opb $P.opb.rows $P.*.rows
  fi
fi
touch $o.done
