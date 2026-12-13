#!/bin/bash
# D-0385 (agent-amorows): the job of the seeded campaign `amorows`, D-0381's minimise_job.sh unchanged (relearn_job.sh of
# D-0371). D-0371's header:
# the job of the campaigns `relearn` (the prefilter, the pilot and the seeded campaign of the
# learning settings under `C'`). nogoods_job.sh (D-0343) with one difference: the counters file also keeps the lines
# `pb-capped` (rows refused by BAGUETTE_PB_PROPAGATE_MAX), `pb-rows` (the single analysis's rows) and, under
# BAGUETTE_DIAG=1, `diag: pb`, `diag: minimise` and `diag: lbd` (the give-ups by BAGUETTE_PB_MAX_TERMS, what the
# minimisation removed), which the stderr tail does not reach. Copied to the campaign's tools/ by relearn_launch.sh.
# It writes its own PID to $C/out/NAME.pid first (seed_job.sh's rule: cleaning up is by that file, never by a name).
# The rest is nogoods_job.sh's:
#   job.sh NAME ENV FLAGS FZN        (ENV comma-separated or "-", FLAGS with ';' for spaces)
# C (the campaign directory), BIN and TOOLS come from the environment. TL s (default 300), --stats
# --max-heap-mb 8192, own scope MemoryMax=32G, timeout TL+120, perf stat for the instructions. stdout goes
# through stamp.py (NAME.sols: the time and the objective of each solution). With --proof the proof is checked
# by veripb (timeout 3600, MemoryMax=64G) when the run gave a complete answer, and deleted after the check,
# except when the checker REJECTED it (kept, and ALARM written, which stops the scheduler). A per-run lock: a
# second scheduler on the same list skips the run.
VERIPB=/users/grad/arthur/.cargo/bin/veripb
TL=${TL:-300}
N=$1; E=$2; F=${3//;/ }; Z=$4
# the campaign directory must be absolute and under /scratch/arthur/cdcl: this script deletes proofs in it
case "$C" in /scratch/arthur/cdcl/?*) ;; *) echo "job.sh: C=$C is not under /scratch/arthur/cdcl" >&2; exit 2 ;; esac
mkdir -p $C/out $C/proofs
echo $$ > "$C/out/$N.pid"
o=$C/out/$N
[ -f $o.done ] && exit 0
mkdir $o.lock 2>/dev/null || exit 0
OBJ=$(grep -m1 '^solve' $Z | sed -n 's/.*\(minimize\|maximize\) \([A-Za-z0-9_]*\) *;.*/\2/p')
[ -z "$OBJ" ] && OBJ=-
uptime > $o.load
[ "$E" = "-" ] && E=""
[ "$F" = "-" ] && F=""
E="BAGUETTE_CDCL_STATS=1 ${E//,/ }"
PF=""
if [[ " $F " == *" --proof "* ]]; then F=${F//--proof/}; PF="--proof $C/proofs/$N"; fi
env $E systemd-run --user --scope -q -p MemoryMax=32G \
  perf stat -e instructions:u -x, -o $o.perf \
  /usr/bin/time -f 'TIME %e %M' -o $o.time \
  timeout $((TL + 120)) $BIN $F $PF --stats --max-heap-mb 8192 --time-limit $TL $Z 2> $o.stderr | python3 -u $TOOLS/stamp.py $o.sols $OBJ > $o.stdout
echo ${PIPESTATUS[0]} > $o.exit
if [ -n "$PF" ]; then
  P=$C/proofs/$N
  stat -c %s $P.pbp 2>/dev/null > $o.pbpsize
  stat -c %s $P.opb 2>/dev/null > $o.opbsize
  if grep -q -E '^(==========|=====UNSATISFIABLE=====)$' $o.stdout || { [ "$OBJ" = "-" ] && grep -q '^----------$' $o.stdout; }; then
    systemd-run --user --scope -q -p MemoryMax=64G /usr/bin/time -f 'VTIME %e %M' -o $o.vtime \
      timeout 3600 $VERIPB $P.opb $P.pbp > $o.veripb 2>&1; echo "exit $?" >> $o.veripb
  fi
  if [ -s $o.veripb ] && grep -q -E 'Checking error|Verification error' $o.veripb; then
    echo "$N REJECTED $(date -Is)" >> $C/ALARM
  else
    rm -f $C/proofs/$N.pbp $C/proofs/$N.opb $C/proofs/$N.opb.rows $C/proofs/$N.*.rows
  fi
fi
# the stats block is long; keep the counters analyse.py reads and the tail
grep -E '^(cdcl-stats|limit|pb-capped|pb-rows|diag: (pb|minimise|lbd) |stats: (nodes|decisions|conflicts|props|restarts|opt-lns|opt-phase|pb-learned|skipped|learned|retention|minimised|width) )' $o.stderr > $o.counters
tail -c 4000 $o.stderr > $o.stderr.tail && mv $o.stderr.tail $o.stderr
touch $o.done
rmdir $o.lock
