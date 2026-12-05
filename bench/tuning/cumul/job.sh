#!/bin/bash
# M25-gap-T3 (D-0321, D-0322, agent-cumul). One measured run on ONE core, after bench/tuning/pb/job.sh:
#   job.sh CORE NAME ENV FLAGS FZN     (ENV comma-separated or "-", FLAGS with ';' for spaces)
# C (the campaign directory), BIN and PBTOOLS (bench/tuning/pb, for stamp.py) come from the environment.
# TL s (default 300), --stats --max-heap-mb 8192, BAGUETTE_DIAG=1, own scope MemoryMax=32G, timeout TL+120,
# perf stat for the instructions. stdout goes through stamp.py (NAME.sols: the time and the objective of
# each solution) and only its tail is kept. With --proof the proof is checked by veripb (timeout CHECKTL,
# default 1800, MemoryMax=64G, same core) when the run gave a complete answer, and deleted after the check,
# except when the checker REJECTED it (kept, and ALARM written, which stops the pool).
VERIPB=/users/grad/arthur/.cargo/bin/veripb
TL=${TL:-300}
CORE=$1; N=$2; E=$3; F=${4//;/ }; Z=$5
mkdir -p "$C/out" "$C/proofs"
o="$C/out/$N"
[ -f "$o.done" ] && exit 0
OBJ=$(grep -m1 '^solve' "$Z" | sed -n 's/.*\(minimize\|maximize\) \([A-Za-z0-9_]*\) *;.*/\2/p')
[ -z "$OBJ" ] && OBJ=-
cut -d' ' -f1-3 /proc/loadavg > "$o.load"
[ "$E" = "-" ] && E=""
E="BAGUETTE_DIAG=1 ${E//,/ }"
PF=""
if [[ " $F " == *" --proof "* ]]; then F=${F//--proof/}; PF="--proof $C/proofs/$N"; fi
env $E systemd-run --user --scope -q -p MemoryMax=32G \
  taskset -c "$CORE" perf stat -e instructions:u -x, -o "$o.perf" \
  /usr/bin/time -f 'TIME %e %M' -o "$o.time" \
  timeout $((TL + 120)) "$BIN" $F $PF --stats --max-heap-mb 8192 --time-limit "$TL" "$Z" 2> "$o.stderr" \
  | python3 -u "$PBTOOLS/stamp.py" "$o.sols" "$OBJ" > "$o.stdout"
echo "${PIPESTATUS[0]}" > "$o.exit"
if [ -n "$PF" ]; then
  P="$C/proofs/$N"
  stat -c %s "$P.pbp" 2>/dev/null > "$o.pbpsize"
  stat -c %s "$P.opb" 2>/dev/null > "$o.opbsize"
  if grep -q -E '^(==========|=====UNSATISFIABLE=====)$' "$o.stdout" || { [ "$OBJ" = "-" ] && grep -q '^----------$' "$o.stdout"; }; then
    systemd-run --user --scope -q -p MemoryMax=64G taskset -c "$CORE" /usr/bin/time -f 'VTIME %e %M' -o "$o.vtime" \
      timeout "${CHECKTL:-1800}" "$VERIPB" "$P.opb" "$P.pbp" > "$o.veripb" 2>&1; echo "exit $?" >> "$o.veripb"
  fi
  if [ -s "$o.veripb" ] && grep -q -E 'Checking error|Verification error' "$o.veripb"; then
    echo "$N REJECTED $(date -Is)" >> "$C/ALARM"
  else
    rm -f "$C/proofs/$N.pbp" "$C/proofs/$N.opb" "$C/proofs/$N.opb.rows" "$C/proofs/$N".*.rows
  fi
fi
tail -c 20000 "$o.stdout" > "$o.stdout.tail" && mv "$o.stdout.tail" "$o.stdout"
touch "$o.done"
