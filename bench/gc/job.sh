#!/bin/bash
# M21-memory-T5 (D-0326). One measured run, after D-0315's bench/tuning/pb/job.sh, with the memory settings of the
# Challenge series (bench/series/run_series.sh: 16 GiB of address space, --max-heap-mb 8192, own scope MemoryMax=32G).
#   job.sh NAME ENV FLAGS FZN        (ENV comma-separated settings or "-", FLAGS with ';' for spaces)
# C (the campaign directory), BIN and TOOLS come from the environment. TL s (default 300), --stats, timeout TL+120,
# perf stat for the instructions, /usr/bin/time for the wall time, the CPU times and the peak resident set (KB).
# The arm's runtime parameters come in ENV as OCAMLRUNPARAM=... (its commas written as ':' in the job list, since
# ENV itself is comma-separated). stdout goes through stamp.py (NAME.sols: time and objective of each solution).
# With --proof the proof is written under $C/proofs, its sizes kept, its md5 taken when the run gave a complete
# answer (the check that a setting does not change the proof's bytes), or always under ALWAYS_MD5=1 (the node-limit
# runs of determinism.sh), then deleted. No veripb here.
TL=${TL:-300}
N=$1; E=$2; F=${3//;/ }; Z=$4
mkdir -p "$C/out" "$C/proofs"
o=$C/out/$N
[ -f "$o.done" ] && exit 0
mkdir "$o.lock" 2> /dev/null || exit 0
STAMP=$TOOLS/stamp.py
[ -f "$STAMP" ] || STAMP=$TOOLS/../tuning/pb/stamp.py
OBJ=$(grep -m1 '^solve' "$Z" | sed -n 's/.*\(minimize\|maximize\) \([A-Za-z0-9_]*\) *;.*/\2/p')
[ -z "$OBJ" ] && OBJ=-
uptime > "$o.load"
[ "$E" = "-" ] && E=""
E=${E//,/ }
E=${E//:/,}
PF=""
if [[ " $F " == *" --proof "* ]]; then F=${F//--proof/}; PF="--proof $C/proofs/$N"; fi
(
  ulimit -v 16777216
  # shellcheck disable=SC2086
  env $E systemd-run --user --scope -q -p MemoryMax=32G \
    perf stat -e instructions:u -x, -o "$o.perf" \
    /usr/bin/time -f 'TIME %e %U %S %M' -o "$o.time" \
    timeout $((TL + 120)) "$BIN" $F $PF --stats --max-heap-mb 8192 --time-limit "$TL" "$Z" 2> "$o.stderr" \
    | python3 -u "$STAMP" "$o.sols" "$OBJ" > "$o.stdout"
  echo "${PIPESTATUS[0]}" > "$o.exit"
)
if [ -n "$PF" ]; then
  P=$C/proofs/$N
  stat -c %s "$P.pbp" 2> /dev/null > "$o.pbpsize"
  stat -c %s "$P.opb" 2> /dev/null > "$o.opbsize"
  if [ -n "$ALWAYS_MD5" ] || grep -q -E '^(==========|=====UNSATISFIABLE=====)$' "$o.stdout" || { [ "$OBJ" = "-" ] && grep -q '^----------$' "$o.stdout"; }; then
    md5sum "$P.pbp" "$P.opb" 2> /dev/null | cut -d' ' -f1 | tr '\n' ' ' > "$o.pbpmd5"
  fi
  rm -f "$P.pbp" "$P.opb" "$P.opb.rows" "$P".*.rows
fi
touch "$o.done"
rmdir "$o.lock"
