#!/bin/bash
# M11-complexity-T22 (D-0311). Regenerate ONE proof at the series settings and count its lines.
#   gen.sh NAME TAG BIN [VAR=VALUE ...]
# NAME is the series' instance name (the flattened file is $W/fzn/NAME.baguette.fzn), TAG names
# the configuration (the output is $W/run/TAG/NAME.*), BIN the solver, and the VAR=VALUE words are
# exported for the solver alone (the candidate switches). Settings of D-0310: 1 200 s, 16 GiB of
# address space, --max-heap-mb 8192, MemoryMax=32G (SOLVE_TIMEOUT=300 in the environment gives the
# tuning set's limit). Pinned to $CPU (pool.sh). Writes
# NAME.out, NAME.err, NAME.gen (rc, wall seconds, sizes, the binary's md5), NAME.kinds (kinds.awk).
set -u
W=/scratch/arthur/check
HERE="$(cd "$(dirname "$0")" && pwd)"
name="$1"; tag="$2"; bin="$3"; shift 3
D="$W/run/$tag"; mkdir -p "$D"
L="$D/$name"
fzn="$W/fzn/$name.baguette.fzn"
[ -f "$fzn" ] || { echo "no $fzn" > "$L.gen"; exit 1; }
# the space floor: no proof starts under 1 000 GB free
while [ "$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)" -lt 1000 ]; do sleep 60; done
start=$(date +%s.%N)
(
  for kv in "$@"; do export "$kv"; done
  ulimit -v 16777216
  exec timeout -k 30 "${SOLVE_TIMEOUT:-1200}" systemd-run --user --scope -q -p MemoryMax=32G \
    taskset -c "${CPU:-100}" "$bin" --stats --max-heap-mb 8192 --proof "$L" "$fzn"
) > "$L.out" 2> "$L.err"
rc=$?
end=$(date +%s.%N)
{
  echo "rc=$rc"
  echo "wall=$(echo "$end - $start" | bc)"
  echo "bin_md5=$(md5sum < "$bin" | cut -d' ' -f1)"
  echo "env=$*"
  echo "opb_bytes=$(stat -c%s "$L.opb" 2> /dev/null || echo 0)"
  echo "pbp_bytes=$(stat -c%s "$L.pbp" 2> /dev/null || echo 0)"
  echo "status=$(grep -c '^==========' "$L.out") complete, $(grep -c '^----------' "$L.out") solutions, $(grep -c '=====UNSATISFIABLE' "$L.out") unsat"
} > "$L.gen"
[ -f "$L.pbp" ] && LC_ALL=C mawk -f "$HERE/kinds.awk" "$L.pbp" > "$L.kinds"
exit 0
