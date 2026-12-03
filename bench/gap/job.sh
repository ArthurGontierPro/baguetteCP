#!/bin/bash
# bench/gap/job.sh -- ONE pinned run of one solver on one flattened instance (M25-gap-T1, D-0316).
#
#   job.sh CORE SOLVER ARM ID FZN OUTDIR
#
# SOLVER is chuffed, gecode or baguette. ARM is free or fixed (the reference solvers), and for
# baguette noproof or proof. Called by pool.sh, which gives the core. Environment (common.sh):
# GAP_LIMIT, GAP_MEM, GAP_VMEM_KB, GAP_HEAP_MB, and for baguette GAP_BIN, GAP_BAG_ARGS (extra
# arguments), GAP_CHECK_LIMIT (veripb seconds, default 900) and GAP_PROOFS (a directory on
# /scratch). A proof is deleted as soon as it is checked.
#
# Writes OUTDIR/ID.out (stdout), ID.err (stderr, with the statistics) and ID.meta, one
# `key=value` per line: rc, wall, rss_kb, and for a proof run pbp_bytes, check_rc, check_s and the
# checker's verdict line. The run sits in its own cgroup (MemoryMax), under an address-space
# limit, and its solver gets the limit plus 30 s before timeout(1) kills it: the three solvers
# stop by themselves at the limit and print their statistics, which a kill would lose.
set -u
. "$(dirname "$0")/common.sh"
core="$1" solver="$2" arm="$3" id="$4" fzn="$5" out="$6"
mkdir -p "$out"
base="$out/$id"
[ -s "$base.meta" ] && exit 0
sense="$(cut -f1 "${fzn%.fzn}.sense" 2>/dev/null)"
ms=$(( GAP_LIMIT * 1000 ))
declare -a cmd
case "$solver" in
  chuffed)
    cmd=("$MZNBIN/fzn-chuffed" -s -t "$ms")
    [ "$sense" = sat ] || cmd+=(-a)
    [ "$arm" = free ] && cmd+=(-f)
    ;;
  gecode)
    cmd=("$MZNBIN/fzn-gecode" -s -time "$ms")
    [ "$sense" = sat ] || cmd+=(-a)
    [ "$arm" = free ] && cmd+=(-f)
    ;;
  baguette)
    cmd=("$GAP_BIN" --stats --time-limit "$GAP_LIMIT" --max-heap-mb "$GAP_HEAP_MB")
    if [ "$arm" = proof ]; then
      mkdir -p "$GAP_PROOFS"
      cmd+=(--proof "$GAP_PROOFS/$id")
    else
      cmd+=(--no-proof)
    fi
    # shellcheck disable=SC2206
    cmd+=(${GAP_BAG_ARGS:-})
    export BAGUETTE_DIAG=1
    ;;
  *) gap_die "unknown solver $solver" ;;
esac
cmd+=("$fzn")
t0=$(date +%s.%N)
systemd-run --user --scope -q -p MemoryMax="$GAP_MEM" -p MemorySwapMax=0 \
  bash -c 'ulimit -v "$1"; shift; exec "$@"' _ "$GAP_VMEM_KB" \
  taskset -c "$core" /usr/bin/time -f 'rss_kb=%M' -o "$base.time" \
  timeout --foreground -k 10 $(( GAP_LIMIT + 30 )) "${cmd[@]}" > "$base.out" 2> "$base.err"
rc=$?
t1=$(date +%s.%N)
{
  echo "rc=$rc"
  echo "wall=$(echo "$t1 - $t0" | bc -l | xargs printf '%.3f')"
  grep '^rss_kb=' "$base.time" 2>/dev/null || echo "rss_kb=-"
  echo "core=$core"
  if [ "$solver" = baguette ] && [ "$arm" = proof ]; then
    if [ -s "$GAP_PROOFS/$id.pbp" ]; then
      echo "pbp_bytes=$(stat -c%s "$GAP_PROOFS/$id.pbp")"
      c0=$(date +%s.%N)
      systemd-run --user --scope -q -p MemoryMax="$GAP_MEM" -p MemorySwapMax=0 \
        taskset -c "$core" timeout --foreground -k 10 "${GAP_CHECK_LIMIT:-900}" \
        "$GAP_VERIPB" "$GAP_PROOFS/$id.opb" "$GAP_PROOFS/$id.pbp" > "$base.check" 2>&1
      echo "check_rc=$?"
      c1=$(date +%s.%N)
      echo "check_s=$(echo "$c1 - $c0" | bc -l | xargs printf '%.3f')"
      echo "verdict=$(grep -a -m1 -E '^s VERIFIED|Checking error at|Verification error at' "$base.check" | tr '\t' ' ')"
    else
      echo "pbp_bytes=0"
    fi
    rm -f "$GAP_PROOFS/$id.pbp" "$GAP_PROOFS/$id.opb"
  fi
} > "$base.meta.part"
rm -f "$base.time"
mv "$base.meta.part" "$base.meta"
