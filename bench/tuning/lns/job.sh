#!/bin/bash
# bench/tuning/lns/job.sh -- ONE pinned run of baguette for the guide's comparisons (M19-config-T20, D-0320).
#
#   job.sh CORE NAME ENV MODE FZN OUTDIR
#
# NAME names the outputs. ENV is a comma-separated list of VAR=VALUE or "-". MODE is N (--no-proof)
# or P (a proof, checked by veripb when the run gave a complete answer, then deleted, and kept only
# when the checker REJECTED it, with a line in OUTDIR/../ALARM). Environment: LNS_BIN (the binary),
# LNS_LIMIT (seconds, default 300), LNS_PROOFS (a directory under /scratch/arthur/lns, absolute).
#
# The settings are the Challenge series' and bench/gap's: one core (taskset), its own cgroup with
# MemoryMax=32G (the checker 64G), 16 GiB of address space, --max-heap-mb 8192, --stats,
# BAGUETTE_DIAG=1. The solver gets the limit plus 60 s before timeout(1) stops it.
#
# Writes NAME.out (stdout), NAME.err (stderr with the statistics and the diag lines), NAME.sols
# (stamp.py: the time of each solution) and NAME.meta (key=value: rc, wall, rss_kb, core, load, and
# for a proof run pbp_bytes, check_rc, check_s, verdict). NAME.meta is written last, by a rename.
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
core="$1" name="$2" envs="$3" mode="$4" fzn="$5" out="$6"
BIN="${LNS_BIN:?LNS_BIN is not set}"
LIMIT="${LNS_LIMIT:-300}"
VERIPB="${LNS_VERIPB:-$HOME/.cargo/bin/veripb}"
mkdir -p "$out"
base="$out/$name"
[ -s "$base.meta" ] && exit 0
[ "$envs" = "-" ] && envs=""
declare -a ev=(BAGUETTE_DIAG=1)
for e in ${envs//,/ }; do ev+=("$e"); done
declare -a cmd=("$BIN" --stats --time-limit "$LIMIT" --max-heap-mb 8192)
proof=""
if [ "$mode" = P ]; then
  case "${LNS_PROOFS:-}" in
    /scratch/arthur/lns/*) ;;
    *) echo "job.sh: LNS_PROOFS must be an absolute path under /scratch/arthur/lns" >&2; exit 2 ;;
  esac
  mkdir -p "$LNS_PROOFS"
  proof="$LNS_PROOFS/$name"
  cmd+=(--proof "$proof")
else
  cmd+=(--no-proof)
fi
cmd+=("$fzn")
load="$(cut -d' ' -f1 /proc/loadavg)"
t0=$(date +%s.%N)
env "${ev[@]}" systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 \
  bash -c 'ulimit -v 16777216; exec "$@"' _ \
  taskset -c "$core" /usr/bin/time -f 'rss_kb=%M' -o "$base.time" \
  timeout --foreground -k 10 $(( LIMIT + 60 )) "${cmd[@]}" 2> "$base.err" \
  | python3 -I -u "$HERE/stamp.py" "$base.sols" > "$base.out"
rc=${PIPESTATUS[0]}
t1=$(date +%s.%N)
{
  echo "rc=$rc"
  echo "wall=$(echo "$t1 - $t0" | bc -l | xargs printf '%.3f')"
  grep '^rss_kb=' "$base.time" 2>/dev/null || echo "rss_kb=-"
  echo "core=$core"
  echo "load=$load"
  if [ -n "$proof" ]; then
    if [ -s "$proof.pbp" ]; then
      echo "pbp_bytes=$(stat -c%s "$proof.pbp")"
      if grep -q -E '^(==========|=====UNSATISFIABLE=====)$' "$base.out"; then
        c0=$(date +%s.%N)
        systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
          taskset -c "$core" timeout --foreground -k 10 3600 \
          "$VERIPB" "$proof.opb" "$proof.pbp" > "$base.check" 2>&1
        echo "check_rc=$?"
        c1=$(date +%s.%N)
        echo "check_s=$(echo "$c1 - $c0" | bc -l | xargs printf '%.3f')"
        echo "verdict=$(grep -a -m1 -E '^s VERIFIED|Checking error at|Verification error at' "$base.check" | tr '\t' ' ')"
      fi
    else
      echo "pbp_bytes=0"
    fi
    if [ -s "$base.check" ] && grep -q -a -E 'Checking error at|Verification error at' "$base.check"; then
      echo "$name REJECTED $(date -Is)" >> "$out/../ALARM"
    else
      rm -f "/scratch/arthur/lns/${proof#/scratch/arthur/lns/}.pbp" "/scratch/arthur/lns/${proof#/scratch/arthur/lns/}.opb"
    fi
  fi
} > "$base.meta.part"
rm -f "$base.time"
mv "$base.meta.part" "$base.meta"
