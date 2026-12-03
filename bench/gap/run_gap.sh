#!/bin/bash
# bench/gap/run_gap.sh -- one pass of a baguette binary over core + guards + codes
# (M25-gap-T1, D-0316).
#
#   run_gap.sh BINARY LABEL [--proof] [--lists core,guard,codes] [--par N] [--limit S]
#              [--args "SOLVER ARGUMENTS"] [VAR=VALUE ...]
#
#   (nohup setsid bench/gap/run_gap.sh _build_release/default/bin/main.exe base-main > gap.log 2>&1 < /dev/null &)
#
# BINARY is copied to GAP_OUT/runs/LABEL/bin/main.exe and its md5 written to run.conf, so a later
# rebuild cannot change what the label measured. A label that exists is RESUMED with the binary it
# already holds, and refused if BINARY's md5 differs: take a new label for a new binary.
# VAR=VALUE pairs are exported to the solver (BAGUETTE_PB_ANALYSIS=off, ...). BAGUETTE_DIAG=1 is
# always set, with --stats.
#
# Without --proof the solver runs `--no-proof`. With --proof every finished run's proof is checked
# by veripb (GAP_CHECK_LIMIT seconds, default 900) on the run's own core and then deleted. Proofs
# go to GAP_OUT/runs/LABEL/proofs, and the pass stops before starting if /scratch has under
# 500 GB free.
#
# The node's rules (common.sh, pool.sh): N pinned cores (24), never cores 84 to 95 nor their
# siblings, one cgroup with MemoryMax=32G per run, 16 GiB of address space and --max-heap-mb 8192
# as the Challenge series, GAP_OUT/runs/LABEL/pool.pid to stop it, a refusal to start when the
# node is full. Nothing is killed by name.
#
# At the end: results.tsv (read_gap.py collect), report.txt (read_gap.py report --families), both
# copied with run.conf to GAP_KEEP/LABEL/. Compare two labels with
#   python3 -I bench/gap/read_gap.py report GAP_KEEP/NEW --prev GAP_KEEP/OLD
# Needs flatten.sh first. A core instance without a flattened file is listed in missing.txt.
set -u
. "$(dirname "$0")/common.sh"
[ $# -ge 2 ] || gap_die "usage: run_gap.sh BINARY LABEL [--proof] [--lists a,b] [--par N] [--limit S] [--args \"...\"] [VAR=VALUE ...]"
bin="$1" label="$2"
shift 2
arm=noproof lists=core,guard,codes
envs=()
while [ $# -gt 0 ]; do
  case "$1" in
    --proof) arm=proof ;;
    --lists) lists="$2"; shift ;;
    --par) GAP_PAR="$2"; shift ;;
    --limit) GAP_LIMIT="$2"; shift ;;
    --args) GAP_BAG_ARGS="$2"; shift ;;
    *=*) envs+=("$1"); export "${1?}" ;;
    *) gap_die "unknown argument $1" ;;
  esac
  shift
done
[ -x "$bin" ] || gap_die "not an executable: $bin"
dir="$GAP_OUT/runs/$label"
mkdir -p "$dir/bin" "$dir/out"
md5="$(md5sum "$bin" | cut -d' ' -f1)"
if [ -x "$dir/bin/main.exe" ]; then
  [ "$(md5sum "$dir/bin/main.exe" | cut -d' ' -f1)" = "$md5" ] || gap_die "label $label already holds another binary"
else
  cp "$bin" "$dir/bin/main.exe"
fi
if [ "$arm" = proof ]; then
  free_gb="$(df -BG --output=avail "$GAP_OUT" | tail -1 | tr -dc 0-9)"
  [ "$free_gb" -ge 500 ] || gap_die "/scratch has ${free_gb} GB free, under 500. A proof pass is not started."
fi
export GAP_BIN="$dir/bin/main.exe" GAP_PROOFS="$dir/proofs" GAP_BAG_ARGS="${GAP_BAG_ARGS:-}" GAP_LIMIT GAP_PAR
: > "$dir/jobs.tsv"
: > "$dir/missing.txt"
for l in ${lists//,/ }; do
  [ -f "$GAP_HERE/$l.lst" ] || gap_die "no list $l.lst"
  grep -v '^#' "$GAP_HERE/$l.lst" | cut -f1,6 | while IFS=$'\t' read -r id model; do
    case "$model" in
      *.fzn) fzn="$model"; [ -f "$fzn" ] || fzn="$GAP_ROOT/$model"; [ -f "$fzn" ] || fzn="$GAP_KEEP/$model" ;;
      *) fzn="$GAP_FZN/bag/$id.fzn" ;;
    esac
    if [ -s "$fzn" ]; then
      printf 'baguette\t%s\t%s\t%s\t%s\n' "$arm" "$id" "$fzn" "$dir/out"
    else
      echo "$id" >> "$dir/missing.txt"
    fi
  done
done >> "$dir/jobs.tsv"
{
  echo "label=$label"
  echo "date=$(date -Is)"
  echo "binary=$bin"
  echo "binary_md5=$md5"
  echo "commit=$(git -C "$GAP_ROOT" rev-parse HEAD 2>/dev/null)"
  echo "arm=$arm"
  echo "lists=$lists"
  echo "limit=$GAP_LIMIT"
  echo "par=$GAP_PAR"
  echo "args=$GAP_BAG_ARGS"
  echo "env=${envs[*]:-}"
  echo "mem=MemoryMax=$GAP_MEM, ulimit -v $GAP_VMEM_KB, --max-heap-mb $GAP_HEAP_MB"
  echo "host=$(hostname)"
  echo "jobs=$(grep -c . "$dir/jobs.tsv")"
  echo "missing=$(grep -c . "$dir/missing.txt")"
} > "$dir/run.conf"
"$GAP_HERE/pool.sh" "$dir/jobs.tsv" "$GAP_PAR" "$dir" || exit $?
python3 -I "$GAP_HERE/read_gap.py" collect "$dir/jobs.tsv" "$dir/results.tsv" --limit "$GAP_LIMIT"
python3 -I "$GAP_HERE/read_gap.py" report "$dir" --limit "$GAP_LIMIT" --families > "$dir/report.txt"
[ "$arm" = proof ] && rmdir "$dir/proofs" 2>/dev/null
if [ "${GAP_PUBLISH:-1}" = 1 ]; then
  mkdir -p "$GAP_KEEP/$label"
  cp "$dir/results.tsv" "$dir/report.txt" "$dir/run.conf" "$dir/pool.log" "$dir/cores.txt" "$GAP_KEEP/$label/"
fi
tail -12 "$dir/report.txt" | grep -E '^(core|guard|codes):'
