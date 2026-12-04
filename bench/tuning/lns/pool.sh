#!/bin/bash
# bench/tuning/lns/pool.sh -- run a job file on N pinned cores (M19-config-T20, D-0320; after
# bench/gap/pool.sh, D-0316).
#
#   (setsid nohup bench/tuning/lns/pool.sh JOBS N DIR > DIR.log 2>&1 < /dev/null &)
#
# JOBS has one job per line, `NAME<TAB>ENV<TAB>MODE<TAB>FZN`, the arguments of job.sh between the
# core and the output directory, which is DIR/out. N workers each own one core for the whole pass
# (bench/gap/pick_cores.py chooses the idlest, never cores 84 to 95 nor their siblings) and take the
# next line of JOBS under a lock, so no core runs two jobs and the arms of one instance, adjacent in
# JOBS, run at the same time under the same load.
#
# The pool is the leader of its own process group (it re-executes under `setsid --wait` when it is
# not), and job.sh keeps its solver and checker in that group. So DIR/pool.pid is a group id and
#     kill -- -"$(cat DIR/pool.pid)"
# stops this pass and nothing else on the node.
#
# Before each job a worker waits while DIR/STOP or DIR/ALARM exists (a REJECTED proof stops new
# launches), while /scratch has under 1 000 GB free, or while the proofs of this pass hold more than
# LNS_PROOF_GB (default 250) GB. It refuses to start when fewer than N cores are idle.
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
if [ "$(ps -o pgid= -p $$ | tr -d ' ')" != "$$" ]; then
  exec setsid --wait "$0" "$@"
fi
jobs="$1" n="$2" dir="$3"
mkdir -p "$dir/out"
echo $$ > "$dir/pool.pid"
rm -f "$dir/DONE"
export LNS_PROOFS="${LNS_PROOFS:-$dir/proofs}"
python3 -I "${LNS_PICK:-$HERE/../../gap/pick_cores.py}" "$n" "84-95,180-191" > "$dir/cores.txt" || {
  echo "pool: the node has fewer than $n idle cores. Not started." | tee -a "$dir/pool.log" >&2
  exit 3
}
total="$(grep -c . "$jobs")"
echo 0 > "$dir/next"
md5sum "$LNS_BIN" > "$dir/binary.md5"
echo "$(date -Is) start: $total jobs on $n cores ($(tr '\n' ' ' < "$dir/cores.txt")), limit ${LNS_LIMIT:-300}s, load $(cut -d' ' -f1-3 /proc/loadavg)" >> "$dir/pool.log"
may_go() {
  [ -e "$dir/STOP" ] && return 1
  [ -e "$dir/ALARM" ] && return 1
  local free used
  free="$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)"
  [ "$free" -ge 1000 ] || return 1
  if [ -d "$LNS_PROOFS" ]; then
    used="$(du -s -BG "$LNS_PROOFS" 2>/dev/null | cut -f1 | tr -dc 0-9)"
    [ "${used:-0}" -le "${LNS_PROOF_GB:-250}" ] || return 1
  fi
  return 0
}
worker() {
  local core="$1" k line name envs mode fzn
  while :; do
    until may_go; do
      [ -e "$dir/STOP" ] && return 0
      sleep 20
    done
    k="$(flock "$dir/next.lock" bash -c 'k=$(cat "$1"); echo $((k + 1)) > "$1"; echo $((k + 1))' _ "$dir/next")"
    [ "$k" -le "$total" ] || break
    line="$(sed -n "${k}p" "$jobs")"
    [ -n "$line" ] || continue
    IFS=$'\t' read -r name envs mode fzn <<< "$line"
    "$HERE/job.sh" "$core" "$name" "$envs" "$mode" "$fzn" "$dir/out"
  done
}
while read -r core; do
  worker "$core" &
done < "$dir/cores.txt"
wait
echo "$(date -Is) end, load $(cut -d' ' -f1-3 /proc/loadavg)" >> "$dir/pool.log"
date -Is > "$dir/DONE"
