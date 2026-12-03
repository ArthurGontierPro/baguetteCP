#!/bin/bash
# bench/gap/pool.sh -- run a job file on N pinned cores (M25-gap-T1, D-0316).
#
#   pool.sh JOBS N DIR
#
# JOBS has one job per line, `SOLVER<TAB>ARM<TAB>ID<TAB>FZN<TAB>OUTDIR`, the arguments of job.sh
# after the core. N workers each own one core for the whole pass (pick_cores.py chooses the
# idlest, never one of GAP_AVOID_CORES) and take the next line of JOBS under a lock, so no core
# ever runs two jobs. DIR receives pool.pid, cores.txt, pool.log and DONE at the end.
#
# The pool makes itself the leader of its own process group (it re-executes under `setsid --wait`
# when it is not one), and job.sh runs its solver under `timeout --foreground`, which keeps the
# solver in that group. So pool.pid is a group id, and
#     kill -- -"$(cat DIR/pool.pid)"
# stops the workers, the solvers and the checkers of this pass and nothing else on the node.
#
# The pool refuses to start when the user's solver and checker processes plus N would pass
# GAP_MAX_RUNS, or when fewer than N cores are idle. It does not wait and it kills nothing.
set -u
. "$(dirname "$0")/common.sh"
if [ "$(ps -o pgid= -p $$ | tr -d ' ')" != "$$" ]; then
  exec setsid --wait "$0" "$@"
fi
jobs="$1" n="$2" dir="$3"
mkdir -p "$dir"
echo $$ > "$dir/pool.pid"
rm -f "$dir/DONE"
now="$(gap_runs_now)"
if [ $(( now + n )) -gt "$GAP_MAX_RUNS" ]; then
  echo "pool: $now runs on the node already, $n more would pass $GAP_MAX_RUNS. Not started." | tee -a "$dir/pool.log" >&2
  exit 3
fi
python3 -I "$GAP_HERE/pick_cores.py" "$n" "$GAP_AVOID_CORES" > "$dir/cores.txt" || {
  echo "pool: the node has fewer than $n idle cores. Not started." | tee -a "$dir/pool.log" >&2
  exit 3
}
total="$(grep -c . "$jobs")"
echo 0 > "$dir/next"
echo "$(date -Is) start: $total jobs on $n cores ($(tr '\n' ' ' < "$dir/cores.txt")), limit ${GAP_LIMIT}s, load $(cut -d' ' -f1-3 /proc/loadavg)" >> "$dir/pool.log"
worker() {
  local core="$1" k line
  while :; do
    k="$(flock "$dir/next.lock" bash -c 'k=$(cat "$1"); echo $((k + 1)) > "$1"; echo $((k + 1))' _ "$dir/next")"
    [ "$k" -le "$total" ] || break
    line="$(sed -n "${k}p" "$jobs")"
    [ -n "$line" ] || continue
    IFS=$'\t' read -r solver arm id fzn out <<< "$line"
    "$GAP_HERE/job.sh" "$core" "$solver" "$arm" "$id" "$fzn" "$out"
  done
}
while read -r core; do
  worker "$core" &
done < "$dir/cores.txt"
wait
echo "$(date -Is) end, load $(cut -d' ' -f1-3 /proc/loadavg)" >> "$dir/pool.log"
date -Is > "$dir/DONE"
