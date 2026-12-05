#!/bin/bash
# bench/tuning/lns/launch.sh -- start one pass, detached (M19-config-T20, D-0320).
#
#   launch.sh JOBS N DIR BINARY [LIMIT]
#
# DIR must be under /scratch/arthur/lns. The scripts are COPIED to DIR/tools and the binary to
# DIR/bin/main.exe before anything starts, so that editing bench/tuning/lns or rebuilding cannot
# change a pass that is running. Records the node's state at launch (uptime, ps, df) in DIR.
# Stop the pass, and only it, with: kill -- -"$(cat DIR/pool.pid)".
set -u
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
jobs="$1" n="$2" dir="$3" bin="$4" limit="${5:-300}"
case "$dir" in /scratch/arthur/lns/*) ;; *) echo "launch: DIR must be under /scratch/arthur/lns" >&2; exit 2 ;; esac
[ -e "$dir/pool.pid" ] && { echo "launch: $dir already holds a pass" >&2; exit 2; }
mkdir -p "$dir/tools" "$dir/bin" "$dir/out"
cp "$HERE/job.sh" "$HERE/pool.sh" "$HERE/stamp.py" "$HERE/../../gap/pick_cores.py" "$dir/tools/"
chmod +x "$dir/tools/job.sh" "$dir/tools/pool.sh"
cp "$bin" "$dir/bin/main.exe"
cp "$jobs" "$dir/jobs.tsv"
uptime > "$dir/launch.uptime"
ps -u "$(id -un)" -o pid,psr,etime,comm > "$dir/launch.ps"
df -h /scratch > "$dir/launch.df"
export LNS_BIN="$dir/bin/main.exe" LNS_LIMIT="$limit" LNS_PICK="$dir/tools/pick_cores.py" LNS_PROOFS="$dir/proofs"
setsid nohup "$dir/tools/pool.sh" "$dir/jobs.tsv" "$n" "$dir" > "$dir/launch.log" 2>&1 < /dev/null &
sleep 6
cat "$dir/pool.pid" 2>/dev/null
tail -2 "$dir/pool.log" 2>/dev/null
