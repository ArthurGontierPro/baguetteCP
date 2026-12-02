#!/bin/bash
# M11-complexity-T22 (D-0311). Check ONE proof under the series' checker settings with a longer limit.
#   chk.sh NAME TAG [LIMIT_SECONDS] [KEEP]
# veripb 3.0.2 in its own cgroup (MemoryMax=64G, no swap), pinned to $CPU, with --stats. A sampler
# reads the checker's offset in the .pbp from /proc/PID/fdinfo every 20 s, so NAME.prog (elapsed
# seconds, byte offset, RSS in KB) says how far the checker was at each moment. Writes NAME.chk
# (rc, seconds, peak RSS, verdict) and deletes the proof afterwards unless KEEP=keep.
# VERIPB=<binary named veripb> runs another build: the instrumented copy of the same source
# (veripb_instr.patch), whose `D0311 ...` lines land in NAME.vout every 30 s.
set -u
W=/scratch/arthur/check
name="$1"; tag="$2"; limit="${3:-14400}"; keep="${4:-}"
L="$W/run/$tag/$name"
[ -f "$L.pbp" ] || { echo "rc=nofile" > "$L.chk"; exit 1; }
start=$(date +%s.%N)
(
  sleep 2
  pid=$(pgrep -u "$USER" -x veripb -a | grep -F "$L.pbp" | cut -d' ' -f1 | head -1)
  [ -n "$pid" ] || exit 0
  fd=""
  for f in /proc/$pid/fd/*; do [ "$(readlink "$f")" = "$L.pbp" ] && fd="${f##*/}"; done
  [ -n "$fd" ] || exit 0
  t0=$(date +%s)
  while [ -d /proc/$pid ]; do
    pos=$(sed -n 's/^pos:[[:space:]]*//p' /proc/$pid/fdinfo/$fd 2> /dev/null)
    rss=$(sed -n 's/^VmRSS:[[:space:]]*\([0-9]*\).*/\1/p' /proc/$pid/status 2> /dev/null)
    echo "$(( $(date +%s) - t0 )) ${pos:-0} ${rss:-0}"
    sleep 20
  done
) > "$L.prog" 2> /dev/null &
timeout -k 30 "$limit" systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
  taskset -c "${CPU:-100}" /usr/bin/time -f 'veripb_rss_kb=%M veripb_user=%U veripb_sys=%S' \
  "${VERIPB:-$HOME/.cargo/bin/veripb}" --stats "$L.opb" "$L.pbp" > "$L.vout" 2>&1
rc=$?
end=$(date +%s.%N)
{
  echo "rc=$rc"
  echo "check_wall=$(echo "$end - $start" | bc)"
  echo "limit=$limit"
  grep -a -o 'veripb_rss_kb=.*' "$L.vout" | tr ' ' '\n'
  echo "veripb_md5=$(md5sum < "${VERIPB:-$HOME/.cargo/bin/veripb}" | cut -d' ' -f1)"
  grep -a '^D0311' "$L.vout" | tail -1
  echo "verdict=$(grep -a -m1 '^s \|^Error\|error' "$L.vout" | cut -c1-200)"
} > "$L.chk"
[ "$keep" = keep ] || rm -f "$L.pbp" "$L.opb"
exit 0
