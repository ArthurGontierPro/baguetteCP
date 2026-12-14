#!/bin/bash
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). One solve with the series' flags (D-0378):
#   run1.sh BIN FZN PREFIX proof|noproof TIMEOUT [VAR=VALUE ...]
# Writes PREFIX.out PREFIX.err PREFIX.time (GNU time -v), PREFIX.{opb,pbp} with proof, and PREFIX.sum:
# rc, wall, user, sys, peak RSS, nodes, proof bytes and lines, md5 of stdout, .opb and .pbp (first 12 hex).
# Under MemoryMax=32G and a 16 GiB address space, as the series. PERF=1 wraps the solver in a flat
# `perf record -F 499`; PERFSTAT=1 in `perf stat -e cycles:u,instructions:u,cycles:k`. KEEP=0 deletes
# the .opb and .pbp once hashed (the default keeps them).
set -u
bin=$1; fzn=$2; p=$3; mode=$4; to=$5; shift 5
extra=(); pr=(--proof "$p")
[ "$mode" = noproof ] && { extra=(--no-proof); pr=(); }
pre=()
[ "${PERF:-0}" = 1 ] && pre=(perf record -q -m 8 -F 499 -o "$p.perf" --)
[ "${PERFSTAT:-0}" = 1 ] && pre=(perf stat -x, -o "$p.pstat" -e cycles:u,instructions:u,cycles:k --)
rm -f "$p".out "$p".err "$p".opb "$p".pbp "$p".time "$p".sum "$p".perf "$p".pstat
( ulimit -v 16777216; exec systemd-run --user --scope -q -p MemoryMax=32G /usr/bin/time -v -o "$p.time" \
    env "$@" "${pre[@]}" timeout -k 30 "$to" "$bin" --stats "${extra[@]}" --max-heap-mb 8192 "${pr[@]}" "$fzn" ) > "$p.out" 2> "$p.err"
rc=$?
w=$(awk -F': ' '/Elapsed/{print $2}' "$p.time"); u=$(awk -F': ' '/User time/{print $2}' "$p.time")
s=$(awk -F': ' '/System time/{print $2}' "$p.time"); m=$(awk -F': ' '/Maximum resident/{print $2}' "$p.time")
nodes=$(awk '/^stats: nodes /{print $3; exit}' "$p.err")
mo=$(md5sum < "$p.out" | cut -c1-12); mb=-; mp=-; bytes=0; lines=0
if [ "$mode" = proof ]; then
  [ -e "$p.opb" ] && mb=$(md5sum < "$p.opb" | cut -c1-12)
  if [ -e "$p.pbp" ]; then mp=$(md5sum < "$p.pbp" | cut -c1-12); bytes=$(stat -c%s "$p.pbp"); lines=$(wc -l < "$p.pbp"); fi
  [ "${KEEP:-1}" = 0 ] && rm -f "$p.opb" "$p.pbp"
fi
printf 'rc=%s wall=%s user=%s sys=%s rss_kb=%s nodes=%s pbp_bytes=%s pbp_lines=%s md5_out=%s md5_opb=%s md5_pbp=%s\n' \
  "$rc" "$w" "$u" "$s" "$m" "$nodes" "$bytes" "$lines" "$mo" "$mb" "$mp" > "$p.sum"
cat "$p.sum"
