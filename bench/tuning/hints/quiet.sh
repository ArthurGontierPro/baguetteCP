#!/bin/bash
# D-0397: the solve price on a quiet node. Each instance: main's binary and the candidate with
# BAGUETTE_HINTS=all, one after the other (never at once), the series' flags and limits, perf stat
# counting instructions and cycles. Usage: quiet.sh BINDIR FZNDIR OUT inst...
B=$1; F=$2; O=$3; shift 3
mkdir -p "$O"; echo $$ > "$O/quiet.pid"
for i in "$@"; do
  for a in m0 h7 h9; do
    case $a in m0) bin=$B/m0-1d56b91e.exe; envs="";; h7) bin=$B/h7-b9085cbc.exe; envs="BAGUETTE_HINTS=all";; h9) bin=$B/h9-a5650b0d.exe; envs="BAGUETTE_HINTS=all";; esac
    L=$O/$i.$a
    ( ulimit -v 16777216
      exec env $envs timeout -k 30 7200 systemd-run --user --scope -q -p MemoryMax=32G \
        perf stat -x, -e instructions,cycles -o "$L.perf" \
        /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
        "$bin" --stats --max-heap-mb 8192 --proof "$L" "$F/$i.fzn" ) > "$L.out" 2> "$L.err"
    echo "$i $a rc=$? $(cat $L.time | tail -1) $(du -sb $L.pbp | cut -f1)" >> "$O/summary.txt"
    find "$O" -maxdepth 1 -name "$i.$a.pbp" -delete
  done
done
echo done >> "$O/summary.txt"
