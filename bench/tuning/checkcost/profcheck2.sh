#!/bin/bash
# agent-checkcost (D-0386), run on fataepyc-04, detached. (profcheck.sh, and <id>.prof.bin names the
# checker build: 636c884c and later write MICROseconds per line, earlier ones nanoseconds.) Checks proofs with the MEASUREMENT build of
# VeriPB 3.0.2 (veripb-prof: source d5644ca4 with a clock around every rule, the patch in
# bench/tuning/checkcost/veripb-prof.patch), each under its own scope (MemoryMax=64G) and a time cap.
#   profcheck.sh LIST DIR CAP MAXMINE
# LIST names one proof prefix per line (DIR/<id>.opb and DIR/<id>.pbp). At most MAXMINE checks of
# this script at once, and none launched while arthur runs 90 or more solver and checker processes on
# the node (main.exe, m0.exe, veripb, veripb-prof). Per proof: <id>.prof.txt (totals, rewritten every
# 30 s), <id>.prof.lines (13 bytes a rule), <id>.prof.time, <id>.prof.vp, <id>.prof.pid (the timeout's
# PID). Cleanup is `kill $(cat DIR/*.prof.pid)`, nothing else.
set -u
LIST="$1"; DIR="$2"; CAP="$3"; MAXMINE="$4"
VPP=/scratch/arthur/checkcost/bin/veripb-prof
echo $$ > "$DIR/profcheck.pid"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main\.exe|m0\.exe|veripb|veripb-prof)$'; }
mine() { local n=0 f; for f in "$DIR"/*.prof.pid; do [ -e "$f" ] || continue; [ -e "${f%.pid}.end" ] && continue; n=$((n + 1)); done; echo $n; }
while read -r i; do
  [ -n "$i" ] || continue
  L="$DIR/$i"
  [ -e "$L.prof.pid" ] && continue
  while [ "$(busy)" -ge 90 ] || [ "$(mine)" -ge "$MAXMINE" ]; do sleep 20; done
  (
    md5sum "$VPP" | cut -c1-8 > "$L.prof.bin"
    t0="$(date +%s.%N)"
    ( VERIPB_PROF_OUT="$L.prof.txt" VERIPB_PROF_LINES="$L.prof.lines" exec timeout -k 30 "$CAP" \
        systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
        /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.prof.time" "$VPP" "$L.opb" "$L.pbp" ) > "$L.prof.vp" 2>&1 &
    echo $! > "$L.prof.pid"
    wait $!
    echo "rc=$? wall=$(echo "$(date +%s.%N) - $t0" | bc) end=$(date -Is) load=$(cut -d' ' -f1 /proc/loadavg)" > "$L.prof.end"
  ) &
  sleep 2
done < "$LIST"
wait
