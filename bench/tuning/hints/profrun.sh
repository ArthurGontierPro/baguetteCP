#!/bin/bash
# agent-hints (D-0397), on fataepyc-07, detached. For each instance of LIST: solve it with BIN under
# BAGUETTE_PROOF_ORIGINS (the series' flags: --stats --max-heap-mb 8192 --proof, 16 GiB of address
# space, MemoryMax=32G, SOLVECAP s), then check the proof with the MEASUREMENT build of VeriPB 3.0.2
# (veripb-prof, D-0386's patch bench/tuning/checkcost/veripb-prof.patch) for at most CHECKCAP s under
# MemoryMax=64G, and delete the proof. Keeps <id>.origins, <id>.prof.lines, <id>.prof.txt, stdout.
#   profrun.sh BIN LIST FZNDIR OUT SOLVECAP CHECKCAP MAXINST
# At most MAXINST instances at once, none launched while arthur runs 84 or more solver and checker
# processes. Pidfiles OUT/<id>.spid (solve) and OUT/<id>.cpid (check), the timeout's PID; the driver's
# own PID in OUT/profrun.pid. Cleanup is kill of those PIDs, nothing else.
set -u
BIN="$1"; LIST="$2"; FZN="$3"; OUT="$4"; SCAP="$5"; CCAP="$6"; MAXI="$7"
VPP=/scratch/arthur/hints/bin/veripb-prof
mkdir -p "$OUT"; echo $$ > "$OUT/profrun.pid"
md5sum "$BIN" "$VPP" > "$OUT/binaries.md5"
busy() { ps -u arthur -o comm --no-headers | grep -c -E '^(main|m0|mo|h[0-9]|veripb)'; }
mine() { local n=0 f; for f in "$OUT"/*.spid; do [ -e "$f" ] || continue; [ -e "${f%.spid}.end" ] && continue; n=$((n + 1)); done; echo $n; }
while read -r i; do
  [ -n "$i" ] || continue
  [ -e "$OUT/$i.spid" ] && continue
  while [ "$(busy)" -ge 84 ] || [ "$(mine)" -ge "$MAXI" ]; do sleep 20; done
  (
    L="$OUT/$i"
    ( ulimit -v 16777216
      BAGUETTE_PROOF_ORIGINS="$L.origins" exec timeout -k 30 "$SCAP" systemd-run --user --scope -q -p MemoryMax=32G \
        /usr/bin/time -f 'rss_kb=%M wall=%e user=%U' -o "$L.time" \
        "$BIN" --stats --max-heap-mb 8192 --proof "$L" "$FZN/$i.fzn" ) > "$L.out" 2> "$L.err" &
    echo $! > "$L.spid"; wait $!; echo "rc=$?" > "$L.solved"
    stat -c %s "$L.pbp" > "$L.size" 2> /dev/null
    t0="$(date +%s.%N)"
    ( VERIPB_PROF_OUT="$L.prof.txt" VERIPB_PROF_LINES="$L.prof.lines" exec timeout -k 30 "$CCAP" \
        systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 \
        /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.prof.time" "$VPP" "$L.opb" "$L.pbp" ) > "$L.prof.vp" 2>&1 &
    echo $! > "$L.cpid"; wait $!
    echo "rc=$? wall=$(echo "$(date +%s.%N) - $t0" | bc) load=$(cut -d' ' -f1 /proc/loadavg)" > "$L.prof.end"
    find "$OUT" -maxdepth 1 \( -name "$i.pbp" -o -name "$i.opb" \) -delete
    touch "$L.end"
  ) &
  sleep 2
done < "$LIST"
wait
echo done > "$OUT/profrun.done"
