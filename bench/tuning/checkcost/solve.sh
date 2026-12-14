#!/bin/bash
# agent-checkcost (D-0386), run on fataepyc-04, detached. solve.sh: regen.sh with a net of 10 800 s in place of
# the 1 200 s kill (an equal-nodes arm: the search does not read the clock). regen.sh regenerates the proofs of the Challenge
# answers whose check reached VeriPB's 3 600 s limit (series D-0378's 22 distinct complete answers,
# and the 8 that D-0384 section 6's half-load draw completed and could not check), with the series'
# settings (series10/driver.sh and solver_wrap.sh): 1 200 s killed by `timeout -k 30`, 16 GiB of
# address space, MemoryMax=32G, `--stats --max-heap-mb 8192 --proof PREFIX`, no time limit flag.
#   solve.sh BIN LIST OUTDIR
# Each run's timeout PID is in OUTDIR/<id>.pid, the launcher's in OUTDIR/regen.pid. Cleanup is
# `kill $(cat OUTDIR/*.pid)`, nothing else.
set -u
BIN="$1"; LIST="$2"; OUT="$3"
SRC=/scratch/arthur/series-s10-20261213/flat
mkdir -p "$OUT"
echo $$ > "$OUT/solve.pid"
md5sum "$BIN" > "$OUT/binary.md5"
{ date -Is; uptime; } > "$OUT/start.txt"
run_one() {
  local i="$1" y L t0 rc
  y="${i%%_*}"
  L="$OUT/$i"
  ln -f "$SRC/$y/work/$i.baguette.fzn" "$L.fzn"
  t0="$(date +%s.%N)"
  (
    ulimit -v 16777216
    exec timeout -k 30 10800 systemd-run --user --scope -q -p MemoryMax=32G \
      /usr/bin/time -f 'rss_kb=%M wall=%e' -o "$L.time" \
      "$BIN" --stats --max-heap-mb 8192 --proof "$L" "$L.fzn"
  ) > "$L.out" 2> "$L.err" &
  echo $! > "$L.pid"
  wait $!
  rc=$?
  echo "rc=$rc wall=$(echo "$(date +%s.%N) - $t0" | bc)" > "$L.done"
}
while read -r i; do
  [ -n "$i" ] && run_one "$i" &
done < "$LIST"
wait
{ date -Is; uptime; } > "$OUT/end.txt"
