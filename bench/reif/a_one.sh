#!/bin/bash
# D-0314 (agent-reif), campaign A: ONE instance of D-0311's reified list under ONE setting of
# BAGUETTE_REIF_ROWS, at the series' settings (D-0310, as bench/check/gen.sh and chk.sh): 1 200 s of
# solving with proof, 16 GiB of address space, --max-heap-mb 8192, MemoryMax=32G, pinned to $CPU
# (pool.sh), then, when the answer is complete, veripb 3.0.2 for 3 600 s at most (MemoryMax=64G, no
# swap, the same CPU). The proof is deleted after the check unless the checker REJECTED it.
#   a_one.sh NAME ARM          ARM is bigm, clauses (Linear's reasons) or rung (clauses, rung reasons); output in /scratch/arthur/reif/runA/ARM/NAME.*
# NAME.pid is the PID of the `timeout` running the solver, NAME.vpid the checker's (ho_pidexec.sh).
set -u
W=/scratch/arthur/reif
T=/cluster/arthur/baguette-results/reif/tools
BIN=${A_BIN:-$W/bin/main.exe}
name="$1"; arm="$2"
D="$W/${A_RUN:-runA}/$arm"; mkdir -p "$D"
L="$D/$name"
fzn="/scratch/arthur/check/fzn/$name.baguette.fzn"
[ -f "$L.done" ] && exit 0
[ -f "$fzn" ] || { echo "no $fzn" > "$L.gen"; touch "$L.done"; exit 1; }
# the space floor: nothing starts while this campaign holds more than 220 GB, or /scratch has under 1 000 GB free
while [ "$(du -sBG $W/runA 2> /dev/null | cut -f1 | tr -dc 0-9)" -gt 220 ] ||
      [ "$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)" -lt 1000 ]; do sleep 60; done
start=$(date +%s.%N)
(
  case "$arm" in
    bigm) export BAGUETTE_REIF_ROWS=bigm BAGUETTE_REIF_REASON=bound ;;
    clauses) export BAGUETTE_REIF_ROWS=clauses BAGUETTE_REIF_REASON=bound ;;
    rung) export BAGUETTE_REIF_ROWS=clauses BAGUETTE_REIF_REASON=rung ;;
  esac
  ulimit -v 16777216
  exec systemd-run --user --scope -q -p MemoryMax=32G taskset -c "${CPU:-100}" \
    /usr/bin/time -f 'solve_rss_kb=%M solve_user=%U solve_sys=%S' -o "$L.time" \
    "$T/ho_pidexec.sh" "$L.pid" timeout -k 30 1200 "$BIN" --stats --max-heap-mb 8192 --proof "$L" "$fzn"
) > "$L.out" 2> "$L.err"
rc=$?
end=$(date +%s.%N)
complete=0
if [ "$rc" = 0 ]; then
  if grep -q -e '^==========' -e '^=====UNSATISFIABLE' "$L.out"; then complete=1; fi
  if grep -q -- '^----------$' "$L.out" && grep -q -E '^solve[[:space:]].*satisfy' "$fzn"; then complete=1; fi
fi
{
  echo "rc=$rc"
  echo "wall=$(echo "$end - $start" | bc)"
  echo "complete=$complete"
  echo "bin_md5=$(md5sum < "$BIN" | cut -d' ' -f1)"
  echo "arm=$arm"
  echo "opb_bytes=$(stat -c%s "$L.opb" 2> /dev/null || echo 0)"
  echo "pbp_bytes=$(stat -c%s "$L.pbp" 2> /dev/null || echo 0)"
  echo "opb_rows=$(grep -c '^@c' "$L.opb" 2> /dev/null || echo 0)"
  echo "solutions=$(grep -c '^----------' "$L.out")"
  echo "objective=$(grep -a '_objective\|^objective' "$L.out" | tail -1 | cut -c1-80)"
  cat "$L.time" 2> /dev/null | tr ' ' '\n'
  grep -a -E '^stats: (nodes|conflicts|decisions) ' "$L.err" | awk '{print $2"="$3}'
} > "$L.gen"
if [ "$complete" = 1 ]; then
  vstart=$(date +%s.%N)
  systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 taskset -c "${CPU:-100}" \
    /usr/bin/time -f 'veripb_rss_kb=%M veripb_user=%U veripb_sys=%S' -o "$L.vtime" \
    "$T/ho_pidexec.sh" "$L.vpid" timeout -k 30 3600 "$HOME/.cargo/bin/veripb" --stats "$L.opb" "$L.pbp" > "$L.vout" 2>&1
  vrc=$?
  vend=$(date +%s.%N)
  {
    echo "rc=$vrc"
    echo "check_wall=$(echo "$vend - $vstart" | bc)"
    cat "$L.vtime" 2> /dev/null | tr ' ' '\n'
    echo "verdict=$(grep -a -m1 '^s \|Checking error\|Verification error\|^Error' "$L.vout" | cut -c1-200)"
  } > "$L.chk"
  if grep -a -q -E 'Checking error|Verification error' "$L.vout"; then
    echo "$name $arm REJECTED $(date -Is)" >> "$W/ALARM"
  else
    rm -f "$L.pbp" "$L.opb"
  fi
else
  echo "rc=not-complete" > "$L.chk"
  rm -f "$L.pbp" "$L.opb"
fi
touch "$L.done"
exit 0
