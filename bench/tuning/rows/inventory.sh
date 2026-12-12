#!/bin/bash
# D-0359 (agent-richrows) step 1: how often each family's reasons enter the single PB analysis of `C` (D-0356).
#   inventory.sh BIN FZN_DIR IDS OUT [TL] [PAR]
# One run per instance, `C`'s six settings and BAGUETTE_DIAG=1, --no-proof --time-limit TL (default 60), PAR at once
# (default 24), each in its own MemoryMax=32G scope. Each run writes its PID to OUT/ID.pid and its diag lines to
# OUT/ID.diag; the whole is started detached and writes its own PID to OUT/inventory.pid. Summarised by
# inventory_table.py. Nothing here kills anything: a run ends by its limit (timeout TL + 60 as a backstop).
set -euo pipefail
BIN=$1; FZN=$2; IDS=$3; OUT=$4; TL=${5:-60}; PAR=${6:-24}
mkdir -p "$OUT"
C='BAGUETTE_PB_ONLY=on BAGUETTE_PB_WAKE=count BAGUETTE_PB_CLAUSE=rowclause BAGUETTE_PB_PROPAGATE_MAX=50 BAGUETTE_PB_COUNT_OPEN=on BAGUETTE_PB_HYBRID=on'
one() {
  i=$1
  [ -e "$OUT/$i.done" ] && return 0
  echo $$ > "$OUT/$i.pid"
  /usr/bin/time -f 'rss_kb %M wall %e' -o "$OUT/$i.time" \
    systemd-run --user --scope -q -p MemoryMax=32G \
    env $C BAGUETTE_DIAG=1 timeout $((TL + 60)) "$BIN" --no-proof --stats --time-limit "$TL" --max-heap-mb 8192 \
    "$FZN/$i.baguette.fzn" > "$OUT/$i.out" 2> "$OUT/$i.err" || true
  grep -E '^diag: (alldiff|gcc|cumulative|element)-rows|^diag: pb calls|^diag: pb-derived' "$OUT/$i.err" > "$OUT/$i.diag" || true
  touch "$OUT/$i.done"
}
export -f one; export BIN FZN OUT TL C
echo $$ > "$OUT/inventory.pid"
grep -v '^#' "$IDS" | xargs -P "$PAR" -I{} bash -c 'one {}'
touch "$OUT/ALLDONE"
