#!/bin/bash
# D-0368 (agent-rows2): the cap's interaction with the rows under `C'`, after D-0359's inventory.sh.
#   rows2_inventory.sh BIN FZN_DIR IDS_DIR OUT [TL] [PAR]
# One run per instance and arm, BAGUETTE_DIAG=1, seed unset, --no-proof --time-limit TL (default 60), PAR at once
# (default 16), each in its own MemoryMax=32G scope: `C'` (label C) on IDS_DIR/union.ids, `C'` + BAGUETTE_ALLDIFF_ROW=tight
# (A) on alldiff.ids, `C'` + BAGUETTE_CUMULATIVE_ROW=off (K) on cumulative.ids, `C'` + BAGUETTE_ELEMENT_ROW=on (E) on
# element.ids. Each run writes its PID to OUT/LABEL.ID.pid and keeps its diag lines (the families' rows, `diag: pb`
# with its fallbacks, `diag: pb-derived`) and its conflicts in OUT/LABEL.ID.diag; the whole is started detached and
# writes its own PID to OUT/inventory.pid. Summarised by rows2_cap_table.py. Nothing here kills anything: a run ends by
# its limit (timeout TL + 60 as a backstop).
set -euo pipefail
BIN=$1; FZN=$2; IDS=$3; OUT=$4; TL=${5:-60}; PAR=${6:-16}
mkdir -p "$OUT"
CP='BAGUETTE_PB_ONLY=on BAGUETTE_PB_WAKE=count BAGUETTE_PB_CLAUSE=rowclause BAGUETTE_PB_PROPAGATE_MAX=50 BAGUETTE_PB_COUNT_OPEN=on BAGUETTE_PB_HYBRID=on BAGUETTE_PB_MAX_TERMS=50'
{
  grep -v '^#' "$IDS/union.ids" | sed 's/$/ C -/'
  grep -v '^#' "$IDS/alldiff.ids" | sed 's/$/ A BAGUETTE_ALLDIFF_ROW=tight/'
  grep -v '^#' "$IDS/cumulative.ids" | sed 's/$/ K BAGUETTE_CUMULATIVE_ROW=off/'
  grep -v '^#' "$IDS/element.ids" | sed 's/$/ E BAGUETTE_ELEMENT_ROW=on/'
} > "$OUT/inventory.jobs"
one() {
  i=$1; a=$2; x=$3; o="$OUT/$a.$i"
  [ -e "$o.done" ] && return 0
  echo $$ > "$o.pid"
  [ "$x" = - ] && x=""
  /usr/bin/time -f 'rss_kb %M wall %e' -o "$o.time" \
    systemd-run --user --scope -q -p MemoryMax=32G \
    env $CP $x BAGUETTE_DIAG=1 timeout $((TL + 60)) "$BIN" --no-proof --stats --time-limit "$TL" --max-heap-mb 8192 \
    "$FZN/$i.baguette.fzn" > "$o.out" 2> "$o.err" || true
  grep -E '^diag: (alldiff|gcc|cumulative|element)-rows|^diag: pb calls|^diag: pb-derived|^stats: conflicts' "$o.err" > "$o.diag" || true
  rm -f "$o.err"
  touch "$o.done"
}
export -f one; export BIN FZN OUT TL CP
echo $$ > "$OUT/inventory.pid"
xargs -P "$PAR" -L 1 bash -c 'one "$0" "$1" "$2"' < "$OUT/inventory.jobs"
touch "$OUT/ALLDONE"
