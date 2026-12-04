#!/bin/bash
# M19-config-T18 (D-0315): a few instances under a few settings, side by side, for the counts and not the clock.
#   try.sh OUT BIN TL CORES LIST SETTING [SETTING ...]
# LIST holds one .fzn path per line. A setting is NAME=ENV[,ENV...] ("x=-" for none). Every (instance, setting)
# runs --no-proof with BAGUETTE_DIAG=1 and --time-limit TL, all at once, pinned to CORES (a taskset list). When
# all have ended, one line per run: instance, setting, status, wall time, conflicts, rows learned, analyses
# skipped by the gate, analyses over the budget. The PIDs of the runs are in OUT/pids.
OUT=$1; BIN=$2; TL=$3; CORES=$4; LIST=$5; shift 5
mkdir -p "$OUT"; : > "$OUT/pids"
while read -r Z; do
  [ -z "$Z" ] && continue
  I=$(basename "$Z" .fzn); I=${I%.baguette}
  for S in "$@"; do
    A=${S%%=*}; E=${S#*=}; [ "$E" = "-" ] && E=""; E=${E//,/ }
    ( env BAGUETTE_DIAG=1 $E taskset -c "$CORES" /usr/bin/time -f 'TIME %e' -o "$OUT/$I.$A.time" \
        "$BIN" --no-proof --stats --time-limit "$TL" "$Z" > "$OUT/$I.$A.stdout" 2> "$OUT/$I.$A.stderr" ) &
    echo $! >> "$OUT/pids"
  done
done < "$LIST"
wait
while read -r Z; do
  [ -z "$Z" ] && continue
  I=$(basename "$Z" .fzn); I=${I%.baguette}
  for S in "$@"; do
    A=${S%%=*}; o="$OUT/$I.$A"
    st=-; grep -q UNSATISFIABLE "$o.stdout" && st=UNSAT; grep -q '^==========' "$o.stdout" && st=OPT
    [ "$st" = - ] && grep -q '^----------' "$o.stdout" && st=sol
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$I" "$A" "$st" "$(sed -n 's/TIME //p' "$o.time")" \
      "$(sed -n 's/^stats: conflicts *\([0-9]*\).*/\1/p' "$o.stderr")" \
      "$(sed -n 's/^diag: pb calls=[0-9]* learned=\([0-9]*\).*/\1/p' "$o.stderr")" \
      "$(grep -o 'gated:[0-9]*' "$o.stderr" | cut -d: -f2)" "$(grep -o 'over_budget:[0-9]*' "$o.stderr" | cut -d: -f2)"
  done
done < "$LIST"
