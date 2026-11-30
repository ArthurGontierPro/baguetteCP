#!/bin/bash
# D-0289: veripb on every pair of gen_names.py's manifest, sequentially, under a 16 GiB cap.
# Usage: run_names.sh OUTDIR   (writes OUTDIR/results.tsv; its PID in OUTDIR/run.pid)
set -u
OUT=$1
VERIPB=${VERIPB:-$HOME/.cargo/bin/veripb}
TSV=$OUT/results.tsv
echo $$ > "$OUT/run.pid"
ulimit -v 16777216
printf 'enc\tlo_kind\tlo\tw\tbits_per_var\tcase\topb_bytes\tpbp_bytes\trc\tverdict\twall_s\trss_kb\twording\n' > "$TSV"
tail -n +2 "$OUT/manifest.tsv" | while IFS=$'\t' read -r enc lk lo w nb case opb pbp; do
    base=${opb%.opb}.$case
    timeout 1800 /usr/bin/time -f '%e %M' -o "$base.time" "$VERIPB" "$opb" "$pbp" > "$base.log" 2>&1
    rc=$?
    if grep -q '^s VERIFIED' "$base.log"; then v=V; elif grep -q -i 'error' "$base.log"; then v=R; else v='?'; fi
    wd=$(grep -o 'not implied by reverse unit propagation\|not syntactically implied\|could not be autoproven\|Unexpected token' "$base.log" | head -1)
    read -r wall rss < <(tail -1 "$base.time")
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$enc" "$lk" "$lo" "$w" "$nb" "$case" \
        "$(stat -c %s "$opb")" "$(stat -c %s "$pbp")" "$rc" "$v" "$wall" "$rss" "$wd" >> "$TSV"
done
echo done >> "$OUT/run.pid"
