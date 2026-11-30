#!/bin/bash
# D-0282: run veripb on every (.opb, .pbp) pair of a manifest written by gen.py.
# Sequential, one checker at a time, each under a 16 GiB address-space cap and a timeout.
# Usage: run.sh OUTDIR   (reads OUTDIR/manifest.tsv, writes OUTDIR/results.tsv)
# The checker is resolved by scripts/checker.sh's rule: $VERIPB, else ~/.cargo/bin/veripb.
set -u
OUT=$1
VERIPB=${VERIPB:-$HOME/.cargo/bin/veripb}
TIMEOUT=${TIMEOUT:-1800}
TSV=$OUT/results.tsv
echo $$ > "$OUT/run.pid"
ulimit -v 16777216
printf 'w\tarm\tmodel\tscenario\tlinks\tvariant\tmint\tlink\tprop\tprop_pol\topb_bytes\tpbp_bytes\trc\tverdict\twall_s\trss_kb\twording\n' > "$TSV"
tail -n +2 "$OUT/manifest.tsv" | while IFS=$'\t' read -r w arm model sc links variant mint link prop ppol opb pbp; do
    log=${pbp%.pbp}.log
    tim=${pbp%.pbp}.time
    timeout "$TIMEOUT" /usr/bin/time -f '%e %M' -o "$tim" "$VERIPB" "$opb" "$pbp" > "$log" 2>&1
    rc=$?
    if grep -q '^s VERIFIED' "$log" || grep -q 'Verification succeeded' "$log"; then
        verdict=V
    elif grep -q -i 'error' "$log"; then
        verdict=R
    else
        verdict='?'
    fi
    wording=$(grep -i -o 'not implied by reverse unit propagation\|could not be autoproven\|not equal to the constraint at the hint\|not syntactically implied\|Parse error[^.]*' "$log" | head -1)
    line=$(grep -o 'pbp:[0-9]*' "$log" | head -1)
    [ -n "$line" ] && wording="$wording at $line"
    read -r wall rss < <(tail -1 "$tim") 2>/dev/null || { wall=NA; rss=NA; }
    ob=$(stat -c %s "$opb")
    pb=$(stat -c %s "$pbp")
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
        "$w" "$arm" "$model" "$sc" "$links" "$variant" "$mint" "$link" "$prop" "$ppol" "$ob" "$pb" \
        "$rc" "$verdict" "$wall" "$rss" "$wording" >> "$TSV"
done
echo done >> "$OUT/run.pid"
