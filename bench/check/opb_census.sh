#!/bin/bash
# M11-complexity-T22 (D-0311). What a model file is made of: its rows, its terms, the share of the
# terms held by rows of more than 50 terms, and those long rows grouped by the comment the .opb
# carries under --proof-comments (digits replaced by #). The solver is stopped once the .opb is
# written (60 s at most); nothing is solved.
#   opb_census.sh NAME [BIN]  ->  $W/census/NAME.txt
set -u
W=/scratch/arthur/check
name="$1"; bin="${2:-$W/bin/main-8ec382be.exe}"
D="$W/census"; mkdir -p "$D"
P="$D/$name"
( ulimit -v 16777216; timeout 60 taskset -c "${CPU:-176}" "$bin" --proof-comments --max-heap-mb 8192 \
    --proof "$P" "$W/fzn/$name.baguette.fzn" > /dev/null 2>&1; true )
{
  echo "opb bytes $(stat -c%s "$P.opb" 2> /dev/null)"
  awk '/^\*/ { next }
       { n++; t += int((NF - 3) / 2); if (NF > 103) { b++; bt += int((NF - 3) / 2) } }
       END { printf "rows %d terms %d ; rows over 50 terms %d holding %d terms (%.1f %%)\n", n, t, b, bt, (t ? 100 * bt / t : 0) }' "$P.opb"
  awk '/^\*/ { c = $0; next }
       { if (NF > 103) { k = substr(c, 1, 70); gsub(/[0-9]+/, "#", k); m[k]++; mt[k] += int((NF - 3) / 2) } }
       END { for (k in m) printf "%d\t%d\t%s\n", mt[k], m[k], k }' "$P.opb" | sort -rn | head -n 6
} > "$P.txt" 2>&1
rm -f "$P.opb" "$P.pbp"
