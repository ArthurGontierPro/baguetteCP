#!/bin/bash
# agent-sparse (D-0392): which Challenge instances the rewrite fires on, read off the binary itself.
# Each flattened file is run with BAGUETTE_ELEMENT_SCALE=on --no-proof --stats --time-limit 1 (the
# rewrite runs right after the parse and prints `stats: elscale N` before the compile), in a 32G scope.
#   [TL=seconds] reach_dry.sh BIN FZNLIST OUT   (FZNLIST: absolute paths, one per line; TL default 1)
set -u
BIN="$1"; LIST="$2"; OUT="$3"
mkdir -p "$OUT"; echo $$ > "$OUT/reach_dry.pid"
one() {
  local f="$1" id
  id="$(basename "$f" .baguette.fzn)"
  ( ulimit -v 16777216
    BAGUETTE_ELEMENT_SCALE=on timeout -k 10 "$(( ${TL:-1} + 300 ))" systemd-run --user --scope -q -p MemoryMax=32G \
      "$BIN" --no-proof --stats --time-limit "${TL:-1}" "$f" ) > /dev/null 2> "$OUT/$id.err"
  echo "$id $(grep -E '^stats: elscale' "$OUT/$id.err" | awk '{print $3}')" >> "$OUT/reach.txt"
  rm -f "$OUT/$id.err"
}
export -f one; export BIN OUT TL
xargs -P 32 -I{} bash -c 'one "$@"' _ {} < "$LIST"
