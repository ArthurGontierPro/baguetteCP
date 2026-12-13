#!/bin/bash
# D-0380 (agent-implies): every model of test/models/ under the free search (the default) with one setting of
# BAGUETTE_PB_IMPLIES, with --proof, BAGUETTE_DEBUG=1 and the counters, each proof judged by veripb.
#   implies_models.sh BIN OUTDIR SETTING [JOBS]
# One line per model in OUTDIR/SETTING.tsv: model, exit, veripb verdict line, the pb-implies and pb-minimise counters.
BIN=$1; OUT=$2; SET=$3; J=${4:-16}
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
mkdir -p "$OUT/$SET"
one() {
  m=$1; b=$(basename "$m" .fzn); o=$OUT/$SET/$b
  ( ulimit -v 4000000
    BAGUETTE_PB_IMPLIES=$SET BAGUETTE_DEBUG=1 BAGUETTE_DIAG=1 BAGUETTE_CDCL_STATS=1 BAGUETTE_SAT_PROOF=full \
      timeout 300 "$BIN" --proof "$o" "$m" > "$o.out" 2> "$o.err"; echo $? > "$o.exit" )
  if [ -s "$o.pbp" ]; then
    timeout 600 ~/.cargo/bin/veripb "$o.opb" "$o.pbp" > "$o.veripb" 2>&1; echo $? > "$o.vexit"
  else echo none > "$o.vexit"; fi
  rm -f "$o.opb" "$o.pbp"
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$b" "$(cat "$o.exit")" "$(cat "$o.vexit")" \
    "$(grep -m1 -o '^s VERIFIED.*\|Checking error.*\|Verification error.*' "$o.veripb" 2>/dev/null)" \
    "$(grep -m1 '^pb-implies:' "$o.err" | cut -d' ' -f2-)" "$(grep -m1 'pb-minimise' "$o.err" | cut -d' ' -f3-)"
}
export -f one; export BIN OUT SET
ls "$ROOT"/test/models/*.fzn | xargs -P "$J" -I{} bash -c 'one {}' > "$OUT/$SET.tsv"
