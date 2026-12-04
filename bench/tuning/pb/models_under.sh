#!/bin/bash
# M19-config-T18 (D-0315): every test model under a setting, with BAGUETTE_DEBUG=1, each proof checked.
#   models_under.sh BIN MODELS_DIR EXPECTED_DIR OUT ENV [ENV ...]
# For each MODELS_DIR/*.fzn: solve with --fixed-search (the search the expected outputs were recorded under)
# and --proof under the given settings and BAGUETTE_DEBUG=1, compare stdout with EXPECTED_DIR/<name>.out, run
# veripb on the proof. Prints one line per model that differs, raises or is not verified, then the counts.
# ulimit -v 4000000 per run, 120 s. OUT is a new directory for the proofs, removed model by model.
BIN=$1; M=$2; E=$3; OUT=$4; shift 4
VERIPB=/users/grad/arthur/.cargo/bin/veripb
mkdir -p "$OUT"
n=0; bad=0; unverified=0
for f in "$M"/*.fzn; do
  b=$(basename "$f" .fzn)
  [ -f "$E/$b.out" ] || continue
  n=$((n + 1))
  ( ulimit -v 4000000; env BAGUETTE_DEBUG=1 "$@" timeout 120 "$BIN" --fixed-search --proof "$OUT/$b" "$f" > "$OUT/$b.out" 2> "$OUT/$b.err" )
  rc=$?
  if ! cmp -s "$OUT/$b.out" "$E/$b.out"; then bad=$((bad + 1)); echo "DIFFERS $b (rc $rc): $(head -c 200 "$OUT/$b.err" | tr '\n' ' ')"; fi
  if [ -f "$OUT/$b.pbp" ]; then
    if ! ( ulimit -v 8000000; timeout 300 "$VERIPB" "$OUT/$b.opb" "$OUT/$b.pbp" 2>&1 | grep -q 's VERIFIED' ); then
      unverified=$((unverified + 1)); echo "NOT VERIFIED $b"
    fi
  fi
  rm -f "$OUT/$b.pbp" "$OUT/$b.opb" "$OUT/$b.out" "$OUT/$b.err" "$OUT/$b.opb.rows"
done
echo "models $n, stdout differs $bad, proofs not verified $unverified, settings: $*"
