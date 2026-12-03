#!/bin/bash
# bench/gap/selftest.sh [BINARY] -- the gap tools on three tiny models of test/models
# (M25-gap-T1, D-0316). About 20 s, two cores.
#
# chain_sat (satisfaction), ne_eq_unsat (unsatisfiable) and bits_opt_min_sat (optimisation) go
# through the same path as a real pass: pool.sh pins job.sh runs of Chuffed and Gecode (the
# references) and of baguette without proof and with proof (checked by veripb, then deleted), then
# read_gap.py collects, builds a refs table and prints the report. The test asserts every status,
# the objective, the verdicts, that node counts were read for the three solvers, that the report
# carries a diagnosis for each line, that no proof is left, and that core.lst and guard.lst share
# no instance with bench/tuning/heldout.lst nor with each other. Exit 0 and `selftest: OK`, or 1
# with the failed checks. BINARY defaults to the release binary of this checkout, then the dev one.
set -u
. "$(dirname "$0")/common.sh"
bin="${1:-$GAP_ROOT/_build_release/default/bin/main.exe}"
[ -x "$bin" ] || bin="$GAP_ROOT/_build/default/bin/main.exe"
[ -x "$bin" ] || gap_die "no baguette binary (make release, or give one)"
T="$(mktemp -d "${TMPDIR:-/tmp}/gap-selftest.XXXXXX")"
fail=0
check() { if eval "$2"; then echo "ok   $1"; else echo "FAIL $1"; fail=1; fi; }
mkdir -p "$T/fzn"
for m in chain_sat ne_eq_unsat bits_opt_min_sat; do
  cp "$GAP_ROOT/test/models/$m.fzn" "$T/fzn/"
  python3 "$GAP_ROOT/tools/compare/compare.py" prep "$T/fzn/$m.fzn" > "$T/fzn/$m.sense"
done
export GAP_LIMIT=10 GAP_BIN="$bin" GAP_PROOFS="$T/proofs" GAP_CHECK_LIMIT=60 GAP_MAX_RUNS=100000
for m in chain_sat ne_eq_unsat bits_opt_min_sat; do
  printf 'chuffed\tfree\t%s\t%s\t%s\n' "$m" "$T/fzn/$m.fzn" "$T/refs/chuffed-free"
  printf 'gecode\tfixed\t%s\t%s\t%s\n' "$m" "$T/fzn/$m.fzn" "$T/refs/gecode-fixed"
  printf 'baguette\tnoproof\t%s\t%s\t%s\n' "$m" "$T/fzn/$m.fzn" "$T/np/out"
  printf 'baguette\tproof\t%s\t%s\t%s\n' "$m" "$T/fzn/$m.fzn" "$T/pr/out"
done > "$T/jobs.tsv"
"$GAP_HERE/pool.sh" "$T/jobs.tsv" 2 "$T/pool" > "$T/pool.out" 2>&1
check "the pool ran and wrote DONE" '[ -f "$T/pool/DONE" ]'
check "the pidfile names the pool" '[ -s "$T/pool/pool.pid" ]'
check "two distinct cores, none reserved" '[ "$(sort -u "$T/pool/cores.txt" | wc -l)" = 2 ] && ! grep -qxE "8[4-9]|9[0-5]|18[0-9]|19[01]" "$T/pool/cores.txt"'
for a in chuffed-free gecode-fixed; do
  awk -F'\t' -v a="$a" '$1 "-" $2 == a' "$T/jobs.tsv" > "$T/j.tsv"
  python3 -I "$GAP_HERE/read_gap.py" collect "$T/j.tsv" "$T/refs/$a/results.tsv" --limit 10 > /dev/null
done
python3 -I "$GAP_HERE/read_gap.py" refs "$T/refs" "$T/refs.tsv"
for a in np pr; do
  grep -P "\t$( [ $a = np ] && echo noproof || echo proof )\t" "$T/jobs.tsv" > "$T/j.tsv"
  python3 -I "$GAP_HERE/read_gap.py" collect "$T/j.tsv" "$T/$a/results.tsv" --limit 10 > /dev/null
done
row() { awk -F'\t' -v i="$2" '$1 == i' "$1"; }
st() { row "$1" "$2" | cut -f4; }
check "chuffed: SAT, UNSAT, OPT" '[ "$(st "$T/refs/chuffed-free/results.tsv" chain_sat)$(st "$T/refs/chuffed-free/results.tsv" ne_eq_unsat)$(st "$T/refs/chuffed-free/results.tsv" bits_opt_min_sat)" = SATUNSATOPT ]'
check "gecode: SAT, UNSAT, OPT" '[ "$(st "$T/refs/gecode-fixed/results.tsv" chain_sat)$(st "$T/refs/gecode-fixed/results.tsv" ne_eq_unsat)$(st "$T/refs/gecode-fixed/results.tsv" bits_opt_min_sat)" = SATUNSATOPT ]'
check "baguette without proof: SAT, UNSAT, OPT" '[ "$(st "$T/np/results.tsv" chain_sat)$(st "$T/np/results.tsv" ne_eq_unsat)$(st "$T/np/results.tsv" bits_opt_min_sat)" = SATUNSATOPT ]'
check "baguette with proof: three VERIFIED" '[ "$(cut -f12 "$T/pr/results.tsv" | grep -c "^VERIFIED$")" = 3 ]'
check "the same objective from the three solvers" '[ "$(cat "$T/np/results.tsv" "$T/refs.tsv" | awk -F"\t" "\$1 == \"bits_opt_min_sat\" {print \$6}" | sort -u | grep -c "^min:")" = 1 ]'
check "node counts read for the three solvers" '! cat "$T/np/results.tsv" "$T/refs.tsv" | grep -v "^#" | cut -f7 | grep -qx -- "-"'
check "peak RSS read" '! grep -v "^#" "$T/np/results.tsv" | cut -f9 | grep -qx -- "-"'
check "no proof left behind" '[ -z "$(ls "$T/proofs" 2>/dev/null)" ]'
python3 -I "$GAP_HERE/read_gap.py" report "$T/pr" --refs "$T/refs.tsv" --prev "$T/np" --noproof "$T/np" --limit 10 --tsv > "$T/report.tsv" 2> "$T/report.err"
check "the report has a diagnosis for each instance" '[ "$(tail -n +2 "$T/report.tsv" | awk -F"\t" "NF == 14 && \$14 != \"\"" | wc -l)" = 3 ] && [ ! -s "$T/report.err" ]'
check "core.lst and guard.lst avoid the held-out set and each other" '[ -z "$( (gap_ids "$GAP_HERE/core.lst"; gap_ids "$GAP_HERE/guard.lst"; gap_ids "$GAP_ROOT/bench/tuning/heldout.lst") | sort | uniq -d)" ]'
check "gap.tsv has no held-out instance" '[ -z "$( (gap_ids "$GAP_HERE/gap.tsv"; gap_ids "$GAP_ROOT/bench/tuning/heldout.lst") | sort | uniq -d)" ]'
check "core.lst has at most 3 instances per family" '[ "$(grep -v "^#" "$GAP_HERE/core.lst" | cut -f2 | sort | uniq -c | awk "\$1 > 3" | wc -l)" = 0 ]'
if [ "$fail" = 0 ]; then
  rm -rf "$T"
  echo "selftest: OK"
else
  echo "selftest: FAILED, files kept in $T"
  exit 1
fi
