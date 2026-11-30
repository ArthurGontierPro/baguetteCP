#!/usr/bin/env bash
# Proves every bucket of scripts/compare_run.sh is REACHABLE, including the one the
# harness exists for: DISAGREE (M6-T4).
#
# `scripts/compare_run.sh --self-test` runs this (and `make selftests`). Exit 0 when every
# expected bucket was reached, 1 otherwise. A three-model synthetic corpus in a
# temp dir, run through the REAL harness with the REAL baguette and the REAL checker,
# and two shims standing in for Chuffed and GCS:
#
#   sat/sat.mzn      satisfiable          baguette SAT    chuffed-shim SAT     gcs-shim UNSAT
#   unsat/unsat.mzn  unsatisfiable        baguette UNSAT  chuffed-shim REFUSED gcs-shim UNSAT
#   opt/opt.mzn      minimise, optimum 1  baguette OPT    chuffed-shim OPT     gcs-shim UNSAT
#
# The gcs shim is deliberately WRONG -- it answers UNSAT to everything -- so `sat` and
# `opt` must come out DISAGREE and `unsat` AGREE. A harness that cannot be seen to
# report a disagreement has not been shown able to (the discipline of
# corpus_selftest.sh: a guard that has not been seen to fail is not yet a guard). The
# shim also logs no proof, so GCS's NO-PROOF verdict is reached too; baguette's three
# proofs must each be VERIFIED by veripb, and the optimisation model's objective is
# NOT an output variable in the source, so `min:1` in baguette's row proves the
# objective injection (compare.py prep) worked.
#
# minizinc: the real one if it is on PATH (shim .msc files with an empty mznlib), else
# a stub that copies the model to -o. The models are written in the intersection of
# MiniZinc and FlatZinc so the stub's copy IS a valid FlatZinc file.
#
# It cannot SKIP: no baguette binary or no veripb is a loud FAIL, exit 1.

set -u

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
D="$(mktemp -d)"
trap 'rm -rf "$D"' EXIT INT TERM
fails=0
fail() {
  echo "FAIL $*"
  fails=$((fails + 1))
}

BAGUETTE="${BAGUETTE:-$ROOT/_build/default/bin/main.exe}"
if [ ! -x "$BAGUETTE" ]; then
  echo "compare self-test: FAIL -- no baguette at $BAGUETTE. Build it first:"
  echo "    dune build --root . bin/"
  echo "  This is NOT a skip: an unrun self-test has proved nothing."
  exit 1
fi
# shellcheck source=/dev/null
. "$ROOT/scripts/checker.sh"
if ! baguette_resolve_veripb; then
  baguette_veripb_diagnostic
  echo "compare self-test: FAIL -- no checker, so baguette's proofs cannot be checked."
  exit 1
fi
command -v python3 > /dev/null 2>&1 || {
  echo "compare self-test: FAIL -- python3 is required."
  exit 1
}

C="$D/corpus/2099"
mkdir -p "$C/sat" "$C/unsat" "$C/opt" "$D/bin" "$D/msc/empty-lib" "$D/out"
cat > "$C/sat/sat.mzn" <<'M'
var 1..3: s_x :: output_var;
var 1..3: s_y :: output_var;
constraint int_lt(s_x, s_y);
solve satisfy;
M
cat > "$C/unsat/unsat.mzn" <<'M'
var 1..3: u_x :: output_var;
var 1..3: u_y :: output_var;
constraint int_lin_le([1, -1], [u_x, u_y], -1);
constraint int_lin_le([-1, 1], [u_x, u_y], -1);
solve satisfy;
M
cat > "$C/opt/opt.mzn" <<'M'
var 1..5: o_x :: output_var;
var 1..5: o_y;
constraint int_lin_le([-1, -1], [o_x, o_y], -6);
solve minimize o_y;
M

# The honest-ish Chuffed stand-in: right on sat and opt, REFUSES unsat.
cat > "$D/bin/chuffed-shim" <<'S'
#!/usr/bin/env bash
f="${*: -1}"
if grep -q u_x "$f"; then echo "Error: constraint int_lin_le is not supported" >&2; exit 1; fi
if grep -q o_y "$f"; then printf 'o_y = 2;\n----------\no_y = 1;\n----------\n==========\n'; exit 0; fi
printf 's_x = 1;\ns_y = 2;\n----------\n'
S
# The deliberately WRONG GCS stand-in: UNSAT to everything, and no proof.
cat > "$D/bin/gcs-shim" <<'S'
#!/usr/bin/env bash
echo '=====UNSATISFIABLE====='
S
chmod +x "$D/bin/chuffed-shim" "$D/bin/gcs-shim"
for n in chuffed gcs; do
  cat > "$D/msc/$n-shim.msc" <<J
{ "id": "org.selftest.$n-shim", "name": "$n-shim", "version": "0",
  "mznlib": "$D/msc/empty-lib", "executable": "$D/bin/$n-shim",
  "supportsFzn": true, "needsSolns2Out": true }
J
done

if command -v minizinc > /dev/null 2>&1; then
  MZN="$(command -v minizinc)"
  echo "compare self-test: using the real minizinc at $MZN"
else
  MZN="$D/bin/minizinc"
  cat > "$MZN" <<'S'
#!/usr/bin/env bash
# Stub: `--solvers` lists the ids the harness asks for; `-c ... MODEL -o OUT` copies
# the FIRST .mzn (a second one is the COMPAT shim file, which the stub ignores).
if [ "${1:-}" = --solvers ]; then
  echo "org.baguette.baguette org.selftest.chuffed-shim org.selftest.gcs-shim"
  exit 0
fi
out=""
model=""
while [ $# -gt 0 ]; do
  case "$1" in
    -o) out="$2"; shift ;;
    --solver) shift ;;
    *.mzn) [ -n "$model" ] || model="$1" ;;
  esac
  shift
done
[ -n "$out" ] && [ -n "$model" ] || exit 1
cp "$model" "$out"
S
  chmod +x "$MZN"
  echo "compare self-test: no minizinc on PATH; using a stub that copies the model"
fi

run() {
  env MZN="$MZN" BAGUETTE="$BAGUETTE" CHUFFED="$D/bin/chuffed-shim" GCS="$D/bin/gcs-shim" \
    GCS_MSC_DIR="$D/msc" EXTRA_MSC_DIR="$D/msc" \
    CHUFFED_MZN_ID=org.selftest.chuffed-shim GCS_MZN_ID=org.selftest.gcs-shim \
    SOLVE_TIMEOUT=60 CHECK_TIMEOUT=60 MEM_KB=4000000 PROOF_CAP_KB=100000 "$@" \
    "$ROOT/scripts/compare_run.sh" "$D/corpus" "$D/out"
}

PAR=40 run > "$D/run1.log" 2>&1
grep -q 'capping PAR at 16' "$D/run1.log" \
  && echo "ok   PAR=40 x 3 solvers is capped at 16 per solver (48 total)" \
  || fail "PAR=40 with 3 solvers was not capped to 16 -- the 48-job budget is unenforced"

R="$D/out/results.tsv"
# $1 id $2 solver $3 column number $4 expected
expect_col() {
  local got
  got="$(awk -F'\t' -v i="$1" -v s="$2" -v c="$3" '$1 == i && $2 == s {print $c}' "$R")"
  if [ "$got" = "$4" ]; then
    echo "ok   $1/$2 column $3 -> $got"
  else
    fail "$1/$2 column $3: expected '$4', got '$got'"
    awk -F'\t' -v i="$1" -v s="$2" '$1 == i && $2 == s' "$R" | sed 's/^/     row: /'
  fi
}
expect_col 2099_sat baguette 3 SAT
expect_col 2099_sat baguette 10 VERIFIED
expect_col 2099_unsat baguette 3 UNSAT
expect_col 2099_unsat baguette 10 VERIFIED
expect_col 2099_opt baguette 3 OPT
expect_col 2099_opt baguette 5 min:1
expect_col 2099_opt baguette 10 VERIFIED
expect_col 2099_sat chuffed 3 SAT
expect_col 2099_unsat chuffed 3 REFUSED
expect_col 2099_opt chuffed 3 OPT
expect_col 2099_opt chuffed 5 min:1
expect_col 2099_opt chuffed 10 -
expect_col 2099_sat gcs 3 UNSAT
expect_col 2099_sat gcs 10 NO-PROOF

grep -q '^DONE-' "$R" && echo "ok   the run wrote its DONE marker" \
  || fail "no DONE marker after a complete run"

python3 "$ROOT/tools/compare/compare.py" report "$D/out" > "$D/report.txt" 2>&1
grep -q 'DISAGREE: 2 instance' "$D/report.txt" \
  && echo "ok   report: 2 DISAGREE (sat, opt) -- the wrong shim was caught" \
  || fail "report did not find exactly 2 DISAGREE; the oracle is blind"
grep -q 'SOUNDNESS(baguette) 2099_sat' "$D/report.txt" \
  && echo "ok   report: the sat disagreement is tagged as involving baguette" \
  || fail "the sat disagreement was not tagged SOUNDNESS(baguette)"
grep -q 'AGREE 1 ' "$D/report.txt" \
  && echo "ok   report: unsat AGREEs (baguette UNSAT, gcs-shim UNSAT, chuffed REFUSED)" \
  || fail "unsat did not AGREE"
d="$(grep -n '== DISAGREE' "$D/report.txt" | cut -d: -f1)"
t="$(grep -n '== status by solver' "$D/report.txt" | cut -d: -f1)"
[ -n "$d" ] && [ -n "$t" ] && [ "$d" -lt "$t" ] \
  && echo "ok   report prints DISAGREE before the status table" \
  || fail "the DISAGREE list is not printed first"

rows1="$(grep -vc '^DONE-' "$R")"
run > "$D/run2.log" 2>&1
rows2="$(grep -vc '^DONE-' "$R")"
[ "$rows1" = "$rows2" ] && [ "$rows1" = 9 ] \
  && echo "ok   resumption: 9 rows, and a second run recomputed nothing" \
  || fail "rows: first run $rows1 (want 9), after resume $rows2"

# Pinned answers: the agreed answer of a run is pinned, and a run that contradicts a pin
# is reported. Pin from this run (sat/opt are DISPUTED and must be pinned as such).
python3 "$ROOT/tools/compare/compare.py" answers "$D/out" "$D/answers.tsv" > /dev/null
grep -qP '^2099_unsat\tUNSAT\t' "$D/answers.tsv" && grep -qP '^2099_sat\tDISPUTED\t' "$D/answers.tsv" \
  && echo "ok   answers: unsat pinned UNSAT, sat pinned DISPUTED (never silently dropped)" \
  || fail "answers.tsv does not pin unsat=UNSAT and sat=DISPUTED"
printf 'id\tanswer\tobjective\tby\tdata\n2099_opt\tOPT\tmin:2\ttest\t<none>\n' > "$D/pin.tsv"
python3 "$ROOT/tools/compare/compare.py" report "$D/out" --pinned "$D/pin.tsv" > "$D/r2.txt"
grep -q 'PIN-MISMATCH 2099_opt baguette' "$D/r2.txt" \
  && echo "ok   a run contradicting a pinned optimum is reported PIN-MISMATCH" \
  || fail "a contradicted pin was not reported"

# NO-DATA, when MiniZinc's "did you forget to specify a data file?" comes after pages of
# warnings: the first Chuffed pass filed two such instances as FLATTEN-FAIL because only
# the first 200 bytes were searched. Always a stub here -- the point is the message
# SHAPE, which a real minizinc only produces for a real parametric model.
mkdir -p "$D/nd/2099/nd" "$D/out-nd"
printf 'int: n;\nvar 1..n: NEEDSDATA :: output_var;\nsolve satisfy;\n' > "$D/nd/2099/nd/nd.mzn"
cat > "$D/bin/minizinc-nd" <<'S'
#!/usr/bin/env bash
[ "${1:-}" = --solvers ] && { echo "org.baguette.baguette org.selftest.chuffed-shim org.selftest.gcs-shim"; exit 0; }
for i in $(seq 1 300); do echo "Warning: variable \`n$i' shadows variable with the same name" >&2; done
echo "Error: type error: variable \`n' must be defined (did you forget to specify a data file?)" >&2
exit 1
S
chmod +x "$D/bin/minizinc-nd"
env MZN="$D/bin/minizinc-nd" BAGUETTE="$BAGUETTE" CHUFFED="$D/bin/chuffed-shim" GCS="$D/bin/gcs-shim" \
  GCS_MSC_DIR="$D/msc" CHUFFED_MZN_ID=org.selftest.chuffed-shim GCS_MZN_ID=org.selftest.gcs-shim \
  "$ROOT/scripts/compare_run.sh" "$D/nd" "$D/out-nd" > "$D/run-nd.log" 2>&1
nd="$(awk -F'\t' '$3 == "NO-DATA"' "$D/out-nd/results.tsv" | wc -l)"
[ "$nd" = 3 ] \
  && echo "ok   NO-DATA found after 300 lines of warnings, for all 3 solvers" \
  || fail "a data-less model whose 'did you forget' follows 300 warnings got $nd NO-DATA rows, not 3: $(cut -f2,3 "$D/out-nd/results.tsv" | tr '\n' ' ')"

# The corpus is READ-ONLY to the harness. MiniZinc writes `<model>.ozn` beside the
# model unless told not to (it did, 412 times, on the node); only a real minizinc can
# show it, so with the stub this is vacuous and says so.
if [ "$MZN" = "$D/bin/minizinc" ]; then
  echo "     (corpus write check vacuous with the stub minizinc; it runs on the node)"
elif [ -z "$(find "$D/corpus" -type f ! -name '*.mzn')" ]; then
  echo "ok   the run wrote nothing into the corpus directory"
else
  fail "the run wrote into the corpus: $(find "$D/corpus" -type f ! -name '*.mzn' | tr '\n' ' ')"
fi

# M6-T24 (D-0225): a run killed by `timeout` with a solution printed has its proof checked, and
# the value it printed compared with the proof's. A knapsack whose optimality proof takes far
# longer than the limit; then the verdicts a real run cannot be made to reach, on fake output.
python3 - "$D/k.mzn" <<'P'
import sys
n, rows, seed = 40, 8, 12345
def rnd(lo, hi):
    global seed
    seed = (seed * 1103515245 + 12345) & 0x3fffffff
    return lo + ((seed >> 8) % (hi - lo + 1))
v = [rnd(1, 4) for _ in range(n)]
x = ",".join("k_x%d" % i for i in range(n))
o = ["var 0..1: k_x%d :: output_var;" % i for i in range(n)]
o.append("var 0..%d: k_obj :: output_var;" % sum(v))
for _ in range(rows):
    w = [rnd(3, 30) for _ in range(n)]
    o.append("constraint int_lin_le(%s,[%s],%d);" % (w, x, sum(w) // 2))
o.append("constraint int_lin_eq(%s,[%s,k_obj],0);" % (v + [-1], x))
o.append("solve :: int_search([%s],first_fail,indomain_min,complete) maximize k_obj;" % x)
open(sys.argv[1], "w").write("\n".join(o) + "\n")
P
# $1 output dir, $2 CHECK_STOPPED, $3 MEM_KB (the harness gives the solver a heap of half)
stopped_run() {
  mkdir -p "$D/ks/2099/ks" "$1"
  cp "$D/k.mzn" "$D/ks/2099/ks/ks.mzn"
  env MZN="$MZN" BAGUETTE="$BAGUETTE" CHUFFED="$D/bin/chuffed-shim" GCS="$D/bin/gcs-shim" \
    GCS_MSC_DIR="$D/msc" EXTRA_MSC_DIR="$D/msc" CHUFFED_MZN_ID=org.selftest.chuffed-shim \
    GCS_MZN_ID=org.selftest.gcs-shim SOLVERS=baguette PAIR_SOLVERS=baguette \
    SOLVE_TIMEOUT=3 CHECK_TIMEOUT=120 MEM_KB="$3" PROOF_CAP_KB=1000000 CHECK_STOPPED="$2" \
    "$ROOT/scripts/compare_run.sh" "$D/ks" "$1" > "$1.log" 2>&1
  awk -F'\t' '$2 == "baguette" {print $3 " " $10}' "$1/results.tsv"
}
for c in "1 TIMEOUT VERIFIED-INCUMBENT" "0 TIMEOUT NOT-CHECKED"; do
  # shellcheck disable=SC2086
  set -- $c
  got="$(stopped_run "$D/out-ks$1" "$1" 4000000)"
  [ "$got" = "$2 $3" ] && echo "ok   a run killed at the timeout, CHECK_STOPPED=$1 -> $got" \
    || fail "a run killed at the timeout, CHECK_STOPPED=$1: expected '$2 $3', got '$got'"
done
# $1 status $2 objective $3 checker line $4 expected verdict
expect_stopped() {
  local got
  echo "$3" > "$D/fake.vp"
  got="$(python3 "$ROOT/tools/compare/compare.py" verdict 0 "$D/fake.vp" "$1" "$2" | cut -f1)"
  [ "$got" = "$4" ] && echo "ok   verdict $1 $2 over '$3' -> $got" \
    || fail "verdict $1 $2 over '$3': expected $4, got $got"
}
expect_stopped TIMEOUT min:29 "s VERIFIED BOUNDS 0 <= obj <= 29" VERIFIED-INCUMBENT
expect_stopped TIMEOUT max:29 "s VERIFIED BOUNDS -40 <= obj <= -29" VERIFIED-INCUMBENT
expect_stopped SAT min:29 "s VERIFIED BOUNDS 0 <= obj <= 29" VERIFIED-INCUMBENT
expect_stopped TIMEOUT min:28 "s VERIFIED BOUNDS 0 <= obj <= 29" VERIFIED-WEAK
expect_stopped TIMEOUT max:29 "s VERIFIED BOUNDS -40 <= obj <= 29" VERIFIED-WEAK
expect_stopped TIMEOUT min:- "s VERIFIED BOUNDS 0 <= obj <= 29" VERIFIED-WEAK
expect_stopped TIMEOUT min:29 "s VERIFIED BOUNDS 0 <= obj <= INF" VERIFIED-PARTIAL
expect_stopped SAT min:29 "s VERIFIED NO CONCLUSION" VERIFIED-PARTIAL
expect_stopped SAT - "s VERIFIED SATISFIABLE" VERIFIED
expect_stopped OPT min:29 "s VERIFIED BOUNDS 29 <= obj <= 29" VERIFIED
expect_stopped OPT min:29 "s VERIFIED BOUNDS 0 <= obj <= 29" VERIFIED-WEAK

# The README table over one row of each kind: every row in one line of the table (it asserts
# that they add up), and no stopped run among the answers.
mkdir -p "$D/series"
printf 'arm=A:proof:\nstarted=2099-01-01T00:00:00\nended=2099-01-02T00:00:00\nbinary_md5=0\ncommit=0\n' > "$D/series/series.conf"
row() { printf '%s\tbaguette\t%s\t1\t%s\t1\t1\t1\t1\t%s\t1\t\n' "$1" "$2" "$3" "$4"; }
{
  row a OPT min:1 VERIFIED
  row b SAT - VERIFIED
  row c SAT min:1 VERIFIED-INCUMBENT
  row d TIMEOUT max:1 VERIFIED-INCUMBENT
  row e TIMEOUT min:1 TIMEOUT-CHECK
  row f TIMEOUT min:1 NOT-CHECKED
  row g SAT min:- NO-PROOF
  row h TIMEOUT min:- NOT-CHECKED
  row i TIMEOUT - NOT-CHECKED
  row j REFUSED min:- NOT-CHECKED
  row k TIMEOUT min:1 REJECTED
  row l TIMEOUT min:1 VERIFIED-WEAK
  row m OPT min:1 TIMEOUT-CHECK
} > "$D/series/results_A.tsv"
python3 "$ROOT/tools/compare/readme_table.py" "$D/series" > "$D/table.md" 2> "$D/table.err" \
  || fail "readme_table.py failed: $(tail -1 "$D/table.err")"
expect_row() {
  local got
  got="$(awk -F' \\| ' -v l="| $1" '$1 == l {gsub(/[ |*]/, "", $2); print $2}' "$D/table.md")"
  [ "$got" = "$2" ] && echo "ok   table row '$1' = $got" || fail "table row '$1': expected $2, got '$got'"
}
expect_row "Optimal or UNSAT, proof verified" 1
expect_row "Satisfiable, proof verified" 1
expect_row "Complete answer, VeriPB hit its time limit (3 600 s)" 1
expect_row "Solution found, not proved optimal, proof verified" 2
expect_row "Solution found, not proved optimal, proof not verified" 3
expect_row "Solution found, the proof records another value" 1
expect_row "Timeout at 1 200 s, no solution" 2
expect_row "Refused by the solver (its memory budget, or a model it does not take)" 1
expect_row "**Proofs rejected by VeriPB**" 1

# Every status the harness can assign that this corpus reaches, listed once.
echo "     statuses reached: $(grep -v '^DONE-' "$R" | cut -f3 | sort -u | tr '\n' ' ')"
echo "     verdicts reached: $(grep -v '^DONE-' "$R" | cut -f10 | sort -u | tr '\n' ' ')"

if [ "$fails" -eq 0 ]; then
  echo "compare self-test: PASS"
  exit 0
fi
echo "compare self-test: $fails FAIL"
echo "---- run log"; tail -30 "$D/run1.log"
exit 1
