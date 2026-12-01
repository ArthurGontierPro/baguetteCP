#!/usr/bin/env bash
# Corrupt one step of an emitted proof and assert that veripb REJECTS the result.
#
#   scripts/mutate_proof.sh pol-coeff test/out/lin_unsat.pbp
#   scripts/mutate_proof.sh control   test/out/lin_unsat.pbp
#   scripts/mutate_proof.sh --list
#
# The inverse of scripts/verify_proof.sh, and it exists for the reason the Glasgow
# Constraint Solver's own run_test_and_expect_verify_failure.bash gives:
#
#   A propagator whose derivation has slack in it writes proofs that verify even when
#   one step is deliberately corrupted -- so "veripb accepts" on its own says little
#   about whether the honest derivation is load-bearing. The run passes only if veripb
#   says no. If veripb accepts, the honest derivation was slack, and that is a finding
#   about the propagator, not about the harness.
#
# The mutation is named, deterministic (same proof in, same corruption out) and applied
# to a COPY: the proof you point this at is never written to.
#
# THE CONTROL IS NOT OPTIONAL (M1-T26). Every lane verifies the UNCORRUPTED proof first
# and refuses to report anything at all if that does not check out -- a lane whose
# instance does not verify honestly is green for no reason at all. That used to be a
# rule the caller had to remember; it is now the first half of every lane, with no flag
# to skip it. `control` remains a lane of its own, for a caller that wants to assert the
# honest proof by itself.
#
# AND "veripb said no" IS NOT ONE ANSWER (M1-T26). A rejection that never reached the
# derivation -- the file did not parse, or a rule named an id that is gone -- says only
# that the file is malformed, which any corruption of a text file achieves. Those are
# separated here and get their own exit code, because a lane that cannot tell them apart
# reports the D-0020 failure mode as a pass. See exit 5 and `drop-line`.
#
# Exit codes -- distinct on purpose, because "the lane did nothing" must not look like
# "the lane passed":
#
#   0  the lane holds:   veripb rejected the corrupted proof ON THE DERIVATION (or
#                        accepted the control)
#   1  the lane FAILED:  veripb accepted a corrupted proof -- the honest derivation has
#                        slack in it. This is the finding the harness exists to produce;
#                        it belongs in docs/DECISIONS.md, not in a re-run.
#                        Also: the UNCORRUPTED proof does not verify, so the lane was
#                        not run (the mandatory control above).
#   2  usage or environment error
#   3  the mutation does not apply to this proof (no eligible line). NOT a pass: the
#      caller must report the lane as not-run, never as green.
#   4  veripb is not available, so nothing was checked. Also not a pass.
#   5  veripb rejected, but WITHOUT EVER JUDGING THE DERIVATION: a parse error, or a
#      citation of an id that is no longer defined. NOT a pass either -- the lane tested
#      the grammar, not the proof. This is what `drop-line` does under format 3.0.
set -uo pipefail

usage() {
  cat >&2 <<EOF
usage: mutate_proof.sh [--nth N] [--keep] MUTATION PROOF.pbp [MODEL.opb]
       mutate_proof.sh --list

MODEL.opb defaults to PROOF.pbp with its extension replaced.
--nth N   apply the mutation to the Nth eligible site instead of the default one.
--keep    keep the corrupted proof even when the lane holds (see also
          BAGUETTE_PRESERVE_PROOF_FILES=1).
EOF
  exit 2
}

list_mutations() {
  cat <<'EOF'
control        no corruption at all. Passes only if veripb ACCEPTS. Since M1-T26 every
               OTHER lane runs this check on the honest proof first and refuses to
               report anything if it fails, so a lane can no longer be green on an
               instance that does not verify. This entry stays for a caller that wants
               to assert the honest proof on its own.
pol-coeff      perturb a coefficient inside one `pol` step: a divisor `N d` becomes
               `N+1 d`, a multiplier `N *` becomes `N+1 *`, and a bare literal axiom --
               which is the coefficient 1 -- becomes `lit 2 *`.
pol-cite       change a constraint id cited by a `pol` to a different id that is still
               live at that point in the proof.
rup-drop-lit   drop one literal from a `rup` clause -- the last term, which in a D-0018
               trace line is a reason literal rather than the claim. Prefers a clause
               emitted inside a decision level and refuses a unit clause outright; see
               "the reason trap" below.
rhs-const      raise by one the constant on the right-hand side of a claim (`rup`/`red`),
               which strengthens it. Picks its target the same way rup-drop-lit does, and
               falls back to a unit claim only with a note saying the lane proves little.
gap-flip       on the first GAP line (D-0269: a `rup` whose claim is `~x_ge_a \/ x_ge_c`
               with c > a + 1, one line for a removed run a..c-1), flip `~x_ge_a` to
               `x_ge_a`. A false claim on a satisfiable model: the line itself must be
               refused, at the RUP wording.
gap-extend-lo  widen that gap by one value below (`~x_ge_(a-1)`), gap-extend-hi by one
gap-extend-hi  above (`x_ge_(c+1)`): the extra value is not removed, so the gap line
               itself must be refused. The lane that says the checker judges the gap's
               EXTENT, not merely its shape.
gap-shrink-lo  narrow that gap by one value at either end. A weaker claim, so the gap
gap-shrink-hi  line still verifies; only a LATER line resting on the end value can fail.
               MEASURED SLACK (D-0269): no later line of an element or table proof
               needs it, because the maker's own rows refute every pin a later line puts
               inside the gap (main's per-value lines were not load-bearing either).
               test_mutation.ml registers these two as known slack.
ladder-pol-row on the NTH LADDER line (D-0270: a bits-arm `pol` whose declared order
               terms stay in it, then its pin -- an `ia` of its clause against it, or the
               `rup` of a Resolve's clause -- then `del id` of the pol), drop the pol's last
               operand, the row. The pol still parses and is still a valid sum, so the
               checker must judge the pin AFTER it, and refuse it.
ladder-pol-mult the same pol, the multiplier of the operand before the row (a bits atom
               line or a bridge half) raised by one (`@a +` becomes `@a 2 * +`): a sound
               but different sum, whose terms no longer cancel; the pin must be refused.
ladder-flip    the same triple's pin, its first literal (the claim) flipped: refused there.
ladder-rhs     the same pin, its right-hand side raised by one: refused there.
bridge-flip    on the NTH order BRIDGE half (D-0270: a `rup` over one order variable's
               whole ladder plus `+k ~V_ge_v` or `+K V_ge_v` with a coefficient above 1,
               minted at its first citation), flip that atom's literal. Over a model whose
               root decides the atom the flipped line can still be true, so the line itself
               may be accepted: the lane holds when a LATER line that cites it (the `ia`
               whose pol adds it) is refused.
bridge-rhs     that bridge's degree raised by one: a false claim, refused at the line.
bridge-rhs-down that bridge's degree lowered by one: a weaker line, accepted itself; the
               later line that cites it must be refused.
drop-line      delete one emitted derivation step entirely -- `pol`, `rup`, `red` or a
               solution rule, by default the last one. Never a level marker or a `del`:
               failing to delete is not an error (PROOF-FORMAT section 5), so a lane
               built on one of those would be green for the wrong reason.
               MEASURED (M1-T26), and the reason this knob moved into the emitter: a
               derivation step is deleted precisely because something later cites it, so
               deleting it breaks that citation and the checker stops at the GRAMMAR. It
               never judges the derivation. That is a parse error ("The label `@c13` is
               not assigned to a constraint ID"), and it exits 5, not 0.
               This knob is kept because the classification is worth asserting,
               but it does NOT test a derivation and must not be counted as if it did.
               Mutation.Truncate_derivation (test/unit/mutation.ml) is the replacement that does: it emits
               the step with its derivation thrown away but its LABEL still bound, so
               every later citation parses and the checker has to judge the step.
EOF
}

# --- the reason trap, from GCS dev_docs/constraints.md:1085 ------------------------
# Dropping a literal from a reason is only a corruption when that literal traces back to
# a *search decision*. Anything a propagator derived is written into the proof as a
# clause in its own right, so the checker has it whether or not the reason repeats it --
# a rule that fired during root propagation has a reason that merely restates the
# database, and dropping from it changes nothing veripb can see. Such a lane goes green
# on an empty corruption.
#
# `rup-drop-lit` encodes as much of that as is visible in the proof text: it will not
# touch a unit clause (dropping the only literal corrupts the *claim*, not the reason,
# and tests nothing about the reason), and it prefers a clause emitted at a decision
# level -- `# N` with N >= 1 -- over one at the root. It reports which it chose, so a
# lane that only had root-level clauses to work with can be read as such rather than
# being mistaken for a real test.

MUT=""
PROOF=""
OPB=""
NTH=1
KEEP="${BAGUETTE_PRESERVE_PROOF_FILES:-0}"

while [ $# -gt 0 ]; do
  case "$1" in
    --list) list_mutations; exit 0 ;;
    --nth) NTH="${2:?--nth needs a number}"; shift 2 ;;
    --keep) KEEP=1; shift ;;
    -h|--help) usage ;;
    -*) echo "mutate_proof.sh: unknown option $1" >&2; usage ;;
    *)
      if [ -z "${MUT}" ]; then MUT="$1"
      elif [ -z "${PROOF}" ]; then PROOF="$1"
      elif [ -z "${OPB}" ]; then OPB="$1"
      else echo "mutate_proof.sh: too many arguments" >&2; usage
      fi
      shift ;;
  esac
done

[ -n "${MUT}" ] || usage
[ -n "${PROOF}" ] || usage
case "${NTH}" in ''|*[!0-9]*) echo "mutate_proof.sh: --nth wants a positive integer, got '${NTH}'" >&2; exit 2 ;; esac
[ "${NTH}" -ge 1 ] || { echo "mutate_proof.sh: --nth wants a positive integer" >&2; exit 2; }

# Absolute, so nothing below depends on the caller's cwd.
case "${PROOF}" in /*) ;; *) PROOF="$(pwd)/${PROOF}" ;; esac
[ -f "${PROOF}" ] || { echo "mutate_proof.sh: no such proof: ${PROOF}" >&2; exit 2; }

if [ -z "${OPB}" ]; then OPB="${PROOF%.*}.opb"; fi
case "${OPB}" in /*) ;; *) OPB="$(pwd)/${OPB}" ;; esac
[ -f "${OPB}" ] || { echo "mutate_proof.sh: no model beside the proof: ${OPB}" >&2; exit 2; }

# shellcheck source=checker.sh
. "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/checker.sh"
if ! baguette_resolve_veripb; then
  echo "mutate_proof.sh: veripb not found, so NOTHING was checked for ${MUT}." >&2
  baguette_veripb_diagnostic
  exit 4
fi

BASE="$(basename "${PROOF}" .pbp)"
LANE="${BASE}/${MUT}"

WORK="$(mktemp -d "${TMPDIR:-/tmp}/baguette-mutate-XXXXXX")" || exit 2
MUTATED="${WORK}/${BASE}.pbp"
MODEL="${WORK}/${BASE}.opb"
DESC="${WORK}/desc"
LOG="${WORK}/veripb.log"
cp "${OPB}" "${MODEL}"
: > "${DESC}"

cleanup() {
  if [ "${KEEP}" = "1" ]; then
    echo "     corrupted proof kept at ${WORK}"
  else
    rm -rf "${WORK}"
  fi
}

# ------------------------------------------------------------------ mutations
# Each awk program writes the mutated proof to stdout and one human-readable line to
# DESC saying what it changed. An empty DESC means "no eligible site" -> exit 3.

# How many constraints the `f` rule loads, and which ids a `del`/`delc` retires. Used by
# pol-cite to pick a replacement id that is still live.
f_count() { awk '$1=="f" {print $2; exit}' "${PROOF}"; }

# --- the format this script corrupts ------------------------------------------------
# VeriPB 3.0, and only 3.0 (D-0046; the grammar is docs/PROOF-FORMAT.md section 2a).
# A proof declaring anything else is NOT corrupted and NOT reported as a pass: this
# script cannot know where the derivation steps are in a grammar it has not read, and a
# mutator that guesses is a lane that is green for the wrong reason.
FORMAT="$(awk '/^pseudo-Boolean proof version/ {print $NF; exit}' "${PROOF}")"
case "${FORMAT}" in
  3.0) ;;
  *) echo "mutate_proof.sh: ${PROOF} declares proof format '${FORMAT}', which this" >&2
     echo "     script does not know how to corrupt (it corrupts 3.0 only). Nothing" >&2
     echo "     was tested." >&2
     exit 2 ;;
esac

# Prepended to every awk program here. [r] is the index of the rule-name token and
# [rule] the name itself, so `rule == "pol"` works whether or not the line is
# labelled -- a rule that yields an id is, a `del`/`output`/`conclusion` is not.
read -r -d '' AWK_PRELUDE <<'AWKEOF' || true
function rulestart(   i) { return ($1 ~ /^@/) ? 2 : 1 }
function rulename(   i) { i = rulestart(); return $i }
# A constraint reference is always the label @cN -- there are no bare-integer citations
# in an emitted proof (D-0023, and Writer.cite is the only thing that spells one).
function is_id(t) { return t ~ /^@c[0-9]+$/ }
function id_num(t) { sub(/^@c/, "", t); return t + 0 }
function same_form(orig, n) { return "@c" n }
# The decision level marker. There is no set-level RULE at all (D-0024); Writer.set_level
# leaves the comment `% level N`. A backtrack is a deletion that carries no level, so
# after one [lvl] stays where the last marker put it. That only misclassifies a claim
# emitted AFTER a wipe, and nothing emits one -- deletions and the conclusion follow.
# Said here rather than left to be rediscovered.
function read_level(   ) {
  if ($1 == "%" && $2 == "level" && $3 ~ /^[0-9]+$/) { return $3 + 0 }
  return -1
}
AWKEOF

# Pick the claim line to corrupt, and say where it came from: "branch" (emitted inside a
# decision level) or "root". Shared by `rup-drop-lit` and `rhs-const`, because both are
# subject to the same two traps.
#
# A claim with only ONE literal is the last resort for both of them:
#   - dropping its only literal corrupts the claim rather than the reason, so the lane
#     stops saying anything about the reason (the trap above);
#   - raising the right-hand side of a one-literal `>= 1` gives `>= 2`, which no checker
#     could ever accept whatever the derivation says, so the lane is green for a reason
#     that has nothing to do with the proof.
# Order of preference: multi-literal inside a decision level, multi-literal at the root,
# then -- announced, never silently -- a unit claim.
#
# $1 = 1 to allow a unit claim as a last resort, 0 to refuse one.
select_claim() {
  awk -v nth="${NTH}" -v allow_unit="$1" "${AWK_PRELUDE}"'
    function nterms(  i, c) {
      c = 0
      for (i = 2; i <= NF; i++) { if ($i == ">=") break; if ($i ~ /^[+-]?[0-9]+$/) c++ }
      return c
    }
    read_level() >= 0 { lvl = read_level(); next }
    $1 == "w" && $2 ~ /^[0-9]+$/ { lvl = $2 - 1; if (lvl < 0) lvl = 0; next }
    rulename() == "rup" || rulename() == "u" || rulename() == "red" {
      n = nterms()
      if (n >= 2 && lvl >= 1) branch[++nb] = NR
      else if (n >= 2)        root[++nr] = NR
      else if (n == 1)        unit[++nu] = NR
    }
    END {
      if (nb >= nth) { print branch[nth], "branch"; exit }
      if (nr >= nth) { print root[nth], "root"; exit }
      if (allow_unit && nu >= nth) { print unit[nth], "unit"; exit }
    }' "${PROOF}"
}

# Say so when a lane had to settle for a weaker site than the one it wants.
warn_site() {
  case "$2" in
    root)
      echo "NOTE ${LANE}: the best available claim is at the ROOT level." >&2
      echo "     Read the reason trap in this script before believing this lane: a" >&2
      echo "     root-level reason restates facts the checker already has." >&2 ;;
    unit)
      echo "NOTE ${LANE}: the best available claim is a UNIT clause, so this lane" >&2
      echo "     corrupts the claim rather than the reason behind it. veripb will" >&2
      echo "     reject it either way; that says little about the derivation." >&2 ;;
  esac
}

case "${MUT}" in

  control)
    cp "${PROOF}" "${MUTATED}"
    printf 'no corruption (control lane)\n' > "${DESC}"
    ;;

  pol-coeff)
    awk -v nth="${NTH}" -v desc="${DESC}" "${AWK_PRELUDE}"'
      function isnum(t) { return t ~ /^-?[0-9]+$/ }
      function islit(t) { return t ~ /^~?[A-Za-z_][A-Za-z0-9_]*$/ }
      {
        if (!done && rulename() == "pol") {
          rs = rulestart()
          n = split($0, t, " ")
          idx = 0; kind = ""
          for (i = rs + 2; i <= n; i++)
            if (t[i] == "d" && isnum(t[i-1])) { idx = i-1; kind = "divisor"; break }
          if (idx == 0)
            for (i = rs + 2; i <= n; i++)
              if (t[i] == "*" && isnum(t[i-1])) { idx = i-1; kind = "multiplier"; break }
          if (idx == 0)
            for (i = rs + 1; i <= n; i++)
              if (islit(t[i])) { idx = i; kind = "axiom"; break }
          if (idx > 0) {
            hit++
            if (hit == nth) {
              before = $0
              if (kind == "axiom") t[idx] = t[idx] " 2 *"
              else                 t[idx] = t[idx] + 1
              out = t[1]
              for (i = 2; i <= n; i++) out = out " " t[i]
              printf "line %d: %s coefficient perturbed\n  before: %s\n   after: %s\n", \
                     NR, kind, before, out > desc
              print out
              done = 1
              next
            }
          }
        }
        print
      }' "${PROOF}" > "${MUTATED}"
    ;;

  pol-cite)
    # Which ids are already retired at the point pol-cite runs, so it never swaps in a
    # dead one -- that would make the lane green because the id is gone, not because the
    # derivation is load-bearing. Covers `del id @cN`, `delc @cN` and
    # `del range @cLO @cHI` (which names a span, not a list, and so has to be expanded).
    DELETED="$(awk "${AWK_PRELUDE}"'
      $1=="del" || $1=="d" || $1=="delc" {
        start = 3
        if ($2 != "id" && $2 != "range") start = 2     # delc takes the ref directly
        if ($2 == "range" && is_id($3) && is_id($4)) {
          # Half-open: del range LO HI retires [LO, HI), so HI itself is STILL LIVE.
          # Measured against veripb 3.0.2 by M1-T22; PROOF-FORMAT section 5 has the
          # probe table. This loop used <= until then, which marked one live id per
          # range as dead. That erred in the safe direction -- pol-cite merely skipped
          # a usable candidate, it could not manufacture a false pass -- but a lane
          # that quietly tests less than it claims is the signature failure mode of
          # this project, so it is fixed rather than tolerated.
          # NOTE: no apostrophes in this comment. It sits inside a single-quoted awk
          # program, and one apostrophe ends that string and breaks the script.
          for (k = id_num($3); k < id_num($4); k++) printf "%s ", k
          next
        }
        for (i = start; i <= NF; i++) if (is_id($i)) printf "%s ", id_num($i)
      }' "${PROOF}")"
    awk -v nth="${NTH}" -v desc="${DESC}" -v nf="$(f_count)" -v deleted="${DELETED}" "${AWK_PRELUDE}"'
      BEGIN {
        split(deleted, dd, " ")
        for (k in dd) if (dd[k] != "") dead[dd[k]] = 1
      }
      {
        if (!done && rulename() == "pol") {
          rs = rulestart()
          n = split($0, t, " ")
          # An operand is a constraint reference unless the next token makes the number
          # a coefficient. A label is never a coefficient, so only the bare form needs
          # that guard.
          idx = 0
          for (i = rs + 1; i <= n; i++)
            if (is_id(t[i]) && t[i+1] != "*" && t[i+1] != "d") { idx = i; break }
          if (idx > 0) {
            delete cited
            for (i = rs + 1; i <= n; i++) if (is_id(t[i])) cited[id_num(t[i])] = 1
            orig = id_num(t[idx])
            cand = 0
            for (off = 1; off <= nf && cand == 0; off++) {
              for (s = -1; s <= 1 && cand == 0; s += 2) {
                c = orig + (s * off)
                if (c >= 1 && c <= nf && !(c in dead) && !((c) in cited)) cand = c
              }
            }
            if (cand > 0) {
              hit++
              if (hit == nth) {
                before = $0
                t[idx] = same_form(t[idx], cand)
                out = t[1]
                for (i = 2; i <= n; i++) out = out " " t[i]
                printf "line %d: cited id %d replaced by live id %d\n  before: %s\n   after: %s\n", \
                       NR, orig, cand, before, out > desc
                print out
                done = 1
                next
              }
            }
          }
        }
        print
      }' "${PROOF}" > "${MUTATED}"
    ;;

  rup-drop-lit)
    # Two passes: pick the target claim first, then rewrite it. A unit clause is never
    # eligible here -- dropping its only literal is not a corruption of a reason.
    TARGET="$(select_claim 0)"
    if [ -n "${TARGET}" ]; then
      TLINE="${TARGET% *}"; TWHERE="${TARGET#* }"
      awk -v tline="${TLINE}" -v where="${TWHERE}" -v desc="${DESC}" '
        NR == tline {
          before = $0
          n = split($0, t, " ")
          # Terms run from token 2 up to ">=", as (coefficient, literal) pairs. Drop the
          # LAST one: in a D-0018 trace line the claim comes first and the reason
          # literals follow, so the last term is the one that carries a decision.
          last = 0
          for (i = 2; i <= n; i++) { if (t[i] == ">=") break; if (t[i] ~ /^[+-]?[0-9]+$/) last = i }
          out = t[1]
          for (i = 2; i <= n; i++) {
            if (i == last || i == last + 1) continue
            out = out " " t[i]
          }
          printf "line %d: dropped the literal `%s %s` from a %s-level rup clause\n  before: %s\n   after: %s\n", \
                 NR, t[last], t[last+1], where, before, out > desc
          print out
          next
        }
        { print }' "${PROOF}" > "${MUTATED}"
      warn_site "${TLINE}" "${TWHERE}"
    else
      cp "${PROOF}" "${MUTATED}"
    fi
    ;;

  rhs-const)
    # Raising the constant strengthens the claim, so the checker has to reject it unless
    # the honest claim was weaker than it needed to be. Lowering it would weaken the
    # claim, which usually still checks -- that is not a test.
    TARGET="$(select_claim 1)"
    if [ -n "${TARGET}" ]; then
      TLINE="${TARGET% *}"; TWHERE="${TARGET#* }"
      awk -v tline="${TLINE}" -v where="${TWHERE}" -v desc="${DESC}" '
        NR == tline {
          before = $0
          n = split($0, t, " ")
          idx = 0
          for (i = 2; i < n; i++) if (t[i] == ">=" && t[i+1] ~ /^-?[0-9]+$/) { idx = i+1; break }
          if (idx == 0) { print; next }
          old = t[idx] + 0
          t[idx] = old + 1
          out = t[1]
          for (i = 2; i <= n; i++) out = out " " t[i]
          printf "line %d: right-hand side of a %s-level claim raised from %d to %d\n  before: %s\n   after: %s\n", \
                 NR, where, old, old + 1, before, out > desc
          print out
          next
        }
        { print }' "${PROOF}" > "${MUTATED}"
      warn_site "${TLINE}" "${TWHERE}"
    else
      cp "${PROOF}" "${MUTATED}"
    fi
    ;;

  gap-flip|gap-extend-lo|gap-extend-hi|gap-shrink-lo|gap-shrink-hi)
    # The NTH gap line: a `rup` whose first two terms are `+1 ~V_ge_A +1 V_ge_C` over one
    # variable V with C > A + 1 (D-0269). Rewritten in place, its label kept.
    awk -v nth="${NTH}" -v mut="${MUT}" -v desc="${DESC}" "${AWK_PRELUDE}"'
      function split_ge(lit, out,   k) {
        k = index(lit, "_ge_"); if (k == 0) return 0
        out["v"] = substr(lit, 1, k - 1); out["n"] = substr(lit, k + 4)
        return out["n"] ~ /^-?[0-9]+$/
      }
      !done && rulename() == "rup" {
        r = rulestart()
        if ($(r+1) == "+1" && $(r+3) == "+1" && substr($(r+2), 1, 1) == "~") {
          lo = substr($(r+2), 2); hi = $(r+4)
          if (split_ge(lo, L) && split_ge(hi, H) && L["v"] == H["v"] && H["n"] + 0 > L["n"] + 1) {
            if (++seen == nth) {
              before = $0; a = L["n"] + 0; c = H["n"] + 0; v = L["v"]
              if (mut == "gap-flip")           $(r+2) = v "_ge_" a
              else if (mut == "gap-extend-lo") $(r+2) = "~" v "_ge_" (a - 1)
              else if (mut == "gap-extend-hi") $(r+4) = v "_ge_" (c + 1)
              else if (mut == "gap-shrink-lo") $(r+2) = "~" v "_ge_" (a + 1)
              else                             $(r+4) = v "_ge_" (c - 1)
              printf "line %d: %s on the gap line of %s outside %d..%d\n  before: %s\n   after: %s\n", \
                     NR, mut, v, a, c - 1, before, $0 > desc
              done = 1
            }
          }
        }
      }
      { print }' "${PROOF}" > "${MUTATED}"
    ;;

  ladder-pol-row|ladder-pol-mult|ladder-flip|ladder-rhs)
    # The NTH ladder triple (D-0270): a `pol` line P, its pin right after it (an `ia`
    # hinted at P, or a Resolve's `rup`), and a `del id` right after that whose ids
    # include P's label. The pol is the last of the
    # pols a [Resolve] writes, which is the one this lane can name. Rewritten in place,
    # labels kept, so every later citation still parses.
    awk -v nth="${NTH}" -v mut="${MUT}" -v desc="${DESC}" "${AWK_PRELUDE}"'
      { L[NR] = $0 }
      END {
        for (i = 1; i + 2 <= NR && !hit; i++) {
          np = split(L[i], P, " "); nr = split(L[i+1], R, " "); nd = split(L[i+2], D, " ")
          if (np < 4 || P[2] != "pol" || P[1] !~ /^@/ || nr < 4 || (R[2] != "rup" && R[2] != "ia")) continue
          if (R[2] == "ia" && R[nr-1] != P[1]) continue
          if (D[1] != "del" || D[2] != "id") continue
          ok = 0; for (j = 3; j <= nd; j++) if (D[j] == P[1]) ok = 1
          if (!ok || ++seen < nth) continue
          hit = i
        }
        for (i = 1; i <= NR; i++) {
          line = L[i]
          if (hit && i == hit && (mut == "ladder-pol-row" || mut == "ladder-pol-mult")) {
            np = split(line, P, " ")
            # P = @p pol ops... ; with the row last: "... @row +" or "... @row k * +"
            last = (P[np-2] == "*") ? np - 4 : np - 2   # index of the row token
            if (mut == "ladder-pol-row") {
              out = P[1]; for (j = 2; j < last; j++) out = out " " P[j]; out = out " ;"
            } else {
              # the operand before the row: "@a +" or "@a k *" (+ follows)
              b = last - 1                       # the "+" before the row
              if (P[b] == "+" && P[b-1] == "*") { P[b-2] = P[b-2] + 1 }
              else if (P[b] == "+") { P[b-1] = P[b-1] " 2 *" }
              else if (last == 3) { P[3] = P[3] " 2 *" }   # the row is the first operand: none before it
              out = P[1]; for (j = 2; j <= np; j++) out = out " " P[j]
            }
            printf "line %d: %s on the ladder pol\n  before: %s\n   after: %s\n", i, mut, line, out > desc
            line = out
          } else if (hit && i == hit + 1 && (mut == "ladder-flip" || mut == "ladder-rhs")) {
            nr = split(line, R, " ")
            if (mut == "ladder-flip") {
              if (R[4] ~ /^~/) R[4] = substr(R[4], 2); else R[4] = "~" R[4]
            } else {
              for (j = 3; j < nr; j++) if (R[j] == ">=") { R[j+1] = R[j+1] + 1; break }
            }
            out = R[1]; for (j = 2; j <= nr; j++) out = out " " R[j]
            printf "line %d: %s on the ladder pin\n  before: %s\n   after: %s\n", i, mut, line, out > desc
            line = out
          }
          print line
        }
      }' "${PROOF}" > "${MUTATED}"
    ;;

  bridge-flip|bridge-rhs|bridge-rhs-down)
    # The NTH bridge line (D-0270): a labelled `rup` whose literals all name ONE variable
    # V (`V_ge_N`), at least three terms, exactly one of them with a coefficient above 1
    # (the atom). Rewritten in place, its label kept.
    awk -v nth="${NTH}" -v mut="${MUT}" -v desc="${DESC}" "${AWK_PRELUDE}"'
      function var_of(lit,   k) { sub(/^~/, "", lit); k = index(lit, "_ge_"); return k ? substr(lit, 1, k - 1) : "" }
      !done && rulename() == "rup" && rulestart() == 2 {
        n = 0; big = 0; v = ""; same = 1
        for (i = 3; i < NF; i += 2) {
          if ($i == ">=") { deg = i + 1; break }
          n++
          w = var_of($(i+1)); if (w == "") { same = 0; break }
          if (v == "") v = w; else if (w != v) { same = 0; break }
          if ($i + 0 > 1) { big++; at = i + 1 }
        }
        if (same && n >= 3 && big == 1 && ++seen == nth) {
          before = $0
          if (mut == "bridge-flip") { if ($at ~ /^~/) $at = substr($at, 2); else $at = "~" $at }
          else if (mut == "bridge-rhs") $deg = $deg + 1
          else $deg = $deg - 1
          printf "line %d: %s on the bridge line of %s\n  before: %s\n   after: %s\n", NR, mut, v, before, $0 > desc
          done = 1
        }
      }
      { print }' "${PROOF}" > "${MUTATED}"
    ;;

  drop-line)
    # Only a *derivation* step is eligible: `pol`, `rup`, `red` and the solution rules
    # that yield an id. Deleting anything else is not a corruption at all --
    # docs/PROOF-FORMAT.md section 5 says in so many words that "failing to delete does
    # not make a proof wrong", so a lane built on a dropped `w` is green for the wrong
    # reason, and a dropped `f`/`output`/`conclusion` tests the parser rather than the
    # derivation. Default target is the LAST such step, the one the conclusion leans on.
    TARGET="$(awk "${AWK_PRELUDE}"'
      rulename()=="pol" || rulename()=="p" || rulename()=="rup" || rulename()=="u" || \
      rulename()=="red" || rulename()=="solx" || rulename()=="v" || \
      rulename()=="soli" || rulename()=="o" { deriv[++nd] = NR }
      END { if (nd >= '"${NTH}"') print deriv[nd - '"${NTH}"' + 1] }' "${PROOF}")"
    if [ -n "${TARGET}" ]; then
      awk -v tline="${TARGET}" -v desc="${DESC}" '
        NR == tline { printf "line %d: deleted outright\n  before: %s\n   after: <nothing>\n", NR, $0 > desc; next }
        { print }' "${PROOF}" > "${MUTATED}"
      # A `conclusion SAT` leans on the assignment, not on anything derived along the
      # way: its branch nogoods were checked when they were emitted and then wiped, so
      # deleting one leaves a proof that is still perfectly valid. Say so, rather than
      # letting the lane report a "finding" that is really just the wrong instance.
      if ! grep -q '^conclusion UNSAT' "${PROOF}"; then
        echo "NOTE ${LANE}: this proof does not end in 'conclusion UNSAT : <id>', so no" >&2
        echo "     later line need cite the step being deleted. Expect veripb to accept," >&2
        echo "     and read that as the instance being wrong for this lane, not as slack." >&2
      fi
    else
      cp "${PROOF}" "${MUTATED}"
    fi
    ;;

  *)
    echo "mutate_proof.sh: unknown mutation '${MUT}'. Known ones:" >&2
    list_mutations >&2
    cleanup
    exit 2 ;;
esac

if [ ! -s "${DESC}" ]; then
  echo "N/A  ${LANE}: no site this mutation applies to in ${PROOF}" >&2
  echo "     Nothing was corrupted, so nothing was tested. Do not read this as a pass;" >&2
  echo "     pick an instance whose proof contains the step this mutation is about." >&2
  cleanup
  exit 3
fi

# An "empty corruption" -- a mutation that rewrote nothing -- would make the lane green
# on the control's own proof. Catch it here rather than in the checker.
if [ "${MUT}" != "control" ] && cmp -s "${PROOF}" "${MUTATED}"; then
  echo "BUG  ${LANE}: the mutation reported a change but the file is identical." >&2
  sed 's/^/     /' "${DESC}" >&2
  cleanup
  exit 2
fi

echo "--- ${LANE}"
sed 's/^/    /' "${DESC}"

# --- the control lane, run INSIDE every mutation lane (M1-T26) ---------------------
# A mutation lane whose instance does not verify honestly is green for no reason at
# all, so "run a control lane too" was always the rule. It was a rule the CALLER had to
# remember, which is not a rule at all: nothing stopped someone running
# `mutate_proof.sh pol-coeff foo.pbp` on an instance whose honest proof veripb rejects
# and reading the rejection of the corrupted one as a passing lane.
#
# So the control is not a separate lane any more, it is the first half of every lane,
# and there is deliberately no flag to skip it. The `control` mutation stays as a lane
# of its own because a caller wants to be able to assert the honest proof on its own,
# but no lane depends on the caller remembering to.
if [ "${MUT}" != "control" ]; then
  CONTROL="${WORK}/control-${BASE}.pbp"
  CONTROL_LOG="${WORK}/control.log"
  cp "${PROOF}" "${CONTROL}"
  "${VERIPB}" "${MODEL}" "${CONTROL}" > "${CONTROL_LOG}" 2>&1
  crc=$?
  if [ "${crc}" -ne 0 ]; then
    echo "FAIL ${LANE}: veripb REJECTS the UNCORRUPTED proof this lane is built on." >&2
    echo "     The lane was not run. Whatever the corrupted proof does, the answer would" >&2
    echo "     mean nothing: a lane whose instance does not verify honestly is green for" >&2
    echo "     no reason at all. Fix the instance, then re-run." >&2
    sed 's/^/     /' "${CONTROL_LOG}" | tail -20 >&2
    echo "     opb=${OPB} proof=${PROOF}" >&2
    KEEP=1
    cleanup
    exit 1
  fi
fi

"${VERIPB}" "${MODEL}" "${MUTATED}" > "${LOG}" 2>&1
rc=$?

# --- WHY did veripb reject? (M1-T26) -----------------------------------------------
# "veripb said no" is not the same as "the derivation was load-bearing". A rejection
# that never reached the derivation -- the proof did not parse, or a rule named an id
# that is gone -- says only that the file is malformed, which every corruption of a
# text file can achieve. That is the D-0020 failure mode wearing the harness as a
# costume, and it is exactly what `drop-line` does: deleting a step also un-defines its
# label, so the later citation is a PARSE error and the derivation is never judged at
# all.
#
# The messages below are VeriPB 3.0.2's, taken from runs, not from a grammar. It is the
# only checker this project has (D-0046), so matching its wording IS the right thing to
# do -- but if it ever words them differently this misclassifies a lane as honest, so
# the patterns are listed rather than folded into one regex, and the exit code is
# distinct so a caller can assert the class it expects instead of assuming it.
rejection_class() {
  if grep -qi 'Syntax error while parsing' "$1" \
    || grep -q 'is not assigned to a constraint ID' "$1" \
    || grep -q 'Accessing the database out of bound' "$1" \
    || grep -q 'has already been deleted' "$1" \
    || grep -qi 'Unsupported version' "$1"
  then
    echo unevaluated
  else
    echo verification
  fi
}

if [ "${MUT}" = "control" ]; then
  if [ "${rc}" -eq 0 ]; then
    echo "OK   ${LANE}: veripb accepts the honest proof"
    cleanup
    exit 0
  fi
  echo "FAIL ${LANE}: veripb REJECTS the uncorrupted proof." >&2
  echo "     Every mutation lane on this instance is therefore meaningless: a lane whose" >&2
  echo "     instance does not verify honestly is green for no reason at all." >&2
  sed 's/^/     /' "${LOG}" | tail -20 >&2
  echo "     opb=${OPB} proof=${PROOF}" >&2
  KEEP=1
  cleanup
  exit 1
fi

if [ "${rc}" -ne 0 ]; then
  if [ "$(rejection_class "${LOG}")" = "verification" ]; then
    echo "OK   ${LANE}: veripb rejected the corrupted proof, as it must"
    sed 's/^/     /' "${LOG}" | grep -i 'failed\|error' | head -3
    cleanup
    exit 0
  fi
  echo "UNEV ${LANE}: veripb rejected -- but before it ever judged the derivation." >&2
  echo "     The proof did not parse, or a rule named an id that is no longer there, so" >&2
  echo "     the checker never evaluated the step this lane corrupted. Read this as the" >&2
  echo "     lane NOT having run: it says nothing about whether the derivation is" >&2
  echo "     load-bearing, and reading it as a pass is the D-0020 failure mode." >&2
  sed 's/^/     /' "${LOG}" | tail -10 >&2
  KEEP=1
  cleanup
  exit 5
fi

echo "FAIL ${LANE}: veripb ACCEPTED a proof that was deliberately corrupted." >&2
echo "     The honest derivation this was made from has slack in it: the step that was" >&2
echo "     corrupted is not load-bearing, and 'veripb accepts' says nothing about it." >&2
sed 's/^/     /' "${DESC}" >&2
echo "     That is a finding about the propagator, not about this harness. Record it in" >&2
echo "     docs/DECISIONS.md; do not weaken the lane to make it pass (CLAUDE.md)." >&2
echo "     opb=${OPB} honest=${PROOF}" >&2
KEEP=1
cleanup
exit 1
