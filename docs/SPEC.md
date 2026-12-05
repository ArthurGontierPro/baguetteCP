# Specification

Status: **draft**. This document is normative — the code serves it, not the reverse.
Changes to anything marked *(normative)* require an entry in `docs/DECISIONS.md`.

Keywords MUST / SHOULD / MAY are used in the RFC 2119 sense.

---

## 1. Scope

`baguette` is a constraint programming solver over finite integer and Boolean domains that

1. reads a model in **FlatZinc**,
2. searches for a solution (or proves none exists, or proves optimality),
3. emits a **VeriPB proof** that an independent checker accepts. The format is
   VeriPB **3.0, and only 3.0** (D-0023 chose it, D-0025 made it the default, D-0046
   removed everything else); there is no format switch. The checker is VeriPB **3.0.2**,
   the Rust build, and it is the only one — D-0046 records what losing the second
   implementation costs. `scripts/checker.sh` is the single place that resolves which
   binary runs. A lane asserting a rejection must assert the checker's **wording**, not
   just a non-zero exit: an exit status cannot tell a judgement from a parse error, and
   four lanes were found passing on the latter (M2-T14).

**A second input, `.scp`, for the end-to-end verification** *(normative, amended 2026-11-30,
M23-inputs-T6, D-0280, the user's decision)*. A file whose name ends in `.scp` is read as
version 1 of the `.scp` format of CakeML's `cake_pb_cp` (D-0228, D-0230), into the same model a
FlatZinc file becomes. It is accepted for the end-to-end verification (`--e2e`, D-0187), where
`cake_pb_cp` reads the `.scp` and derives the pseudo-Boolean model the proof is checked against.
Every constraint of such a file is one baguette propagates or one whose rewriting into the
constraints of §2.1 is exact. Any other is refused with its position, and the file is never read
in part. `decide` searches one solution, `(minimize x)` and `(maximize x)` the optimum, and
every variable of the file is printed as `name = value;` in the order of the file. `enumerate`
is REFUSED, because baguette does not enumerate solutions (the CLI refuses `-a` on a
satisfaction model for the same reason), and a file that asks for every solution is not
answered with one. Two steps are open, and until each lands the refusal stands. The first is
enumeration itself, with its proof. The second is `--e2e` on a `.scp`, which is refused today because
the end-to-end chain still starts from the `.fzn` and translates it with `tools/e2e/fzn2scp.py`.

The proof is not a debugging aid. It is a primary output: a run that produces a correct
answer with an unverifiable proof is a **failed run**. *(normative)*

So every run writes its proof and **keeps** it, including a run without `--proof`, which
names it after the model (§4.1). *(amended 2026-11-19, M9-no-proof-T5, D-0163, the user's
decision; until then such a run wrote its proof to a temporary file and deleted it.)*

**A solve-without-proof mode exists, as a measurement instrument** *(amended 2026-11-06,
M9-no-proof-T1, D-0126; the paragraph above is unchanged and still governs every run that is
a result)*. The solver MAY be run with `--no-proof`, which is off by default. Such a run
skips the `.opb` rows and ladder on disk (`Encoding.row_sink` at `Discard_rows`), every
proof line (`Writer`), every justification and trace (`Justify`, `Trace`), the proof-side
deletion of learned rows and the audit I-X2, and it emits no proof at all. It MUST keep every
`Explanation` (I-P4, which the mutators enforce by type in both modes), clause and PB
learning, and the independent solution check I-S1. Every constraint id an `Explanation`
value can carry MUST be minted in both modes by the same counter, in the same order:
`Encoding.commit` for a model row and `Writer.fresh` inside `Encoding.start_proof` for the
direct encoding, so that explanation values are identical whether or not a proof is
written. An answer printed under `--no-proof` is NOT a result in the sense of the paragraph
above: it is unverified, and a harness MUST label it so. The mode MUST NOT change which
models are accepted: every front-end refusal of §2.1 and §3 fires in both modes; a resource
death (the heap budget, a time limit) is what the mode measures and MAY differ. `make check`
always proves: no test runs under `--no-proof` except the stdout-identity lane of
M9-no-proof-T2, whose proved side is the ordinary model run. *(normative)*

### Out of scope (for now)

Floats, sets of integers, `var set of int`, reified float constraints, search
annotations beyond those listed in §3.4, and multi-objective optimisation.

---

## 2. Input: FlatZinc

### 2.1 Accepted subset *(normative)*

The solver MUST accept FlatZinc 2.x files restricted to:

**Types**: `bool`, `int`, `var bool`, `var int`, `array[int] of ...` of those.
Integer variables MUST have a finite domain, declared or **inferred** *(amended
2026-10-01, M7-T19, D-0083)*. A `var int` declared with no domain is given the domain its
model's own constraints imply, by interval reasoning over the bound-carrying builtins
(`int_lin_eq`, `int_lin_le`, `int_eq`, `int_le`, `int_lt`, `bool2int`, `int_abs`,
`int_times`, `int_div`, `array_int_element`, `global_cardinality`'s counts,
`array_int_maximum`/`array_int_minimum`/`int_max`/`int_min`'s result (bounded by its
operands' bounds, M4-T9), and a case split over `int_eq_reif` under two-literal
`bool_clause` implications; D-0083 lists the rule for each). The inference MUST be sound: every value the variable takes in any
solution lies in the inferred domain, and every step MUST be computed under the arithmetic
limit below, deriving nothing rather than wrapping. A declared domain is never changed by
it. A variable the inference leaves unbounded on either side MUST be rejected with a
positioned diagnostic naming it, saying that inference was tried and what its
neighbouring variables' bounds were; it is **not** defaulted to a machine-word range or to
any other range. An inferred domain is then a declared domain for every other purpose of
this specification, the width limits of §3.1 included. An alias `var int: x = y;` declares
no variable and needs no domain of its own.

**Builtins**, by milestone (see `docs/ROADMAP.md`):

| Milestone | Builtins |
|---|---|
| M1 | `int_lin_le`, `int_lin_eq`, `int_lin_ne`, `int_le`, `int_lt`, `int_eq`, `int_ne` |
| M2 | `bool_clause`, `bool2int`, `bool_eq`, `bool_not`, `array_bool_or`, `array_bool_and` |
| M3 | reified forms: `int_lin_le_reif`, `int_eq_reif`, `int_le_reif`, `int_ne_reif` |
| M4 | `all_different_int`, `int_abs`, `int_times`, `int_div`, `array_int_element`, `global_cardinality` (M7-T16), `array_int_maximum`, `array_int_minimum`, `int_max`, `int_min` (M4-T9) |
| M5 | `int_lin_le` with an objective; `minimize` / `maximize` |
| M7 | `regular` (M7-T28, D-0146: `fzn_regular` and `fzn_regular_set`, kept whole by mznlib as `baguette_regular(x, Q, smin, d, q0, F, s)` with the `(n+1)*Q` state flags `s` the library introduces); `global_cardinality_closed`, `global_cardinality_low_up_closed` (M7-T28, D-0146: mznlib onto `global_cardinality`, with the closed cover's implied `sum(counts) = |x|`); `inverse` (M7-T28, D-0151: `fzn_inverse`, kept whole by mznlib as `baguette_inverse(f, fmin, g, gmin)`, the two first indices carrying the index sets); `member` (M7-T28, D-0159: `fzn_member_int` and `fzn_member_bool`, kept whole by mznlib as `baguette_member(x, y, b)` and `baguette_member_bool(x, y, b)` with one selector Boolean per position the library introduces; a constant array is a domain restriction) |
| M18 | `table` (M18-coverage-T1, D-0206: `fzn_table_int` and `fzn_table_bool`, kept whole by mznlib as `baguette_table(x, t, s)` and `baguette_table_bool(x, t, s)`, `t` the tuples inside the declared domains flattened row-major, with one selector Boolean per tuple the library introduces) |
| M18 | `circuit` (M18-coverage-T3, D-0217: `fzn_circuit`, kept by mznlib as `all_different(x)`, `x[i] in S`, `x[i] != i` and `baguette_circuit(x, pos, l)`, with one position variable `1..n-1` per node other than the root `l = min(S)` the library introduces). `subcircuit` stays std's decomposition |
| M18 | `bin_packing_load`, `bin_packing_capa`, `bin_packing` (M18-coverage-T4, D-0220: std's rows through mznlib without the `bool2int` copies, one `baguette_bool_lin_eq(w, [bin[i] = b \| ...], load[b])` or `baguette_bool_lin_le(w, [bin[i] = b \| ...], c)` per bin over std's own `int_eq_reif` indicators) |
| M18 | `nvalue`, the reified `all_equal` (M18-coverage-T7, D-0233: through mznlib, no new builtin. `fzn_nvalue` is std's rows without the `bool2int` copies, one `baguette_bool_lin_eq([1, ...], [exists (i) (xs[i] = v) \| v ...], n)` over the values some `xs[i]` can take, with `n` restricted to `0..min(\|xs\|, #values)`; `fzn_all_equal_int_reif` is `b <-> forall (i > first) (xs[i] = xs[first])`, the chain, where std writes every pair. `alldifferent_except_0` and `all_different(xs, S)` need no file: std's `fzn_alldifferent_except` already writes `global_cardinality_low_up(xs, dom_array(xs) diff S, 0, 1)`, which mznlib routes to `global_cardinality`) |
| M18 | `lex_lesseq`, `lex_less` over integers and Booleans, hence `lex_greater(eq)`, `lex_chain_*` and `lex2` through std (M18-coverage-T5, D-0239: through mznlib, no new builtin. `fzn_lex_lesseq_int` and `fzn_lex_less_int` are four `int_lin_le` rows per position over one `var 0..1` flag `b[i]`, `b[1] = 1` and `b[n + 1]` the length rule, which say `b[i] <-> (x[i] <= y[i] /\ (x[i] < y[i] \/ b[i + 1]))`, std's own chain; `fzn_lex_lesseq_bool` and `fzn_lex_less_bool` the same rows as `baguette_bool_lin_le` over Boolean flags. A cell without declared bounds keeps std's text, and so do the reified forms. `increasing`, `decreasing` and their strict forms need no file: std writes one `int_lin_le` per consecutive pair. `value_precede`, `value_precede_chain` and `seq_precede_chain` keep std's decomposition) |

A variable that occurs more than once in `global_cardinality`'s array is accepted *(amended 2026-11-18, M7-T29, D-0146)*: it counts once per occurrence, and the front end MUST NOT refuse it nor count it once. (The implementation copies each repeat into a fresh variable tied by `int_eq`.)

`baguette_inverse(f, fmin, g, gmin)` *(added 2026-11-19, M7-T28, D-0151)* holds iff, for every position `k` of `f` and `l` of `g` (0-based), `f[k]` lies in `gmin..gmin+|g|-1`, `g[l]` lies in `fmin..fmin+|f|-1`, and `f[k] = gmin + l` exactly when `g[l] = fmin + k` -- std's `fzn_inverse` over the two index sets the offsets name. Either array MAY hold constants and MAY repeat a variable (an involution passes the same array twice); arrays of different lengths are accepted and unsatisfiable.

`baguette_member(x, y, b)` and `baguette_member_bool(x, y, b)` *(added 2026-11-19, M7-T28, D-0159)* hold iff some `b[k]` is true and every true `b[k]` has `x[k] = y` -- so `y` is one of the `x`, std's `fzn_member_int` (resp. `fzn_member_bool`, over Booleans as 0..1) with its `exists` made explicit. `x` MAY hold constants and MAY repeat a variable, `y` MAY be a constant or one of the `x`; `b` MUST be `|x|` distinct Boolean variables appearing in neither `x` nor `y` (the front end refuses anything else with a position). An empty `x` is accepted and unsatisfiable.

`baguette_table(x, t, s)` and `baguette_table_bool(x, t, s)` *(added 2026-11-23, M18-coverage-T1, D-0206)* hold iff some `s[k]` is true and every true `s[k]` has `x[i] = t[k * |x| + i]` for every position `i` (0-based) -- so `x` is one of the `|s|` tuples of `t`, std's `fzn_table_int` (resp. `fzn_table_bool`, over Booleans as 0..1, the tuples written 0/1) with its `exists` made explicit. `t` MUST be constants, `|x| * |s|` of them; `x` MAY hold constants and MAY repeat a variable; `s` MUST be distinct Boolean variables appearing nowhere in `x` (the front end refuses anything else with a position). A tuple outside a declared domain is accepted and false; an empty `s` is unsatisfiable.

`baguette_circuit(x, pos, root)` *(added 2026-11-24, M18-coverage-T3, D-0217)*, with `n = |x| >= 2` and `|pos| = n - 1`, holds iff the successor function `k -> x[k]` over the nodes `root..root+n-1` (`x[k]` the successor of node `root + k`, 0-based) is one cycle through every node, and `pos[k - 1]` is the number of steps from `root` to node `root + k` along it (`k >= 1`) -- std's `fzn_circuit` with its `order` made a distance from the root. `root` MUST be a constant; `pos` MUST be distinct variables appearing nowhere in `x`, each declared inside `1..n-1`; `x` MAY hold constants (the front end refuses anything else with a position). A successor outside the node range or equal to its own node is false.

`baguette_bool_lin_eq(a, x, y)` and `baguette_bool_lin_le(a, x, c)` *(added 2026-11-24, M18-coverage-T4, D-0220)* hold iff `sum a[i] * x[i] = y` (resp. `<= c`), each Boolean `x[i]` read as the integer 0 or 1 (D-0007): they are `int_lin_eq` and `int_lin_le` over Booleans, with every rule of those two (constant coefficients, `c` a constant, the arithmetic limit of D-0029); `y` MAY be a variable or a constant, `x` MAY hold constants. They exist so that mznlib's bin packing can sum std's `bin[i] = b` indicators without a `bool2int` copy of each; the FlatZinc builtins `bool_lin_eq` / `bool_lin_le` keep their decomposition through `bool2int` (mznlib/redefinitions.mzn).

Encountering a builtin outside the implemented set MUST produce a clear error naming the
builtin and exit non-zero. It MUST NOT silently ignore the constraint. *(normative)*

**Arithmetic limit** *(normative)*. The solver computes over a fixed-width machine
integer, so there are FlatZinc models it MUST refuse rather than answer. For every posted
linear row, the magnitude

    M = |rhs| + sum_i |a_i| * max(|lo_i|, |hi_i|)   over the declared domains

and every declared bound MUST be checked against an implementation limit, and a model
exceeding it MUST be rejected with a positioned diagnostic naming the limit, exiting
non-zero. It MUST NOT be accepted and answered.

This refuses models the FlatZinc standard allows, which is why it is normative here and
carries a decision record (**D-0029**). The alternative is not "accept more models", it is
"answer some of them wrongly and prove it": the `.opb` row and the propagator are computed
from the *same* arithmetic, so on overflow they wrap identically, the proof is a valid
proof of a model that is not the one on disk, and the checker accepts it. M1-T23
demonstrated exactly that. A wrong answer with a verified proof is the one outcome this
project exists to make impossible, so the limit is normative rather than an
implementation detail.

The limit's *value* is not fixed by this specification — only that one exists, that it
bounds every product and partial sum the propagators and the `.opb` expansion compute, and
that exceeding it is a refusal rather than an answer. This limit is about **overflow**, not
about proof size; the separate question of a *width* cap is open and is not decided here
(see D-0028).

**Integer division, modulo and absolute value** *(normative)*. `int_div(x, y, q)` and
`int_mod(x, y, r)` are **relations**, not functions, and this specification fixes two
things about them that are easy to get wrong in opposite directions.

*Rounding.* `int_div` truncates **toward zero**, and `int_mod`'s remainder takes the sign
of the **dividend**. So `int_div(-7, 2, q)` has the single solution `q = -3`, not `-4`, and
`int_mod(-7, 2, r)` has `r = -1`, not `1`. The identity `x = y * q + r` with `|r| < |y|`
holds for every solution. This matches MiniZinc's `div`/`mod` and is not negotiable by an
implementation, because it decides which assignments are answers.

*Division by zero is relational, not an error.* A model containing `int_div(x, y, q)`
where `y`'s domain includes 0 MUST NOT be rejected, and MUST NOT abort when the search
reaches `y = 0`. The value 0 simply has **no support** in the divisor: no triple
`(x, 0, q)` satisfies the relation, so `y = 0` is pruned like any other unsupported value,
with a justification like any other pruning. A model whose only solutions would require
division by zero is therefore UNSAT, and MUST be reported as UNSAT with a proof — not as
an error. The same holds for `int_mod`.

*A bound is not the relation.* The rounding above says which triples are solutions. It does
**not** say how to round when computing a *bound*. Bounds round **outward** — floor for a
lower bound, ceiling for an upper one — whatever the relation does, because a bound must not
exclude a supported value. These two roundings disagree on negative operands, and an
implementation that uses the relation's rounding to compute a bound prunes values that have
support. See **D-0033**.

`int_abs(x, z)` is total and needs no such rule, but note that `|min_int|` is not
representable; it falls under the arithmetic limit above.

A second, unrelated limit applies to declared **width** rather than magnitude. It is a
different decision with a different justification and a different exit code; see §3.1 and
**D-0041**.

### 2.2 Output format

Solutions are printed on stdout in the standard FlatZinc output format: the variables in
the `output` annotation, one assignment per line, terminated by `----------`; `==========`
after the last solution when the search space is exhausted; `=====UNSATISFIABLE=====`
when the model has no solution.

**A stopped run** *(normative, M6-T9 / M6-T10, 2026-10-02)*. A run may stop before the
search space is exhausted, by `--time-limit` or by a node limit. It then prints
`=====UNKNOWN=====` if it has printed no solution — the FlatZinc standard's marker for
"nothing proved". On an optimisation model every improving solution has already been
printed as it was found (§3.4 / M5-T1), so a stopped optimisation run ends after its last
`----------` with **no** `==========`: the incumbent stands, its optimality is not claimed.
*(Amended 2026-11-24, M6-T24, D-0225.)* A run may also be stopped by SIGTERM, SIGINT or
SIGXCPU, or by its heap budget once the search has begun. However it was stopped, its proof
is ended and must still be accepted by the checker. On a satisfaction model it ends with
`conclusion NONE` (§4.3), it proves every line it contains and nothing about the answer. On an
optimisation model it ends with `conclusion BOUNDS <lo> <hi>` in the checker's units (a
maximisation is negated): `<lo>` is the objective's declared bound, which the `.opb` implies by
itself, and `<hi>` is the value of the last solution printed, or INF when none was. Under
`--e2e` it ends with `conclusion NONE`. A heap budget that stops a run with no solution printed
is still exit 5; with one it is a stopped run. A stopped run
exits 0, and says what it was doing on stderr (`limit:`), which is how a harness tells it
from a run killed from outside.
*(Amended 2026-11-27, M22-review-bugs, D-0263.)* `--time-limit` also stops a run BEFORE the
search (the parse, the compile, the `.opb`, the proof's opening), at the limit plus one second,
so that a short limit still reaches the search and its proof. Such a run prints the same
(`=====UNKNOWN=====`, a `limit:` line naming the phase, exit 0). Its proof is ended as above
when the `.opb` was complete; before that there is no model file to check a proof against,
and stderr says the proof is INCOMPLETE or was not written. This is the one stop whose proof
is not a checked artefact.
*(Amended 2026-11-30, M22-review-bugs, D-0278.)* Inside the search the limit is also asked
inside one long step, with or without a proof: a conflict's analysis and a propagator's own
loop stop there as between two nodes (the same output, `at=analysis` or `at=propagation`). The
tolerance is therefore the same in every phase and in both modes: a run given `--time-limit S`
ends within S plus one second before the search, and within S plus the length of one polled
step in it (D-0278 measures both).

**The MiniZinc standard flags** *(normative, M7-T32, D-0150, 2026-11-19)*.
`tools/baguette.msc` declares `-i -f -n -p -r -s -t -v`, and the CLI accepts them and `-a`.
On an optimisation model `-i` and `-a` change nothing on stdout, because every improving
solution is already printed as above, each with its own `soli` line in the proof. On a
satisfaction model `-a`, `--all` and `-n N` with `N > 1` MUST be refused with exit 3 and
nothing on stdout, until enumerating solutions has a proof shape (D-0150 section 4).
`-n 1`, `-t MS` (`--time-limit` in milliseconds), `-r SEED` (accepted and unused), `-p N`
(accepted, one thread) and `-v` (a line on stderr) leave stdout as without them. `-f` is
`--search alternate --restarts luby --phase-saving` for each of the three not given
explicitly, which since D-0261 is the default (section 3.4), so `-f` alone changes nothing.
`-s` is `--stats` and, alone among the flags, adds to stdout: one block of
`%%%mzn-stat: name=value` lines ending `%%%mzn-stat-end`, after the run's last marker.
`--stats` itself still leaves stdout byte-identical.

**How a value is rendered** *(normative)*. Until now this section gave the line shape and
the markers but never said what goes on the right of the `=`, so the rule lived only in
`lib/flatzinc/output.ml` and in `test/expected/bool_out_sat.out`. It is stated here
because it is a requirement on the solver's output, not an implementation detail:

- A value is rendered under the **declared type of its output item**, not under the shape
  of the value. A `bool` MUST print as `false` or `true`; an `int` MUST print as a decimal
  numeral. These are not interchangeable: `1` and `true` are the same assignment printed
  under two different types, and only the declaration says which.
- An array item MUST print as `array<k>d(<range>, ..., [<elements>])`, with `k` the number
  of dimensions, one `l..u` index range per dimension in order, and the elements in
  row-major order as a single flat bracketed list, each rendered by the rule above.
- Each output item occupies exactly one line, `name = value;`, newline-terminated. There
  is no blank line and no trailing space anywhere in a solution block.

This is the FlatZinc standard's rule, not a choice of this project's, which is why it is
recorded without a decision record: nothing was decided here, the specification was
merely silent where the code and the FlatZinc standard already agreed. The consequence
for the implementation is the one M1-T21 had to fix — a `bool` *parameter* folded to a
constant has lost its type by the time it reaches the printer, so the declared type MUST
be carried to the printer rather than inferred there.

---

## 3. Solver semantics

### 3.1 Domains

An integer variable's domain is a finite set of integers. The representation MUST support
lower/upper bound access in O(1) and membership in O(1); hole removal MAY be O(size).
See `docs/ARCHITECTURE.md` §2 for the chosen representation.

**Declared width is a cost the proof pays, and since D-0041 this specification caps it.** A
variable's *declared* domain is what the proof artefacts are sized against, not its current
one: §4.2's encoding gives it one Boolean and one consistency clause per interior value,
and every row it appears in expands to one literal per interior value. Both artefacts are
therefore Θ(declared width) per variable before the search has done anything at all — and
this holds even for a model that is refuted on its declared bounds having pruned nothing.

**A declared width limit** *(normative — D-0065, 2026-09-22, which amends D-0041; D-0041
in turn superseded the "no such limit exists" of D-0028 part 3 and D-0031)*.

The solver **MUST NOT silently answer** a model whose declared width makes its proof
impractical. That requirement is unchanged and is the durable half of D-0041.

**The solver MUST NOT refuse such a model by default.** A declared domain exceeding an
implementation-defined **reporting threshold** MUST produce a diagnostic on stderr naming
the variable, its width, and the clause count it minted. The diagnostic MUST NOT appear on
stdout, and stdout MUST be byte-identical with and without it.

An implementation MUST provide a means of **restoring** the refusal. When a limit is in
force, a model exceeding it MUST be rejected with a positioned diagnostic naming the
variable and the limit, exiting non-zero as a model error rather than an invariant failure.

**Why this amends D-0041 rather than overriding it.** D-0041 forbade a run-time knob on
this ground, and the objection was correct as stated:

> a knob would make the accepted language environment-dependent, so two runs of the same
> binary on the same `.fzn` could disagree about whether it is a legal model, which is the
> one thing a normative statement must not allow.

The amendment answers it rather than ignoring it, because **the default is now unlimited**.
The accepted language is therefore *fixed and maximal*: every legal FlatZinc model is
accepted by a default build, and two default runs always agree. The knob can only
**restrict**, which makes it an operator's self-imposed resource budget rather than part of
the language. D-0041's own arrangement was in fact the weaker one on its own terms — the
accepted language depended on a **compiled-in constant**, so two *builds* could disagree
about legality, with no way for a reader to see which constant was in force.

What D-0041 was really protecting is that a reader must never be unable to tell why a model
was refused. That is preserved: the refusal names the limit and says it was asked for.

*(Amended 2026-11-27, M22-review-bugs, D-0263.)* A model MAY be refused by default, with exit
5, when a LOWER bound of the heap its encoding needs exceeds the memory the run has (its
`--max-heap-mb`, its address space, the machine's memory and swap). This is a resource death
reported before it happens, not a width limit: the bound is below what the run would hold, so
a refused run is one that could not have finished in that memory, and two runs given the same
memory agree. The diagnostic names the variable, its declared domain, the structure (a direct
encoding, an arithmetic case split) and the estimate.

**A declared width that is not representable as a native integer is refused
unconditionally, and no option disables it.** This is an arithmetic refusal in the family of
§2.1's overflow cap, not a resource budget: the ladder does not exist to be built. *A limit
that exists because the machine is small is an option; a limit that exists because the
arithmetic does not exist is not.*

This deliberately accepts models whose *artefact* may be unusable. The model is legal and
the answer is correct; what may be unacceptable is the proof, and the diagnostic is how the
user learns that before discovering it at the checker. The limit remains separate from
§2.1's arithmetic limit **in justification, in value, and in the exit code it reports**.
That one refuses models whose arithmetic cannot be *computed* and is a soundness
requirement; this one bounds models whose proof cannot be *stored*. §2.1's limit bounds
width only incidentally, at 5.7 × 10^17.

### 3.2 Propagation

The engine runs propagators to a fixpoint. A propagator MUST be:

- **Sound**: it removes only values that appear in no solution of its own constraint,
  given the current domains.
- **Checking**: when all its variables are fixed, it MUST report failure iff the
  assignment violates its constraint.
- **Idempotent at the interface**: re-running a propagator on unchanged domains MUST
  produce no further change. (The implementation need not be internally idempotent.)

A propagator is *not* required to be domain-consistent. The consistency level of each
propagator MUST be documented in its module header, because it determines what its
explanations may claim.

**`Bounds` means bounds(Z), not bounds(D)** *(normative, added 2026-09-21)*. A propagator
declaring `Bounds` MUST leave each variable's `lo` and `hi` supported when the *other*
variables range over their **intervals** — their bounds read as a contiguous range, holes
ignored. It is **not** required to find support within the actual domains.

Two reasons this is the reading, both checkable rather than stylistic. `docs/GLOSSARY.md`
defines `Bounds` as saying **nothing about interior values**, which forces the interval
reading. And under bounds(D) the harness of M2-T10 would report `Linear`, `Int_le`, `Int_lt`,
`Pb` and `Bool2int` as violations — **none of which is a bug**. The distinction was
unspecified until the per-node consistency oracle made it load-bearing; it is now tested
directly (`test/unit/test_consistency.ml` lane 4 and its control, on a scene where the two
readings genuinely differ).

### 3.3 Explanations *(normative)*

Every domain change and every failure carries an `Explanation`. An explanation is a
*reason* in a form that can be turned into a proof step.

The explanation type is defined in `lib/core/explanation.ml`. It is the single most
important type in the codebase; see `docs/ARCHITECTURE.md` §4.

**Requirement**: for any pruning `p` with explanation `e`, the proof step derived from
`e` MUST be accepted by VeriPB in the proof state at the moment `p` occurs. This is
checked empirically by the test suite, and is the property that all the design pressure
in this project is aimed at.

### 3.4 Search

**Default order.** A model with no search annotation is searched by first-fail variable
selection with min-value branching. That order, or the annotation, is the FIXED search: under
`--fixed-search`, depth-first, restarts disabled, no phase saving.

**The free search is the default, and the fixed search is the option** (M19-config-T1,
D-0259, D-0261; from D-0137 to D-0261 it was the other way round). With no search option the
search is `--search alternate --restarts luby --phase-saving`, which `-f` also names: the
order above or the annotation, alternating with the activity order at each Luby restart (a
unit of 100 conflicts), with phase saving. `--fixed-search` starts from the fixed search
instead, and with none of `--restarts`, `--phase-saving` and `--search` given its output and
proof are byte-identical to the default search of a build before D-0261. On either base an
explicit `--restarts`, `--search` or `--phase-saving` replaces its own part; `-f` with
`--fixed-search` MUST be refused as a usage error.
**After a conflict the free search jumps back as far as the learned constraint allows**
(D-0328; before it, the search went back one level). The search learns the 1UIP clause, goes
back to the level at which that clause becomes unit, its asserting level, and lets it
propagate there; the decisions of the levels in between are undone and taken again or not by
the order. Every backjump is reflected in the proof as the deletion of the levels it undoes,
and UNSAT is the empty clause derived at the root. `--no-cdcl` (or `BAGUETTE_CDCL=0`) gives
the depth-first search that goes back one level, which is the default search of a build
before D-0328; `--fixed-search` keeps that depth-first search unless `--cdcl` is given.
**In an optimisation the default search is also guided by the incumbent** (D-0312, the mode
`lns3` of D-0320 since D-0320, `lns2` of D-0303 and D-0307 from D-0312 to D-0320, off before
D-0312). Once a solution exists, the value tried first for a variable is the one the incumbent
gives it, and once two Luby runs in a row have not improved the incumbent the search visits,
between two restarts, neighbourhoods of the incumbent, each of which fixes a random part of
the annotation's variables at their incumbent values for 30 conflicts and ends with a restart.
After a backjump into those fixed values they are decided again, and a neighbourhood ends early
only when one of them has become impossible. A window of neighbourhoods that improves nothing
halves the share of conflicts the next one gets, down to an eighth, and one that improves
doubles it, up to the whole window. The draw is
seeded by a constant, so a run stays deterministic. The guide changes which decisions are
taken and when a restart is taken, and nothing else, so it adds no proof rule, the optimum
and the status are those of the search without it, and only the intermediate solutions and
the time may differ. `BAGUETTE_OPT=off` gives the search without the guide, which is the
default search of a build before D-0312. The guide is never built for a satisfaction problem
nor under `--fixed-search` given alone. It is built under `--fixed-search` with an explicit
`--restarts`, `--search` or `--phase-saving`, where it acts as far as that search restarts.
`--restarts luby[:U] | geom[:U[:F]] | lbd[:W[:K]] | stable` restarts the depth-first
search on a deterministic schedule of conflict counts, each with a cutoff unbounded over the
run index, so the search stays complete. A restart is a backjump to level 0 that keeps every
learned constraint, and every restart is reflected in the proof as the backtrack it is.
`--phase-saving` replaces the value choice (an annotation's included) by the value the
variable was last fixed at when that value is still in its domain. `--search activity` selects
the unfixed variable with the highest conflict activity, and `--search alternate` alternates the
annotation and the activity order at each restart. Each of these substitutes a strategy
for the annotation's, and since D-0261 the default does so unless `--fixed-search` is given:
that flag is how a user asks for the annotation alone, as the MiniZinc Challenge's fixed
category requires. The sentence under "Anything else MUST be refused" below stands under both
searches, because the free search alternates with the annotation's order and so reads it.

**Annotations** *(normative; the honouring requirement predates M7-T2, which brought the
implementation into compliance with it)*. `int_search` and `bool_search` with the variable
choices `input_order`, `first_fail`, `anti_first_fail`, `smallest` and `largest`, and the
value choices `indomain`, `indomain_min`, `indomain_max`, `indomain_split` and
`indomain_median`, and `seq_search` over those, MUST be honoured. (`anti_first_fail` and
`indomain` added 2026-10-01, M7-T19, D-0083.)

- `input_order` selects the first still-unfixed variable **in the order the annotation's
  array wrote it**, not declaration order.
- `first_fail` selects the unfixed variable with the **smallest** current domain (its
  value count), and `anti_first_fail` the one with the **largest**. Both break a tie the
  same way: toward the **earliest** candidate, in the order `input_order` reads. So
  `anti_first_fail` is `first_fail` with the size comparison reversed and the tie-break
  unchanged, not `first_fail`'s ordering reversed.
- `smallest` selects the unfixed variable with the smallest **current domain minimum**;
  `largest` the one with the largest **current domain maximum**. Both read the live domain,
  not the declared one.
- `indomain_min` branches `x = lo` first; `indomain_max` branches `x = hi` first.
  `indomain`, which the MiniZinc specification defines as assigning values in ascending
  order, IS `indomain_min`: the same decision at every node, so honouring one honours the
  other.
- `indomain_split` bisects at the **range midpoint** — `x <= mid` first, then `x > mid` —
  where `mid` is computed from the current bounds. It is defined on the range and not on the
  value count, so on a domain with holes the midpoint may itself be a hole; that is correct
  and is not a degenerate case.
- `indomain_median` assigns the variable its **median value** — `x = m` first, then
  `x != m`, with the median recomputed over what remains. The median is the **lower
  median**, the value at index `(size-1)/2` of the current domain's values in ascending
  order. It counts **values**, which is what distinguishes it from `indomain_split`: over
  `0..6` with `3` removed the median is `2` and the range midpoint is `3`.
- `seq_search` consults its annotations in order and uses the first whose variables are not
  all fixed. A phase whose array contains only fixed elements contributes no decision and is
  skipped, which is this clause rather than an exception to it.

**A constant in a search array is skipped, not refused** (M7-T7). Flattening produces them
routinely, and a search over an array never branches on a fixed element, so skipping is what
honouring the annotation means here. An array of only constants is a legal empty phase.

**Variables no annotation mentions.** An annotation need not cover every variable. When every
annotation's variables are fixed and a decision is still required, the default above is used.
This is the one respect in which an annotated model's search is not the annotation.

**Anything else MUST be refused**, with a diagnostic naming it — including
`occurrence`, `most_constrained`, `max_regret`, `dom_w_deg`, `indomain_random`,
`indomain_middle`, `indomain_reverse_split`, `indomain_interval`, `float_search`,
`set_search` and `priority_search`. It MUST NOT be silently ignored or replaced: **substituting a strategy
solves a different problem and reports it as this one's answer.** Before M7-T2 an
unrecognised annotation was silently dropped and the model searched by the default, which is
exactly what this forbids.

**There are two decision shapes**, and `indomain_median` is why. A decision is normally a
**single order literal** — `x <= k` on one side, `x >= k+1` on the other — and
`indomain_min`, `indomain_max` and `indomain_split` are all exactly that. `indomain_min` and
`indomain_max` are assignments only **by accident of sitting at the domain boundary**:
`x <= lo` *is* `x = lo`, and `x != lo` collapses to the single literal `x >= lo+1`. For an
interior value `m` neither holds: `x = m` needs two literals, and its sibling `x != m` is a
**disjunction** (`x <= m-1 OR x >= m+1`), which no nogood can name because the negation of a
disjunction is not a clause.

The second shape (roadmap M7-T12, **D-0077**) is therefore an **assignment decision**: the
`x = m` side is two stacked ordinary decisions, and the `x != m` side is **not a branch at
all**. The failed side's nogood is weakened into `... OR x <= m-1 OR x >= m+1`, which is a
globally valid clause; the value is removed from the domain and the **same node is
re-entered**, as a branch-and-bound improvement already does. The node's nogood is then the
re-entry's own, unresolved, and it names neither assignment level — so the backjump rule is
unchanged. An assignment decision is used **only for a strictly interior median**; at either
bound `indomain_median` makes the ordinary one-literal decision.

Until M7-T12 `indomain_median` was **refused** for this reason, and that was the compliant
answer at the time: a near-equivalent substitution — bisecting at the median, or nesting two
splits — would have satisfied this section's letter and violated the sentence above it,
while emitting proofs that were all perfectly valid. What changed is the decision shape, not
the standard for substitution.

**The `int_search` exploration argument (`complete`, `bbs`, `lds`) is ignored**, and that is
sound rather than an omission: the search is complete, so ignoring an incompleteness
annotation can only explore *more* of the tree than asked, never less. The answer and the
proof stay honest.

Every branching decision and every backtrack MUST be reflected in the proof.

---

## 4. Output: the proof *(normative)*

### 4.1 Artefacts

Every run except one under `--no-proof` (§1) writes two files, and keeps them:

- `PREFIX.opb` — the pseudo-Boolean encoding of the model
- `PREFIX.pbp` — the proof, whose first line is exactly
  `pseudo-Boolean proof version 3.0`. There is no other format and no switch (D-0046);
  `docs/PROOF-FORMAT.md` section 2a is the contract, and its section 2 is the historical
  record of the 2.0 that used to sit beside it.

Both files carry the labels that let the proof cite a model row by name, and they must
agree about that or the checker stops at the grammar without judging anything.
`Encoding.write_opb` is the only way to write the `.opb`, so they cannot disagree.

Both are required; VeriPB is invoked as `veripb PREFIX.opb PREFIX.pbp`.

`--proof PREFIX` chooses PREFIX. Without it, PREFIX is taken from the model
*(M9-no-proof-T5, D-0163)*:

- `DIR/foo.fzn` gives `./foo.opb` and `./foo.pbp`, in the **current directory**. Only a
  `.fzn` extension is dropped, so a model is never its own proof's name.
- Under MiniZinc the model is a temporary `mznfile*.fzn` whose name means nothing, and
  MiniZinc does not pass the `.mzn`'s. PREFIX is then `./baguette-proof-YYYYMMDD-HHMMSS-PID`
  (the local time at the start of the run and its process id, so that two runs in one
  directory never share a name; D-0298), and the run says on stderr where the two files
  are. `--proof` and `--no-proof` are extra flags of
  `tools/baguette.msc`, so `minizinc --solver baguette --proof out` names the proof.

A file of the same name from an earlier run is overwritten, as a compiler overwrites its
output. The rule is one function, `default_proof_prefix` in `bin/main.ml`. *Where the proof
goes was decided by the user on 2026-11-23 (D-0298).*

### 4.2 Encoding

Integer variables are encoded with the **order encoding**: for a variable `x` with
declared domain `[l, u]`, Boolean variables `x_ge_v` for `l < v <= u`, together with the
consistency clauses `x_ge_(v+1) -> x_ge_v` for `l < v < u`.

**The consistency clauses MUST be in the `.opb`, and MUST be there for every variable on
the order encoding** *(normative; amended by M8-bits-encoding-T2, D-0132 — until then
"every declared variable", which was the same set)*. A variable may instead be on the
**bits encoding** when it is declared wider than `--bits-above W` and its scope is eligible
(`docs/PROOF-FORMAT.md` §3, "Bits encoding", normative; D-0130 §3.4): `bit_length(u − l)`
Booleans `x_bit_i` for `x − l`, two bound rows in the `.opb` and no ladder, its order atoms
`x_ge_v` minted into the proof on demand by a `red` pair. At the default `W = 0` (D-0199,
D-0201) every eligible variable is, and `--bits-above none` puts none on it. The consistency clauses are not an optimisation and not a convenience for the
solver: no proof step this solver emits ever cites one, and the checker needs them all the
same. A model row is this encoding's own expansion, in which every literal of one variable
carries the same coefficient, so a row constrains only *how many* of `x`'s literals hold.
Nothing but the consistency clauses ties "`x_ge_k` holds" to "at least `k - l` of them
hold", and without that the reverse-unit-propagation checks that carry every pruning in
this project do not close. Measured: strip them from the shipped models' `.opb` files and
7 of 20 proofs are rejected, in each case at the first trace line. Deferring them into the
proof by `red` is possible and is a *pessimisation*; `docs/PROOF-FORMAT.md` §3 records the
witness that works and what it costs, and **D-0031** records the decision.

Direct-encoding literals `x_eq_v` are introduced **only** for the variables that need them
— `element` and `all_different` (M4) — with channelling constraints, lazily, into the
proof rather than the `.opb`. **A disequality does not need them**: `x <> v` is a *clause*
over two ordinary order literals, which is all a `rup` target ever needs (D-0019). This
sentence used to name disequalities among the users of the direct encoding; that was
wrong, it was corrected in `docs/PROOF-FORMAT.md` §3 by M1-T9, and this is the same
correction reaching the normative document at last.

The full encoding contract, including variable naming, is in `docs/PROOF-FORMAT.md`.
Naming is normative: the checker output is read by humans debugging failures, and stable
names are what make that possible.

### 4.3 Conclusion

Order is fixed and all three lines are required:

```
output NONE
conclusion <claim>
end pseudo-Boolean proof
```

`output` is mandatory — omitting it makes the checker reject the proof — and `end` must be
exactly that text.

| Answer | Conclusion |
|---|---|
| SAT | `conclusion SAT` — requires a previously logged solution **and** that deletion checking was never switched off. `conclusion SAT : <assignment>` states the assignment inline instead. |
| UNSAT | `conclusion UNSAT`, optionally `conclusion UNSAT : <cid>` naming the contradiction. Without the id the checker searches its database for one. |
| OPT | `conclusion BOUNDS <lo> [: <cid>] <hi\|INF> [: <assignment>]` |

**The proof of a SAT answer holds its solution and no derivation** (D-0313). `conclusion SAT`
is checked against the logged solution and the rows of the `.opb`, and against nothing the
search derived. So by default the proof of a satisfiable answer to a satisfaction problem is
the version line, the `f` line, one `sol` line and the three lines above, and the lines the
search wrote before finding the solution are cut from the file when the answer is concluded.
`--full-proof` on the command line keeps every line the search wrote, those of a satisfiable
answer included, for debugging or analysing a derivation (D-0323), and
`BAGUETTE_SAT_PROOF=full` does the same. An UNSAT answer, an
optimisation, a run stopped before a solution and a proof written under `--e2e` MUST hold
their whole derivation whatever that setting says.

**`BOUNDS` requires the `.opb` to carry a `min:` objective line**; without one the checker
raises `InvalidProof`. The optional `<cid>` names a constraint implying the lower bound,
saving the checker a search.

---

## 5. Non-goals that are easy to drift into

- Being fast before being verified. Milestone order in `docs/ROADMAP.md` is deliberate.
- Supporting all of FlatZinc. The subset in §2.1 is the target.
- Inventing a proof format. If something cannot be expressed in VeriPB, that is a
  finding worth writing up, not a reason to extend the format locally.

---

## 6. Open questions

Tracked as `OPEN` entries in `docs/DECISIONS.md`. The one this section named when it was
written, **D-0003: what "higher-order explanation" means for this project**, was resolved
by D-0026 on 2026-09-16: which facts justify a pruning is declarative data
(`lib/core/reason.ml`), and how the checker is convinced is a cutting-planes expression
that may cite other explanations (`lib/core/explanation.ml`).
